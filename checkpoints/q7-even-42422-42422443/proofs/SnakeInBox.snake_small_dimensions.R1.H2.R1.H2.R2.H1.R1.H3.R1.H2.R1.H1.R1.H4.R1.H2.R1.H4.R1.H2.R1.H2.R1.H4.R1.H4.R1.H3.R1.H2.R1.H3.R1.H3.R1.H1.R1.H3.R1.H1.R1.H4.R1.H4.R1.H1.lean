import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s33587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 972868784883171366) (lf 57349)) (node (lf 12953329809) (lf 1135024762163740696) (lf 12953329809) (lf 12953329809)) (node (lf 13490503876) (lf 122605478772744) (lf 13490503876) (lf 13490503876)) (node (lf 16175194287) (lf 801730896981164040) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740205143287027277830) (lf 79169333690384) (lf 891820483057057848) (lf 9740205143287027277830)) (node (lf 16040452263) (lf 900819985864507436) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 1004400583371014164) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 990902974870536200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 864770297587662864) (lf 9002984000946279481426) (lf 1812111379)) (node (lf 66524279136281) (lf 981880382318870574) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376776) (lf 860290894329774122) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 7969939272735994298380) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 85767544340504) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559293) (lf 8855365002464456196160) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1098986074036666436) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9002983966861419020308) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3539291) (lf 846770192461004842) (lf 1335431)) (node (lf 1351813) (lf 7084333436405832597532) (lf 1351813) (lf 1351813)) (node (lf 14698504331) (lf 111063492804616) (lf 14698504331) (lf 14698504331)) (node (lf 7852679219) (lf 990883183660941320) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 95663149137955) (lf 1098993765584617528) (lf 13624270987)) (node (lf 1466419) (lf 963875879145439276) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1098983322371915796) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315284696) (lf 7969660049559096819724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 819734302656217104) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399583387) (lf 8043645207327418089526) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1004410480989077554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 747678905762365460) (lf 1056889) (lf 1056889))) (node (node (lf 103914654638221) (lf 819750793317302296) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 9150512912042392404040) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 1099000918181838922) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 6936777502612443775012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 7969903260431649685546) (lf 2483200005)) (node (lf 1400875) (lf 7600923335263932383260) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 860278797688422412) (lf 5302214727) (lf 5302214727)) (node (lf 68727329415253) (lf 990889780730806280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940485) (lf 117660831105108) (lf 909830485801779260) (lf 9731940485)) (node (lf 133603213598867) (lf 117653516222508) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713690646) (lf 945860936114782244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 900799095949033488) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 1116992771199762486) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353243) (lf 122608834625592) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 846758097833099284) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 900822184887795736) (lf 221199) (lf 221199)) (node (lf 118210990497927) (lf 981897974504915022) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 122610311299164) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178809) (lf 1098968476816965668) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 9002857882564526833714) (lf 4764852231)) (node (lf 33538124898341) (lf 9150512887853136592924) (lf 33538124898341) (lf 33538124898341)) (node (lf 598033) (lf 1004418175020449804) (lf 598033) (lf 598033)) (node (lf 16980549861) (lf 103361072824328) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 1080943082922508304) (lf 8117540277710028996676) (lf 13892706443)) (node (lf 1098981675118133396) (lf 819750795330633774) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 48934106603545) (lf 1004406082137194534) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050845) (lf 972854491232010252) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361555) (lf 8855401004873196158992) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 981886979388637242) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1004418178241675324) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 7748515297854340235284) (lf 3326229) (lf 3326229))) (node (node (lf 1564815) (lf 963880277192015896) (lf 1564815) (lf 1564815)) (node (lf 4899528713) (lf 1117012562409111636) (lf 4899528713) (lf 4899528713)) (node (lf 15772246187) (lf 76972793364488) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 7969939285930133831716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 7231970444888118886438) (lf 90119)) (node (lf 352291) (lf 1135039055815114776) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 122606686879752) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 891802890870751240) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 109964249595928) (lf 990899676335603768) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 1080963973643681836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1004406080929234964) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926621122617) (lf 115455700910088) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570453523) (lf 981863889644126224) (lf 990910672257384536) (lf 5570453523)) (node (lf 1405189058732695576) (lf 8043744282121173909550) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1794139) (lf 891817740988891178) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 972854492306014220) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 1134992876326060056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1080969471202066496) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1004421477447696454) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 747687701855387684) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3440993) (lf 990885382684344362) (lf 1597579)) (node (lf 10847144912192639614982) (lf 7084369465202851627036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832722117) (lf 118760074313736) (lf 14832722117) (lf 14832722117)) (node (lf 7718199347) (lf 846770192460890120) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 1080971125167358006) (lf 120953259130936) (lf 7453250302387237781643)) (node (lf 11289920815357227327522) (lf 1135012667535654956) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995510293) (lf 1004396186398179364) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 738667308461096972) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 7084387473004291375120) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 900819986669961270) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 972882534818578482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056833) (lf 7748380189865518874644) (lf 1056833) (lf 1056833))) (node (node (lf 121508719730837) (lf 95663149137944) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026930679425286276) (lf 1080973869248577608) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1004423677276291154) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 7748434241857140441124) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 7969939289228668715050) (lf 11074117765)) (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813078204559) (lf 1004400582834143244) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389332) (lf 108856349229064) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 136352529055828) (lf 8117540273311982485564) (lf 1171471)) (node (lf 16443220147) (lf 138546787287084) (lf 16443220147) (lf 16443220147)) (node (lf 135804250415303) (lf 990896932388569124) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 7748398199865981878284) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 9298059812248247402512) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570745373) (lf 7600923351756606799930) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553297944732) (lf 118760074313784) (lf 138553297944732) (lf 138553297944732)) (node (lf 3211529) (lf 945837291111645204) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 1116994970222805016) (lf 1319067) (lf 1319067)) (node (lf 127008023044231) (lf 9298122896727891165262) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960523) (lf 134155384815720) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 7969840206738331500580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 1351112876580225060) (lf 1134992876326518812) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1728595) (lf 1004423672578670604) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 972885277557686280) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 6862891436130552741904) (lf 9003002007648207601732) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 837765193840148526) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106505241) (lf 1004411579695415334) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980353213) (lf 7231970430594467725324) (lf 16980353213) (lf 16980353213))) (node (node (lf 12550627475) (lf 9150566924451595370512) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 9150566947541339553850) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 122608163815484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522841) (lf 9002893894868871446548) (lf 3522841) (lf 3522841))) (node (node (lf 2214830105) (lf 1135017065582231576) (lf 2214830105) (lf 2214830105)) (node (lf 7047028805) (lf 1135043453861691476) (lf 7047028805) (lf 7047028805)) (node (lf 16980517093) (lf 765693303332175880) (lf 16980517093) (lf 16980517093)) (node (lf 3293509) (lf 972867686445547556) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 882796793409601574) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 900805692213264412) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 12818251784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211049) (lf 990882084149297160) (lf 7584211049) (lf 7584211049))) (node (node (lf 2885902347) (lf 136352529055768) (lf 990900775847247928) (lf 2885902347)) (node (lf 12953444497) (lf 900822184887795756) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045651) (lf 1004413777510744084) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024313) (lf 120953259130888) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161191059) (lf 6715398548333900709904) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 837769591886659638) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978123) (lf 972882534281707562) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 1098955282677825548) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 105557411594264) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 9298140903429819285568) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 7231889378995314442276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3539297) (lf 846770195413827626) (lf 1089541)) (node (lf 12282290311) (lf 9150404801462079504412) (lf 12282290311) (lf 12282290311)) (node (lf 14832722061) (lf 122610311200776) (lf 14832722061) (lf 14832722061)) (node (lf 16443662515) (lf 990885382684229640) (lf 16443662515) (lf 16443662515))) (node (node (lf 80999653353768227677749252) (lf 927851487487967304) (lf 7969876248729490063420) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 981894675969933356) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 860290893927120932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8255266875) (lf 7969732107153134878732) (lf 8255266875) (lf 8255266875))) (node (node (lf 3691192343) (lf 9297996761853464100880) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150619963546) (lf 927841584434233398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869853) (lf 122607492726834) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 6936741465019331723284) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 864791188308672536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630687883271) (lf 9150548940839411433544) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 1099000918718709842) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 9002812838871671652388) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 9002983978956046925866) (lf 13221798021)) (node (lf 102816082649227) (lf 8043681221830785957916) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 1004406080392364044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798484) (lf 120952453529608) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301723147) (lf 819734300642705424) (lf 9003002003250161090620) (lf 5301723147)) (node (lf 12684927125) (lf 1080983764853276716) (lf 12684927125) (lf 12684927125)) (node (lf 9076798002144061571270) (lf 1098983323445657636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619388) (lf 9002776796880513089548) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48932092846089) (lf 8855364976076177129488) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107357) (lf 9298023806540972556346) (lf 12685107357) (lf 12685107357)) (node (lf 761945) (lf 12818645048) (lf 761945) (lf 761945)) (node (lf 3326217) (lf 1098959680723943444) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 105558753935384) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 9150666037728258162766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 76969572139016) (lf 1958123) (lf 1958123)) (node (lf 3522875) (lf 7748515306650433257508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 891803995751956615) (lf 3539325) (lf 1098976173398753330) (lf 891803995751956615)) (node (lf 25841409253391) (lf 9298239962830412316700) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 1098983321835044876) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 909835981346619400) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 702640712344371216) (lf 9002983994349209714758) (lf 1140957193)) (node (lf 135801968320663) (lf 7600959373956556062766) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 1004421475300212774) (lf 5973385241) (lf 5973385241)) (node (lf 1007735) (lf 846753702739410956) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 9298275985030361579536) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 7600959383852160712768) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8117477200926966628372) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 1135020364117164056) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 9298276037806919712880) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554573144292) (lf 882786895388639240) (lf 138554573144292) (lf 138554573144292)) (node (lf 3227975) (lf 1098968476817358884) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 9002956955159259398182) (lf 1335429)) (node (lf 1315106069726666786) (lf 981870486713892892) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 14698537163) (lf 107764957872136) (lf 14698537163) (lf 14698537163)) (node (lf 2105585) (lf 846767993437601800) (lf 2105585) (lf 2105585))) (node (node (lf 10403029131) (lf 100060054863916) (lf 990902974870536248) (lf 10403029131)) (node (lf 1974465) (lf 1135009369000722476) (lf 1974465) (lf 1974465)) (node (lf 64327135158293) (lf 1004421474092253204) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 6124985642184786214924) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14161240211) (lf 9297942718657935556624) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 7379562420672666271798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191309338) (lf 122606955855914) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8658067569) (lf 7748371182666264117268) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730843) (lf 117653515894808) (lf 121508719730843) (lf 121508719730843)) (node (lf 11953940565910847266882) (lf 927851480038883400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876165) (lf 1004421477716131914) (lf 1876165) (lf 1876165)) (node (lf 3375405) (lf 8117333094534983532580) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 8117450191423830261802) (lf 4630585349)) (node (lf 127005338427527) (lf 8855274910680699322396) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613965) (lf 134155384815624) (lf 1613965) (lf 1613965)) (node (lf 16846315699) (lf 891810587452260360) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 1080973874818842696) (lf 7453376421863937851452) (lf 86321394720907)) (node (lf 16308920467) (lf 113255335444524) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 891817740586237988) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 6567788564747913576460) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 8855301925681393827856) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 9298086854736732602422) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369941) (lf 105015977410616) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 6936777493816350752788) (lf 3195139) (lf 3195139))) (node (node (lf 270363) (lf 981884780365135896) (lf 270363) (lf 270363)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 122610042863704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424567) (lf 909817289648832548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3342709) (lf 882803388063350834) (lf 1543577607)) (node (lf 1053944579064422562) (lf 927827290783072284) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 925775) (lf 1004411577950584844) (lf 925775) (lf 925775)) (node (lf 16980549875) (lf 891816085010481160) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956871) (lf 927820693310210064) (lf 7969939303522319876164) (lf 9731956871)) (node (lf 103366039732372) (lf 1135039055815114796) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777753) (lf 1004400584578973734) (lf 1777753) (lf 1777753)) (node (lf 16980599029) (lf 882782497342423052) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269787) (lf 981863889644453904) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 9150485882748046737466) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 7969840197942238478356) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 1116998268757737496) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1080981565829988436) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 909804095508938760) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 9002893903664964468772) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 972880879511109688) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 95663149137964) (lf 11745452199) (lf 11745452199)) (node (lf 120410953375891) (lf 860278798225293332) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 108858631045128) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 9150287701274697891856) (lf 9002983996548232970314) (lf 10805715085)) (node (lf 1107989974220062870) (lf 927837186387722286) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 1098983323579875366) (lf 5973286937) (lf 5973286937)) (node (lf 2105591) (lf 8117450174931155845132) (lf 2105591) (lf 2105591))) (node (node (lf 51129237069845) (lf 837755296490422296) (lf 51129237069845) (lf 51129237069845)) (node (lf 96718788228421268288241696) (lf 8855337980866691924032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1004421477313478724) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 945837292588253204) (lf 3473695) (lf 3473695))) (node (node (lf 270353) (lf 136347495596056) (lf 270353) (lf 270353)) (node (lf 57730333745161) (lf 14966128703) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 990873288056143880) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 846767993437749286) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 990883183661088806) (lf 155653)) (node (lf 105563922071696) (lf 1117012562409111576) (lf 105563922071696) (lf 105563922071696)) (node (lf 118760746303684) (lf 105014366601224) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 90163711868936) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143287027277828) (lf 878307490117713936) (lf 909834881834975288) (lf 9740205143287027277828)) (node (lf 96218744414351) (lf 927841584031383596) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 105013293023252) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393785) (lf 111057654333448) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 900799095143497744) (lf 990907373722501202) (lf 3422724115)) (node (lf 66524816023577) (lf 1080959575597416494) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776150) (lf 1004406082405629994) (lf 16644776150) (lf 16644776150)) (node (lf 2056431) (lf 8117513225325939146764) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 981870486713761816) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248559265) (lf 9150512907644345892928) (lf 17248559265) (lf 17248559265)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 9003001981259928535060) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3318163) (lf 882798990016839722) (lf 1597575)) (node (lf 1876133) (lf 783712102706954268) (lf 1876133) (lf 1876133)) (node (lf 129207314800843) (lf 122609103093768) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986896947) (lf 1098969576328445960) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476885643) (lf 95663149309998) (lf 990910671452045368) (lf 11476885643)) (node (lf 63225878470707) (lf 981890277923356716) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972254741) (lf 1099000914557960212) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437720) (lf 8117234002149041668108) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10182728842672787832836) (lf 8855256889685120040976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 8855301946572114755638) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 6936723450620822208532) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719763613) (lf 837765192095219736) (lf 121508719763613) (lf 121508719763613)) (node (lf 15369576645) (lf 9298086864632337252424) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 972892981051457618) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7231925407792333471780) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 8117477213021594533930) (lf 4630683653)) (node (lf 32438747504683) (lf 864776895999770652) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 1004393985764278284) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867109) (lf 1098976173398310920) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537279629) (lf 119852807913507) (lf 7969939299124273365052) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 119852807913516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441748167) (lf 1004418176631062564) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 765688906225369100) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 8043681215233716191248) (lf 14429905047) (lf 14429905047)) (node (lf 35738221912093) (lf 9150666024534118629430) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853149) (lf 122609103093816) (lf 14832853149) (lf 14832853149)) (node (lf 3318163) (lf 882786895388934164) (lf 3318163) (lf 3318163))) (node (node (lf 516123) (lf 102260219002904) (lf 516123) (lf 516123)) (node (lf 127007083520135) (lf 1080977167783460942) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282196226605860044872) (lf 1098999268176199772) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211577) (lf 7231970443788607258660) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 882803390479368242) (lf 4764917767)) (node (lf 24741897609229) (lf 981870486714220572) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583899665) (lf 972882532268441612) (lf 7583899665) (lf 7583899665)) (node (lf 1135043461982863588) (lf 1098981670956531720) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 1116971880478343184) (lf 972885278631592004) (lf 11745222791)) (node (lf 134153036398740) (lf 9150404811357684154414) (lf 134153036398740) (lf 134153036398740)) (node (lf 5973401673) (lf 882810541465698342) (lf 5973401673) (lf 5973401673)) (node (lf 17249050813) (lf 990868890009927692) (lf 17249050813) (lf 17249050813))) (node (node (lf 10537361547) (lf 9150548910053085855760) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 1080966172667183162) (lf 516155) (lf 516155)) (node (lf 942183) (lf 972882535489667132) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 7969876226739257507860) (lf 3375385) (lf 3375385))) (node (node (lf 1826959) (lf 981894675969933336) (lf 1826959) (lf 1826959)) (node (lf 57730333745223) (lf 1135026961187029076) (lf 57730333745223) (lf 57730333745223)) (node (lf 16980517099) (lf 1098955282677071880) (lf 16980517099) (lf 16980517099)) (node (lf 3178821) (lf 8117513238520078680100) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 8117414160427787976742) (lf 155655)) (node (lf 417827) (lf 819740897712635932) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 105014769303560) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 909817289648668680) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 13086916632) (lf 107759119401016) (lf 5033271307)) (node (lf 1581231) (lf 1116992771199516716) (lf 1581231) (lf 1581231)) (node (lf 64327403610195) (lf 882810540257738772) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528306077785) (lf 1098993765584617480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 1080943082922672144) (lf 9003002018643323879512) (lf 10134659219)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 909832139498405930) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023647) (lf 9002983962463372509196) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 95660598984728) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1116998268757901376) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1004423676470984774) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 6936723459416915230756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3473761) (lf 1098971775351849002) (lf 1335443)) (node (lf 12282355879) (lf 819740899725983772) (lf 12282355879) (lf 12282355879)) (node (lf 1663173) (lf 122610042732552) (lf 1663173) (lf 1663173)) (node (lf 16577896691) (lf 891806189405683720) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 900827140340645946) (lf 1098999263142838328) (lf 1155085)) (node (lf 11289920813158002606098) (lf 927851479636181036) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045589) (lf 860285396368900132) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 6936714439023520940044) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 837748701165731856) (lf 10537312389) (lf 10537312389)) (node (lf 7010609527555859234970) (lf 8855337975369133785142) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 990896933328093234) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 747678908983590932) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 1116988373152940056) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 115461539561554) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 7969795170742057713700) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 8117513241818613563434) (lf 13221601413)) (node (lf 58827026554891) (lf 9298023790048298139676) (lf 58827026554891) (lf 58827026554891)) (node (lf 131405532684431) (lf 105012756152332) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 111055640920072) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 702640708586242064) (lf 972880880585080892) (lf 1140973575)) (node (lf 12013838485) (lf 1080981565829988396) (lf 12013838485) (lf 12013838485)) (node (lf 119311441649815) (lf 1004423674189283364) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084829) (lf 7969759128750899150860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 48929945329673) (lf 927820693713305616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559227) (lf 864793388674187322) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 122610042732600) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 972858889278521364) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 1135009369000722456) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 8855419053356566134862) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 666609712007053320) (lf 7449960491) (lf 7449960491)) (node (lf 3440955) (lf 8117414159328276348964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 9002956961756329164850) (lf 11208417415)) (node (lf 1351112876580225036) (lf 8855419025868775440412) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618231379) (lf 105012756545548) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 990899676335603720) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 1098986069003403332) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 1004413778718703654) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 7748479264659274694668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 9298140877041540218896) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 9150666026733141884986) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1099000917242314812) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7969885233938512265236) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 963883575726948376) (lf 2214830097) (lf 2214830097)) (node (lf 4899512329) (lf 9150566962934502342742) (lf 4899512329) (lf 4899512329)) (node (lf 1974501) (lf 801722100888010760) (lf 1974501) (lf 1974501)) (node (lf 3342661) (lf 9002983975657512042532) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 9002893904764476096550) (lf 1106053)) (node (lf 1466531) (lf 927827290380140572) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 14965735432) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969257) (lf 90166933094408) (lf 8657969257) (lf 8657969257))) (node (node (lf 5033385995) (lf 89620667007004) (lf 108858631045176) (lf 5033385995)) (node (lf 16174817455) (lf 102260219002924) (lf 16174817455) (lf 16174817455)) (node (lf 51132995624981) (lf 945860935041040404) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 1098999263142838280) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 6862972500923845558288) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 8855274924974350483510) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072694859) (lf 990896932791222314) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445859000902036996286) (lf 6567779561946705330196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186389) (lf 109955994976280) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 9150666030031676768320) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 945866985240674378) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3162467) (lf 9002857878166480322602) (lf 872488965)) (node (lf 15503646887) (lf 7084387479601361141788) (lf 15503646887) (lf 15503646887)) (node (lf 1663117) (lf 12818645000) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 1098971775351734280) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887580933094851559428) (lf 109964249694280) (lf 8117450201319434911804) (lf 9887580933094851559428)) (node (lf 16308953267) (lf 1080973869248479276) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 1004406082002976804) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 8117306059743079727116) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 7379562399781945344016) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8043708257722201391158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 1098976173398417458) (lf 68725718605909) (lf 68725718605909)) (node (lf 1157563659344281792) (lf 7453250299084138692628) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 8117414157133615939724) (lf 900819985864507416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768226848834) (lf 9298122893429356281928) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 990910678095855704) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 846766893926121508) (lf 3309875) (lf 3309875)))) (node (node (node (lf 882795696851353733) (lf 3195253) (lf 990885383489945642) (lf 882795696851353733)) (node (lf 129205167055019) (lf 8855337961075482624028) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 882810539720867852) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250566740) (lf 6979780616) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301723143) (lf 837748699420622864) (lf 1098981670956892220) (lf 5301723143)) (node (lf 16443220133) (lf 1117012562409111596) (lf 16443220133) (lf 16443220133)) (node (lf 9076798002144061571222) (lf 1099000915631702052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 7231925394598193938444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054144109948558278664) (lf 9150512881256066826256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 7600959380553625829434) (lf 16980091067) (lf 16980091067)) (node (lf 1056861) (lf 14966128696) (lf 1056861) (lf 1056861)) (node (lf 3178765) (lf 7231970434992514236436) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 963875879145439256) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 9298239990318203011150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 846753699786227720) (lf 2056427) (lf 2056427)) (node (lf 3350935) (lf 7969876235535350530084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 882808885621522488) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 9298275991627431346204) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 1099000914021089292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 945864778902454280) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731789) (lf 7895909104260166680592) (lf 9003002008747719229510) (lf 2214731789)) (node (lf 855784546461073558) (lf 900815588623450158) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48933972287513) (lf 1004423674323501094) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007727) (lf 9002857861673805905932) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 85764859985944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862567481) (lf 900825484228100160) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876131) (lf 1004413780731969604) (lf 1876131) (lf 1876131)) (node (lf 3359007) (lf 9002920916466635718676) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 117653516222488) (lf 4362346521) (lf 4362346521)) (node (lf 7047159881) (lf 122605479125012) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 891794094777597960) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 7453250308979743342630) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 972868785957175334) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1080949679992438812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772278987) (lf 122608700391432) (lf 15772278987) (lf 15772278987)) (node (lf 1990771) (lf 882796790993436680) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 109962102112300) (lf 1098989367538040888) (lf 11476770955)) (node (lf 1974417) (lf 900825483422728236) (lf 1974417) (lf 1974417)) (node (lf 51133264076869) (lf 1004423673115541524) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283609) (lf 666609714423037964) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161436819) (lf 6863008529720864587792) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 7600923349557583544374) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 105015306289202) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 7969732111551181389844) (lf 1056893) (lf 1056893))) (node (node (lf 88521223348365) (lf 131948911886360) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953868501719538221060) (lf 7896134315027861192776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876133) (lf 1004423676739420234) (lf 1876133) (lf 1876133)) (node (lf 3391789) (lf 765702103586127908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 9002893906963499352106) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9150422815860589019164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810573) (lf 1004384090159480844) (lf 1810573) (lf 1810573)) (node (lf 16309182643) (lf 909824986230177800) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940491) (lf 1117002671837872200) (lf 8117459208518689669180) (lf 9731940491)) (node (lf 102816619585683) (lf 1080977167783411756) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104419557713788998) (lf 1004411579561197604) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980598971) (lf 747674507715854348) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 9150449830861283524624) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 963870381587464246) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820701) (lf 122608163455032) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 7231925398996240449556) (lf 3219847) (lf 3219847))) (node (node (lf 270359) (lf 1080963973643681816) (lf 270359) (lf 270359)) (node (lf 127007486189767) (lf 9298239987019668127816) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 1098997069152944216) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473719) (lf 972867685371543588) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1098976173398360114) (lf 2617319431)) (node (lf 1053937981793255562) (lf 7896134290838605381660) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 647185) (lf 909832137485139980) (lf 647185) (lf 647185)) (node (lf 139104933028069) (lf 945859281344233480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 79170474541072) (lf 8117513256112264724548) (lf 11745239183)) (node (lf 134153036513444) (lf 1135043453861691436) (lf 134153036513444) (lf 134153036513444)) (node (lf 5973401685) (lf 105014500982822) (lf 5973401685) (lf 5973401685)) (node (lf 16980599005) (lf 891789696731381772) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 1080943082922999824) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 9298059835337991585850) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 8117414150532183326740) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 1135012667535654936) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 1117010363385823316) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 945832893064773640) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 7969885242734605287460) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 990895278289027128) (lf 79791760533807327459983364)) (node (lf 11745452175) (lf 1080959575597105196) (lf 11745452175) (lf 11745452175)) (node (lf 133605092909203) (lf 1004393986301149204) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 1098987168514752520) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 9297861653864642740240) (lf 9003002010946742485066) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 8855364992568851546158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 1099000915765919782) (lf 8120901657) (lf 8120901657)) (node (lf 2105583) (lf 882782499758440460) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 864776894657298456) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601568) (lf 9150485886046581620800) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 1004423676336767044) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079))) (node (node (lf 532513) (lf 138546787287064) (lf 532513) (lf 532513)) (node (lf 119310502125765) (lf 105012755791880) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 81370839941128) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 882796790993584166) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 91266444886054) (lf 286725)) (node (lf 303139) (lf 1135026961187029016) (lf 303139) (lf 303139)) (node (lf 14497161414) (lf 122606552645640) (lf 14497161414) (lf 14497161414)) (node (lf 16040943791) (lf 846766893925957640) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 900827137522073616) (lf 945863679390810168) (lf 1138699)) (node (lf 131403384971431) (lf 100061195714604) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 122605479067668) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295481) (lf 1098989367538040840) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 927820693310373904) (lf 9003002015344788996178) (lf 5570207763)) (node (lf 1405189058732695606) (lf 1116988373153251374) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 136354006221000) (lf 882810541734133802) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056415) (lf 9002956940865608237068) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 1080949679992307736) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 9298086860234290741312) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 1004413780866187334) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1098959680724336660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3375457) (lf 909820588183715882) (lf 1204363)) (node (lf 1368103) (lf 9150368772665060474908) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 115461539381256) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332435) (lf 801734195516096520) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624369291) (lf 837769590745808950) (lf 118754235842616) (lf 13624369291)) (node (lf 63225878437907) (lf 1080969471201902636) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610133) (lf 1004393987374891044) (lf 64327403610133) (lf 64327403610133)) (node (lf 140754200477912) (lf 9002677717688710758412) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10182981044251920580612) (lf 9150404794865009737744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393243) (lf 9298023804341949300790) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 1004413779524010034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 7231871355800711905300) (lf 1056881) (lf 1056881))) (node (node (lf 103914386137229) (lf 864786790262095896) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495621) (lf 963880277192114248) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1004421478253002834) (lf 7449944167) (lf 7449944167)) (node (lf 3440943) (lf 7305712384087305895972) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 909820590197129258) (lf 4630814725)) (node (lf 25841543503883) (lf 8043645193033766928412) (lf 25841543503883) (lf 25841543503883)) (node (lf 5302181903) (lf 860280996711710732) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867093) (lf 103358120001544) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246853) (lf 136347495596067) (lf 8117513251714218213436) (lf 10537246853)) (node (lf 12685041829) (lf 131948912214060) (lf 12685041829) (lf 12685041829)) (node (lf 135804250415315) (lf 972882533879054372) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 7231889365801174908940) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 8855337954478412857360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311917) (lf 9298276005921082507318) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 115461539381304) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 891794094777892884) (lf 3326211) (lf 3326211))) (node (node (lf 516111) (lf 981886979388424216) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 1117005965339295822) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028488) (lf 1099000919389798492) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277113) (lf 7305757420083579682852) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9002893911361545863218) (lf 4765048839)) (node (lf 33538124898317) (lf 1080949679992766492) (lf 33538124898317) (lf 33538124898317)) (node (lf 925713) (lf 1004421473555382284) (lf 925713) (lf 925713)) (node (lf 8121147479) (lf 891820483057057800) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1134986279256260624) (lf 9002983993249698086980) (lf 13892706439)) (node (lf 1499191) (lf 9297978763947629002798) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1004410480183771174) (lf 8120901719) (lf 8120901719)) (node (lf 16980549853) (lf 76972793724940) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550643867) (lf 9298122862643030704144) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 1116994970223018042) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004423675799896124) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 8117450179329202356244) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 1080973869248479256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 1117024657037197396) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974507) (lf 738671705165299720) (lf 1974507) (lf 1974507)) (node (lf 3195205) (lf 9002956954059747770404) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 846767996390572070) (lf 548871)) (node (lf 1351843) (lf 837755296490553372) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 122606955347976) (lf 50033081278475) (lf 50033081278475)) (node (lf 8855513644349823500462) (lf 945846087204503560) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 117658683621400) (lf 1098986069003108408) (lf 2885804043)) (node (lf 1433745) (lf 1135007169977434156) (lf 1433745) (lf 1433745)) (node (lf 48933972369429) (lf 1004410478975811604) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306077753) (lf 990910671452045320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 1116971880478507024) (lf 1098997064119681112) (lf 10403094675)) (node (lf 33539064487979) (lf 7084387493895012302902) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978131) (lf 1004413778987139114) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023615) (lf 990868890815528972) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663780156267462668) (lf 100059182366744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 1135012667535818816) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 108864469794886) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 6567806592340562624548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3490145) (lf 7969840210036866383914) (lf 1597587)) (node (lf 11745419399) (lf 8043600157037493141532) (lf 11745419399) (lf 11745419399)) (node (lf 13624713357) (lf 120952453586952) (lf 13624713357) (lf 13624713357)) (node (lf 16846332147) (lf 909820588183601160) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957888523) (lf 927848738507571264) (lf 134148204068920) (lf 24740957888523)) (node (lf 11289920815357025861650) (lf 109956800512044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327135043605) (lf 1004400584444756004) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 7231862344203410636812) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 8855274904083629555728) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 9150485880549023481910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 1004423675128807474) (lf 6241869909) (lf 6241869909)) (node (lf 17249050817) (lf 9002758786880050085908) (lf 17249050817) (lf 17249050817))) (node (node (lf 6936696433977169445004) (lf 1135002771930857496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 56630687948871) (lf 1135017065582329928) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 122609640210514) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 8117369123332002562084) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 8117540263416377835562) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 7600959364060951412764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 122604942196748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681428) (lf 115454224302088) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3154255887) (lf 79167790186512) (lf 9002983988851651575868) (lf 3154255887)) (node (lf 16443138213) (lf 1117010363385823276) (lf 16443138213) (lf 16443138213)) (node (lf 135804116164807) (lf 105014367158308) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 8117333081340843999244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846101) (lf 7896134284241535614992) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115557187741) (lf 8855301948771138011194) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 120959097602104) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 990873288056438804) (lf 3260681) (lf 3260681))) (node (node (lf 1319055) (lf 900825483422728216) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 9150566958536455831630) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 738667307118723080) (lf 8255266891) (lf 8255266891)) (node (lf 3473723) (lf 846766896878944292) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 9002983983354093436978) (lf 13355901063)) (node (lf 1351112876580175884) (lf 9298140883638609985564) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 63228026216531) (lf 122604942589964) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 107759119400968) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973577) (lf 7379400270195359711248) (lf 7969939304621831503942) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 864786791604420654) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 1004418176765280294) (lf 5973385289) (lf 5973385289)) (node (lf 1056891) (lf 7969840193544191967244) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 9150666003643397701648) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 9298239979323086733370) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 891820491177246788) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 8117459186528457113620) (lf 3440925) (lf 3440925))) (node (node (lf 4362346525) (lf 1080977167783411736) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 9298239994716249522262) (lf 57730333745221) (lf 57730333745221)) (node (lf 2072817) (lf 81367618715656) (lf 2072817) (lf 2072817)) (node (lf 3162439) (lf 990882084955062308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 7969885243834116915238) (lf 1138821)) (node (lf 1351717) (lf 85767544471580) (lf 1351717) (lf 1351717)) (node (lf 12175328519691862294538) (lf 105015977410568) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723048) (lf 1098968476816801800) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033517067) (lf 900809546141335580) (lf 1098987168514752568) (lf 5033517067)) (node (lf 16174669969) (lf 1080966172666970156) (lf 16174669969) (lf 16174669969)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 134148204068872) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 783705505637187600) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 9150422830154240180278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 1004423674591936554) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 738671706507608084) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 113254932512792) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 9298239982621621616704) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1004418179181199434) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7748398213060121411620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 7453367404769078444074) (lf 1409359877)) (node (lf 15503515783) (lf 7379535384781250838556) (lf 15503515783) (lf 15503515783)) (node (lf 1810629) (lf 14966128648) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 846774590507466760) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652990688889487364) (lf 963880284506996808) (lf 882808888037507132) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1117002666804314156) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 882810541331480612) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 738667311682322444) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 7600923328666862616592) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 8855364996966898057270) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 1098983324385181746) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 927841584031383576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 9150566955237920948296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1004423677678944344) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 882795691481956388) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3277173) (lf 9003001993354556440618) (lf 1105927)) (node (lf 129204361715851) (lf 9150485866255372320796) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 1004410478438940684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 134148203675656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301985295) (lf 864770297587499024) (lf 7969885260326791331908) (lf 5301985295)) (node (lf 16443220117) (lf 1135026961187029036) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061472918) (lf 860280998456541222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227422780) (lf 9002812825677532119052) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107210772) (lf 9298086833846011674640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 8043681238323460374586) (lf 139100906021021) (lf 139100906021021)) (node (lf 761889) (lf 134153237332024) (lf 761889) (lf 761889)) (node (lf 3244301) (lf 7305757411287486660628) (lf 3244301) (lf 3244301))) (node (node (lf 1269903) (lf 981890277923356696) (lf 1269903) (lf 1269903)) (node (lf 1646665) (lf 9298276019115222040654) (lf 1646665) (lf 1646665)) (node (lf 1925323) (lf 882782497342062600) (lf 1925323) (lf 1925323)) (node (lf 3375425) (lf 8117450188125295378468) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 891816085010481208) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 819750793317302316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 860277698713649172) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 972886377069330440) (lf 16577880247) (lf 16577880247))) (node (node (lf 2214731785) (lf 8043483056850111528976) (lf 1098987168515031110) (lf 2214731785)) (node (lf 1107989974220161190) (lf 8043681231726390607918) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426865689) (lf 105014501376038) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093889000144529899582) (lf 7748515293456293724172) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1286173) (lf 783712100156669976) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 7896107289032050409536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 945863686705791044) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 7969939277134040809492) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 119852807913496) (lf 270361) (lf 270361)) (node (lf 5973286921) (lf 122608834625599) (lf 5973286921) (lf 5973286921)) (node (lf 7584211023) (lf 909808493555515400) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 9002776811174164250662) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 7453286339975785627690) (lf 1138823)) (node (lf 1315106069256880132) (lf 1116978477548273692) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893197963) (lf 108864469516296) (lf 13893197963) (lf 13893197963)) (node (lf 8255348851) (lf 945847186716147720) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624254603) (lf 109964249595948) (lf 972892974139195448) (lf 13624254603)) (node (lf 16174817425) (lf 927847081589604396) (lf 16174817425) (lf 16174817425)) (node (lf 64327672078421) (lf 105013293416468) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284696) (lf 6936642381429482881036) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7748434236364146507923) (lf 7084369458605781860368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 864791189650931766) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 122607492333618) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 8117306064141126238228) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638229) (lf 136347495268376) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953940559313576148996) (lf 8043708267617806041160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 111063493050442) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9002776810074652622884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 7453376411968333201450) (lf 2483134469)) (node (lf 1368229) (lf 9297996768450533867548) (lf 1368229) (lf 1368229)) (node (lf 120959836651660) (lf 860277698176778252) (lf 120959836651660) (lf 120959836651660)) (node (lf 9224480056519836713138) (lf 945853783786012680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246859) (lf 1135017068199903304) (lf 891816087292264508) (lf 10537246859)) (node (lf 133603213631667) (lf 1117005965339246636) (lf 133603213631667) (lf 133603213631667)) (node (lf 12617969311018801217558) (lf 909832139095752740) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846315739) (lf 6936723446222775697420) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 9298023783451228373008) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 981884780365381686) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369885) (lf 107764957872184) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 801722104512135188) (lf 3227907) (lf 3227907))) (node (node (lf 270351) (lf 1135007169977434136) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 9298276015816687157320) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 1099000919121363032) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 990882084149461028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 8117414167024857743410) (lf 4764803079)) (node (lf 1053944578863022218) (lf 8043708243428550230044) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 1004413776973873164) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 972880879511109640) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892722831) (lf 963849490866044944) (lf 945863680867319876) (lf 13892722831)) (node (lf 134153036513428) (lf 6863008546213539004462) (lf 134153036513428) (lf 134153036513428)) (node (lf 48934106603593) (lf 122606687027238) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980598973) (lf 909804095509299212) (lf 16980598973) (lf 16980598973))) (node (node (lf 6107144219) (lf 1116971880478834704) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 9150512904345811009594) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 1004411581171810364) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 846758100785922068) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 927851479636181016) (lf 1564823) (lf 1564823)) (node (lf 5973286983) (lf 1135024762163740756) (lf 5973286983) (lf 5973286983)) (node (lf 16846250187) (lf 972854491231649800) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 891802893152731172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 103361072824376) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 837769590141796396) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 860280997248581652) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 945866977925742600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 819734300642869264) (lf 8117540285406610391122) (lf 1204243)) (node (lf 35737953558553) (lf 9150512897748741242926) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043081) (lf 105014769418282) (lf 136903762043081) (lf 136903762043081)) (node (lf 2105567) (lf 9002893890470824935436) (lf 2105567) (lf 2105567))) (node (node (lf 51129505521677) (lf 900805692213133336) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 9298059838636526469184) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 107764958167108) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8117540251321749930004) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 1080981565829988376) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303684) (lf 122604941836296) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 1098959680723648520) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 891803990382542886) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3227987) (lf 1098969576328593446) (lf 548869)) (node (lf 319523) (lf 1117024657037197336) (lf 319523) (lf 319523)) (node (lf 14497161412) (lf 105014500835336) (lf 14497161412) (lf 14497161412)) (node (lf 16040911055) (lf 882795691481792520) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 4496654360) (lf 972885277557686328) (lf 1812045835)) (node (lf 131403384971407) (lf 963870381587218476) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 860290892853379092) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122665) (lf 990907372917112840) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422773267) (lf 79170474704912) (lf 1098993765584797778) (lf 3422773267)) (node (lf 1405189058262908952) (lf 1135002771931168814) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16644776136) (lf 1004410480452206634) (lf 16644776136) (lf 16644776136)) (node (lf 2056383) (lf 8117540246923703418892) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 1116978477548142616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 981890277923520576) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1004418178912763974) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 6567788577942053109796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3408225) (lf 972870983906426922) (lf 1335435)) (node (lf 10847144907794593103878) (lf 6863008536317934354460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 122609640030216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 93462246801416) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 900827140072210486) (lf 1098997064119550008) (lf 13624500363)) (node (lf 11289668611578869858322) (lf 1116998268757737516) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 860280998322323492) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200461528) (lf 6567779557548658819084) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10182981046450943836164) (lf 9297978747454954586128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001260109995) (lf 7600959378354602573878) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 7453232284685629177876) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 900815587817930776) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 981894675970031688) (lf 15369543813) (lf 15369543813)) (node (lf 7986815079) (lf 990907379560972370) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 7453286336677250744356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 9002920928561263624234) (lf 10000375941)) (node (lf 58827026571307) (lf 8855301932278463594524) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532717255) (lf 1004396184787566604) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329300565) (lf 107756703383560) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 702640716170477700) (lf 136350381572180) (lf 9002956967253887303740) (lf 702640716170477700)) (node (lf 12685041813) (lf 136347495596076) (lf 12685041813) (lf 12685041813)) (node (lf 119311441748119) (lf 1004421475165995044) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 7453250294686092181516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759301641) (lf 9150485859658302554128) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 7379562422871689527354) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353181) (lf 122609640030264) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 909808493555810324) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850932691550222) (lf 1080966172666970136) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 118211393151111) (lf 1135020364117213262) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 134153237332072) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 7453331372673524531236) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 9002902918560800620594) (lf 11208351879)) (node (lf 33538124849165) (lf 1116978477548601372) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052682723344) (lf 990896930777956364) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8121147447) (lf 945863679390810120) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 702640709660016656) (lf 990899677141106756) (lf 13892968591)) (node (lf 31339772796967) (lf 7084387489496965791790) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 891817740720455718) (lf 5973401625) (lf 5973401625)) (node (lf 16980549821) (lf 1098955282677432332) (lf 16980549821) (lf 16980549821))) (node (node (lf 14698127515) (lf 8855419019271705673744) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 8855419042361449857082) (lf 516143) (lf 516143)) (node (lf 876579) (lf 105015977771068) (lf 876579) (lf 876579)) (node (lf 3490073) (lf 882786897804951572) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1117002666804314136) (lf 1318945) (lf 1318945)) (node (lf 5973286981) (lf 1135039055815114836) (lf 5973286981) (lf 5973286981)) (node (lf 2072811) (lf 747678904554258440) (lf 2072811) (lf 2072811)) (node (lf 3260741) (lf 8117540260117842952228) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 7748515307749944885286) (lf 155659)) (node (lf 1368227) (lf 864776894657429532) (lf 1368227) (lf 1368227)) (node (lf 58829979607051) (lf 105015306240008) (lf 58829979607051) (lf 58829979607051)) (node (lf 1974385) (lf 972867685371379720) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 117660831105048) (lf 972886377069330488) (lf 5033287691)) (node (lf 1974447) (lf 864793387331960876) (lf 1974447) (lf 1974447)) (node (lf 51132995625029) (lf 1004411578487455764) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305946681) (lf 118754235842568) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 1134986279256424464) (lf 1098999263142936668) (lf 12013707411)) (node (lf 32439015923739) (lf 7379535399074901999670) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278171) (lf 945860936517435434) (lf 51133398278171) (lf 51133398278171)) (node (lf 1958111) (lf 9003001976861882023948) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736230924) (lf 102258474057752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 9150566950839874437184) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 122608834904134) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 765702100364902436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8117414162626811232298) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 8855256896282189807644) (lf 15503581351) (lf 15503581351)) (node (lf 1810635) (lf 120959097602056) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 945849385739436040) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 1080971125838446656) (lf 7748515319844572790844) (lf 24740957921293)) (node (lf 12550856883) (lf 963880277192015916) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 122606552809508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255266907) (lf 7748371178268217606156) (lf 8255266907) (lf 8255266907))) (node (node (lf 1237015) (lf 9150422809263519252496) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 9298059833138968330294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 105015306682418) (lf 8389369947) (lf 8389369947)) (node (lf 17249018097) (lf 765693304271880212) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 837769590141796376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 8855401035659521736776) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1098993770618060882) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 801730900605157412) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 972870984980430890) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 900805693018800156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 860290892316508172) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272316500) (lf 118753161838600) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301739535) (lf 783705503086870544) (lf 990895279094595644) (lf 5301739535)) (node (lf 16443138197) (lf 1135024762163740716) (lf 16443138197) (lf 16443138197)) (node (lf 135804116066455) (lf 122606553202724) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619420) (lf 765688909446594572) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 31338296188937) (lf 8043708236831480463376) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472891) (lf 9150449853951027707962) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 122610311200824) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 81370840236052) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 927847081589604376) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 9298140911126400680014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 765688905285599240) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 9002857874867945439268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 9003001997752602951730) (lf 13356032135)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 1098955282677489676) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 1098986069003108360) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143082815497) (lf 7600761199080276983824) (lf 972886378143219782) (lf 18143082815497)) (node (lf 135801968418983) (lf 9150449847353957941294) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901717) (lf 972882534013272102) (lf 8120901717) (lf 8120901717)) (node (lf 1056887) (lf 8117414146134136815628) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 9298239956233342550032) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9298276008120105762874) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 9002902902068126203924) (lf 3490077) (lf 3490077))) (node (node (lf 270365) (lf 1117005965339246616) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 9298239996915272777818) (lf 48933166948361) (lf 48933166948361)) (node (lf 2072805) (lf 846758097832804360) (lf 2072805) (lf 2072805)) (node (lf 3211591) (lf 9003001990056021557284) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 7969903258232626429990) (lf 1204357)) (node (lf 1315075282931302404) (lf 963856087935975452) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99740291233317385788735498) (lf 122608163454984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974511) (lf 91263223513096) (lf 1974511) (lf 1974511))) (node (node (lf 9597722763) (lf 1080953531236483100) (lf 972888576092618808) (lf 9597722763)) (node (lf 1581201) (lf 1116994970222805036) (lf 1581201) (lf 1581201)) (node (lf 46734814781461) (lf 972882532805312532) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445145505848) (lf 6051198665889813790732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 9297996782744185028662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 105014769811498) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8658067577) (lf 6936714443421567451156) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186381) (lf 5637505048) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 9298276011418640646208) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 972888583004946506) (lf 2007269) (lf 2007269)) (node (lf 3244331) (lf 7969759141945038684196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 7969876238833885413418) (lf 2483101701)) (node (lf 127005875364007) (lf 837755298235498524) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832672909) (lf 134153237331976) (lf 14832672909) (lf 14832672909)) (node (lf 16846315731) (lf 882803388063301640) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652997285959254020) (lf 981894683016511560) (lf 9002893916859104002108) (lf 9887652997285959254020)) (node (lf 16308986035) (lf 1135017065582231596) (lf 16308986035) (lf 16308986035)) (node (lf 65426781003847) (lf 1004410480049553444) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 9002749775282748817420) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175943) (lf 864770298930003984) (lf 3691175943) (lf 3691175943)) (node (lf 35738222026797) (lf 9150512902146787754038) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 1099000916571226162) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 9002776801278559600660) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 100061195714584) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821732469624815622) (lf 9298140907827865796680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 118760074444888) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 891802890870915108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1098971775352242218) (lf 1006706695)) (node (lf 837765199679471754) (lf 9298059818845317169180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647241) (lf 891817738975625228) (lf 647241) (lf 647241)) (node (lf 16712114419) (lf 882808885621522440) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 900799095143333904) (lf 891820485338775620) (lf 9731956875)) (node (lf 16443023509) (lf 1117024657037197356) (lf 16443023509) (lf 16443023509)) (node (lf 9076798001593970114710) (lf 860285396503117862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824769596) (lf 846753699786588172) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84628054252200188107210760) (lf 963849490866536464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559197) (lf 8855337977568157040698) (lf 12953559197) (lf 12953559197)) (node (lf 1585337443753328672) (lf 134155384815672) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3293453) (lf 7453331363877431509012) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1080969471201902616) (lf 1564827) (lf 1564827)) (node (lf 4899528773) (lf 981902372551442516) (lf 4899528773) (lf 4899528773)) (node (lf 1925291) (lf 891789696731021320) (lf 1925291) (lf 1925291)) (node (lf 3408193) (lf 882795693897973796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 945859281344233528) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 900815587817930796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 1004392886789505044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 990900775847247880) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 8855139796094808195088) (lf 972888577166475338) (lf 9731956877)) (node (lf 1107989974220161174) (lf 9150485876150976970798) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 122606687420454) (lf 8120901705) (lf 8120901705)) (node (lf 2105595) (lf 7969876222341210996748) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 819740897712504856) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 8043681241621995257920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1004418178778546244) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 131948912214040) (lf 4362346513) (lf 4362346513)) (node (lf 7047028745) (lf 122609103093823) (lf 7047028745) (lf 7047028745)) (node (lf 7584210991) (lf 945837291111350280) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 9002812839971183280166) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 9002812842170206535722) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1134992876326191132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772377291) (lf 122608834625544) (lf 15772377291) (lf 15772377291)) (node (lf 7852679251) (lf 972868784883023880) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 990907372917112888) (lf 11476787339)) (node (lf 131954281660560) (lf 105558753935404) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076821) (lf 122605479460884) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477940) (lf 7748299120674179547148) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1220629) (lf 7379517363785671557136) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 7896071254737473241142) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855771) (lf 882810542271004722) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034801) (lf 9002749779680795328532) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 138546786959384) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 8855365006862502707272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 122609103339594) (lf 16443547813) (lf 16443547813)) (node (lf 3522861) (lf 801730897383931940) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 9002902914162754109482) (lf 4630618117)) (node (lf 1360036) (lf 7379562406379015110684) (lf 1360036) (lf 1360036)) (node (lf 1695823) (lf 1004392886252634124) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 972875381952888840) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720901) (lf 113255335444515) (lf 8117477222917199183932) (lf 86321394720901)) (node (lf 133602945163411) (lf 1135020364117164076) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104419557713788950) (lf 1004413778584485924) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 7600959357463881646096) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 1080963973643927606) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 122608700391480) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 9002812830075578630164) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 864793387331960856) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 963883575726997582) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 120959097700444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 90166933258276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 846774593460338738) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 8855364982673246896156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 925769) (lf 945860934504169484) (lf 925769) (lf 925769)) (node (lf 16712114405) (lf 990895278289027080) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 981863889643962384) (lf 9002956971651933814852) (lf 11745222795)) (node (lf 134152365310100) (lf 7084369475098456277038) (lf 134152365310100) (lf 134152365310100)) (node (lf 66526426882133) (lf 860290894061338662) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249050869) (lf 945832893065134092) (lf 17249050869) (lf 17249050869))) (node (node (lf 6107389979) (lf 1134986279256752144) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 9298086856935755857978) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827459) (lf 945860937725395004) (lf 827459) (lf 827459)) (node (lf 3293461) (lf 9002857866071852417044) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 109956800512024) (lf 1826967) (lf 1826967)) (node (lf 7047028807) (lf 1080983764853276756) (lf 7047028807) (lf 7047028807)) (node (lf 16846250155) (lf 990868890009567240) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 7969903257133114802212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 79167186206736) (lf 1098981670956531768) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 864791188308672556) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 1004396185324437524) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 972888576092618760) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 837748699420786704) (lf 972892975212986450) (lf 1543675923)) (node (lf 66524816023607) (lf 963865983540953134) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 122606955462698) (lf 136354006221000) (lf 136354006221000)) (node (lf 2105535) (lf 9002902897670079692812) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 927827290380009496) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559201) (lf 927847081992372288) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 122608700686404) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 972858890352525332) (lf 3178789) (lf 3178789))) (node (node (lf 12953329821) (lf 1117010363385823256) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 105013292728328) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 765702099425329160) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 909818389160460326) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p33587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e62e7824e81c7038c11c51898c7646228abc38722ad45c61c49170a27f0dac89f51258a8a4492144c36f051111562a7845484af084412b425b8422096a12cc21104b114862a58520884f0e4c213444f8a9e113a226c54f0899114e2a7845285eb0db417a42f986da0be217dc36d05f511f61ca847c86670dac199432d86d60cb2195c36b065508ee107823a84bb084412e4283813e0a0a242c395090911fe1ca847e87a30e441e844d78a9a135a26ac54d09a9134e2a684d285e70db417942f786da0bda161c2130585097e108825e87a70e441e943cf87220f3a1e5c39107950f361c883cc89070e5424144d18a9a13421c2c3690709481e2ff91228a53152c29445258a961492291c54b0a45149e2a58526a3ef0e448fb51bf872a46fa8d5c2112355454e2a69152a2bf0db48af520582aa20a43b2c85f0ec9480e021839e902b20bc40a47b990be1ee2900c64f073e47fe3f48856a027040c8e64f299e52404a8fec27b013e096a8fdc75f10ad47e62f185e90b0d47de03785b707a547d610986bb0d6a0b0a8f9c0e301be00ba1cfc387073d47c63948556957b2b5c22c8abca3df1ca4278853b024247548bd91e6a3db47b424584a509423d828f6d1ed093212547b151ed9eea12b486c500f8d7215143754481872a1202794d1ed1e5212b480751ed8932125479251eb868647a629d8b64a3cf07b419c91e582b606228f1c49921b5477e256849921b906ee39091df08d6206440d887510da20944089193037612fa8f0c72109de14ec8ea81ef0ee320c40c487e10ee12d960fd8b64a3bf057c35991dd88d6145a8edc6bb065913fe2a684fea3b317f42fd8586a3af20a442ec85f10b947560f7853b0aad474e13c8258a3a33da4872848d21bd473e7c190e9092e44128e6c387008604948cd839e890318ec24051cb952e292451d8337143940662a68677077e1352809cf2d2032125c8094481823612028e4c9d913920cdc4ce4b658e52155c8bc9120952f2d945538339152d0cbe1b5832ea38f044424151c5a38a123c2438fd2a38b3f8424d8fd0a387153428151c1858600bc128816d066146fe2a5854d08f916d62da85b10e250aae10582aa96cb0cf41a18b4e95a7299c5b2833917152b36566846b15a546f61ca8111090146ee35d832ea3731cb41c251b7872a12028dac5a900ba170403f91b390861d3e411874ea36307f41aa854723590cc61b58330a35f0dac35d8330a35b05940d951ab8bc2029c12e51a98b1a17028d3c6090c0a161a1cdc387073546968d290e307ca43528d2c3f107b643ba8d1d1a302a2052c74d51a39dc2052475051a187e216341cf519f92d223e429b8970a33b1c0437b86a4849f082404a824e8fd3208c3f4475f90461d7a8cdc7eb0ec31f4c3b04e6b9d0e3a4c24a8e6aa333466425584931d15466674384991d25465e2ba85770d8d46562b6856f0d8d08e6383870304720a228c9c4ef0aad0dee38d836103f60d141bd51918e3a0de28c7c6b70e561c4a8c6c3910a9e15341e947ab90ca1eaa8c5c0dd01f5462608d848485d70d9417551878e921f928bbc36122ed461601c839ca3070e4403480e707a5460626d84e713f50afe0179127057e0bda8bfc7d50f4321d43d0517d839e078407d517b904e1dae436876a8d6f1adc35a85868bb3176430644518a9e039c22851798fba20b6417882ca2ef07ec1be517586d61b0c2fd8712836f152c1b586c50e2506d60da81c9036d45ce2568103024d08762c7821ca2e316b403283b6a2db01f48b3c7810e93219c3a44743a14a393c8b387428d4f08143bf821c8d471a9c37c86a2a2cf00e401b9167210d1d0e3a1838722d91d0e3a1916d8b32421a3a1ce4f07e245b43f487430f0e166c2c48fbb22df081410e516d8b120e728b5c0f10169087e1028261043d45a60638191033607928b3c5a11f7545960ba812ca2c71fa43a191618f0e445a39fc73f10aa19428afc67b02860bda8aec77f222d1fe63fc88650fc5456e1f490a4843700fc10482630b2a086a8acc1a70259455e2c88043095a0e828aac499020a049a8a9c67b0286134a8a8c1ef038e155c3b988751049453e093914d8f0a1d76423875c8eeb14640e3881b10da1dd2430c767105e21828a5c5d70b0e00a412e51498d7214928a3c09b018d451632785630b81450e7a082d31ea1450616982c51e7d44fe361832ca27b026c13c825aa26f043408581e4a2671eac43288508f1716ac89b85c122661e2a898c5a92262001a228c60b08a144ee2a78450a2731e4c3fac8230fe91fb643287f88e6f1cdc3f65137800a00042d58226a26b1fb4899c86510751e564328794a2631fd42e08743108544be3f787fa860f1f0418348098e7e2022003c007000244b62d483b4907b170439dc73b10791ec639f87b08fdf1cec3f748078ffa216c40343a9871e0ea23c6c8670f191ebe432878a8f2f1ebc42d8796a25716ac2e05129827a05040175127827e04ec01751258d72059c29251238a96106422841c5838a070435683190daa1f1c43a8868a2430d841bd4283841e0a0c12b511f89e213bc26d89fea23b072c0e981b2a23707340ea81b2a233129c24790a0a22f081410d5115841e15dc15e823aa2271bfc37b8165065d4446033806b03c93a5e8889113006600dc74b5113a222379401e8dcaa22300d401d80411b99) (ReplayFast.packedGroup 6 0x4b063328694950f04c40998a86a56b046408a81e4a56713e42788baaa4eb13dc27789de96cf1ab43558b66a4df03942ff926ea41705941984bd183fa030c06c80fa883f059c20f8526979b2f1422d895c96d72f3422d896896bb07541d58449097a11a42914b0b8a7213c45b24afd9772115c5e84abd84560a2231ac25b0c0649d2064c635161617b44a981fd157a11642a380c3236203ec1468b5d0192446c14b8afd04860cd45c185f7241609d2585c5ed12a607f456b8bd10a8e030c8d8828d16d603ec58582430192446c14b9253066a2e4c905c7a103f61f54905495392a625b422d8bd092a7119422c8952a55f182c0738452a5034abc56b416382c6486e070921aa4b30cdc121922a8c6b4ad49408451085e18d41aa8165237649640da8279059608fa31ac5ef08a210742ea842f08560e4c073860b06de153c8d58289041e08bc116822b047a1adc2c392b30dc61c4c31a86730c664b040b092c3035e072c08e52c3833a44da960c02f00a6064c0ce814503c94ace0da8129025600ba940d2b50bda4a0495952bf86324adc89052bd83f64aee12183370d66057c9058319256f1f243eb52b5a56e4ad295cc09b0f394ade2198450a56b17b406192b3853e4ac60ff835b23714abe232890ca55b4a141ce479d8bae096a3ccc5f7066e090c13587990f3a1e843ed8275037a48328bfd17f04e949661aa9258a55707ec90552298d6648a291fc541247d4aa6954895308ae251a954c46108b62e82953c165237548b694a8171245a0cc2947c15b0d6614c418c928f03154a9602d8228a5471aac36a52a1a51e062294fc13b05e54a6e29c81f525354a760a184d4a53713c494cc55723221b4a94bc7bf0de9071612181c4a52b10840b78526a527106437b86fb2523149c0ea913aa51f1dbc3e7514b80b616ac8a5528d808e031a945c1d50a4d4a2605a92878eb21faa942c5c125071cec3f2528183fa462a93fd11b01f549f627891daa4f746442ab5279868649aa93bc7650fb20df293ac5e1227549ce2d983d0a43b1ae490e5271877a113a916c25b04ae1784916526f877a114a0c3c121030d49b640d8826a4d744840c592698ede1f72933d237073d499628384d0a4c718d433e526182c2058c017525f82ce06ca92ed00f0362496e31791bca4b305948d752578ce61c4a92ac6350e25494e2fc8274a4a307fc8d6524f8b82493639d8780a4971884419515d8e6a4572913c347244d49260ad86ad0631491e2eb8258a48b16741d452438e3a490689086d510aa1f5a91fc6b9247b059c90e523b83fa030c8c55239a2de48de3c487eaa46b0de48e88156a467449c17c52318d8a14a2917c66902721302160c6bf02d20b04199522d82e2149a915c15f0d660c62914c15f0a31489e38e9120a44b059c29352238b6e0f42910c1d501f5487e0ae85370d56146290ec4190a4d486e20e80a8a433106422851c190921e843e391c104e9071635686d5038a21a43d08274a42f05c43628526a42b0ee422752138772114c908c70909a9483e0f6920d8e4e4482136d12104da1e743ed520b8e524482904d17b031547f60ad818aa3a71ae4293484f8fbe213a8e8c7670fb947060e08318a36b057435591dca34317e413b51938aae1b548c8c855104d461606181aea2e720d44125169813e029c89d514b8e821dea8a0c1c7107144f62c89200a25b0ee426a487d8e3621ee29e855690f3084c8e04877808e45a215fc36d057d06ee33281ba90eb0f948da486da3da4742435c7212325219e108914a90cb00e48d0485f841e474a42dc361232121361c39184905f0e24896421f8b26087a10ec2050439208e0219172903f0b448a047e1842244f2153c20b054d085e102821686fb0d841be427586ce09d2126c2090499105e1c5841687670e241d943b787120eda176c36505d908a61038228844f081c113427786ce09da209c38b08250c561b1831484e70d9c1394219840a0862156c20b05590aa610582a886f30d841bc437786c20dda1bac36106e90e761c3839c87330e1c1cc43a1870e0e82239c38d08e50ed61c483b488e30e3423847778fc21dda3efc7e10fbd1f463f087d08f7f1f843df47a98fc21ea23cfc7e10f3d1da63f08768838f20bc0e3476f905e1dba3e9c82f103d1d9e417876680231f4c00847898fa61e223acc7d30eb11d463e987508f6b1f4c3da474190461d02401c82310051d5e41187569097213442547a7909a1e9a3cec84d0f39203642f880c9027217c409485590da21aa40dc86d1035202e436880a8f9321b43e4479b90da1e6a41ac87510691d1643a8744903321d440c480f90ea203a3e3c8750f8d1ede43a87b6908f211c42a47c5908e1f12400c85b10011ff642d87fc8eab216c3aa47c390ce1f0a419c86510651cd64328734900b219440246f590fa1bd2439c8770de920e643d86f4906f21e437a483590e61bd22b4c8350ad120ce41985688efb20e42b4477b906e15a20e3c77b038d1de63bc81c68eef1df40e347738eee071a3a2c773038d00463a280108e831d04008473d8e7a004239cc73900211cd639a801086270d8c189431786c60c5a18cc363063110461c58410882b0e2c20a4475871a11d28f8c21123f9476e0fd91f0a38f0dac8ed51498a9645228dcc369237146ee1b591baa363030c8d85177872a471a127c72922ed)) (q (ReplayFast.packedGroup 6 0x10ac62d8441012a4db29bbc07d236616fa9bad37508722fea9bac85126a232e41318c0aa68b1a4c2e0533390a2363465c8037266600f4022800126424dd46b68c5308664d146b8537590a2363465c8037266600f40009321087210ac62b8c5b268b0f7c91bc441076936760a681249b1b21449908d8d19721c1c1b5871103c2075c1b78369186600dc91b9345087210ec2198d7d0a4e11546ce83eb08020f6c2208af1173a2dc45a987eb03f61e2495d9116a68b32e410a8439269d48de6198c6b246e156c9ba523798d64dec65c8c33006e4d149bb8d170b9e36742158d7d222e48dc1ed537b9972214413193511a2d4dd642893211b1a017465c82150ab24d3c2158d9d07c21104045912f07694d166358cb9186600dc88b8851264236343bf87870fda1fa41ed8d7d08563674220808b08250f6e65c803707b60e7265cd34519724dd4601803318794d169ba8cb9268a4dea9bec7fd107d4cee99d80390066314a99dcc19007e2fea65cccb926764dd49bdc43919694de62d485bea6ef4d444284cb990a232e49ba9351194d4dd611e88509973214411e8cb8a6e71d4c3f68412a6e32fec1f28c56a6df2fec02e8c5699734cec4289321199a32e465a8c3d0856022465e83df0882173c20987fb0fde20bc02e8c02a6db173c417912fa25e104a9b5c01307514cee428933b047a333299dc58d10a24c8499d839d0fca1cec3f587510fc61cdc11e8cb918064cbe02e85a9265d0f6e428932107e20f6c6c653698c5e46da9b3c2fd11f94d968b79363a46e0e729a2c04526894d8658c830116f54d7e082836b06da337c16186311b5d32ae08181051956337c660535da30e0e7a9adc089011634149958d70a6b300e41cf918700f94d5e0818c828fe71cfc3f9535580721fac3f287510e7601fc18091a8a6a71d4403f4a7f86020c0c53f535186d60db41b7931984b24c6412b534fa69e163c2c68cb4a69f35f42ca8ccca69b0b8c9a482daa69734141308d58a6930dac1b69347821e0b0a430c86102a94d1601c8c02a687211c3275013895a404a9a0c045268245ba972c04102924b929a0c7810e764bf299fd26722dd4cf602e814900fd4cee1ec83f118394ce604d825ea66f022405a53358f12445a999d3210b523072998c78904394cbe417807d08ba16fa996c07d0b7e03ac307829ea6570dac1b793298bc2029c12f5327806e0872926d24d0b7d4c962e78412951f162c547480990121fca927c58f249e0872468c8d105fe23528a6c10322992a3e3108a8ea6471d043c3532186da0dbc98fc5b700de08ea98ed31d263e36ec3468db6a63f1a4c3478dc6a63b35246a8868b1aa94c6e020814922994c662ba801d04754c5e0d286eaa62b01142ca9239a4720e82989c78922dd4c463c48218a61f19fc283530d82a201fa985c08b260b1e1c3ab80b699f302542e7841499eb022c05b41ab8dd206ac1af4a8f8d16129432747bd86822a3a3b3c7bd0ece0552677c785108e192a673cadf06022692428c851047d338e317866299bf0dac1b68cdb823618ec1614cd78602276a66ac21718f31e0c05a4c0797260c0459147a98f521bd2428c8511882335466d836b0dfe0db4386836919ea301c63c82d705960b4467c869f19ae337c346830d162a2d3c17e91c8980f21446208cd519b60dac1b6836919c6339c16682d319ae337c1868c07029226bc4c782ff068a472432e89ca99cf33d44288c4119aa336c1b586ff0e1a0dbc67c869f0d1a301c0a489ab133a090c4e44ce390a2310466a8cdb06d60dbc1b48c07029226fc4d28243132131061b5836f2609214666d86ff0e1a0da498582d105a631e467c885119ea1a7c3468c0702922762428ccf518824c2c1688c7900760b4c67c82c519ae336c2c5868d10a212942568cef19c601442d083a907f6301c673814910e94c2e6208cdb06d6073c0eb836d06d2337c985930d05ae31e40d6817f1416283450782ff0676472c32e8a1ea61b337c67c8c412616336c37f870d19ea1a7c346930d13394c2e132930aa61b0db41b48a8b954e0bf4545530b99aa4c261b5836f248d2146310810326120aac3d987ab0ebe214409283030c9d4c2617f82fd024a47ec3275307811202da3c1c7550f054c1604d8256a29b04948a6821ca6070f942d4805d076d4c0609292ffa29a45ba97ec3d90b5246a297dc36f06d20a7a97cc4c323794bde37f870d0d3d4bd6310864ea5e718bc8bb52d989d64b62978c3630d5a20d25cfc7b70fa924fe5cf846508b224fa5cfc94508b62e7a977c47b09ad495631c92548dab1ab436a52ed8082085a975c1cd22754ba639a875b02494b9e06181fd03654b9603f92e3a2ce45ba970c665026607d40aa8763101e13041d58400a5bf05c43628524a5331c6c94c52dd81ae0364017431782b61ab418b42ed8cd204e417652db8a7a062a96cc1330cca12fa96bc45913294b563df88309743449c01782b105ed2bf657e845f08b22e82969c45f08ae297a968c45914a54b3e0f7815d0a6248269048556a51f07bc9474b0f961e16ec5895275860204c433382ec976349d44fc84ed13cd13de27b8bb0a59b060c0c28ea0a5974b2456a8531143d4b26297853d14314b1e3568b5489ef13e427b52c58286135a961c52f1311055e0fa815697634b0c5d884fb13c14b0e27284e713cd13de27b84e313fd) (ReplayFast.packedGroup 6 0x142c4fa49c58a964e944ea89c5067628129d4c54b06ba4e949d3ca050a7227d29d2c52f0a5a27ea929c0d524a527ae2a6854f13d64e9422d829b11b94e4e2a582671ad21b949c953a58a9a153c4f5845913f94e8e2a6854f177e116c4ab517f81aa17e48bf5391895a125c6e4939d1b594e263aa874aa70f36e41fb8c2a824b31b42c693872722319409293a527124e8c1cf87eb0ea231b42a6854f17fa4e9c8fb938d18b14e9e5fe8c4300b613ec03f5389a722319409293a5271231b29d2c489274231829d1c03917f94e261c3938910861fa44328bfc824b31b49c88c3b00864e1c2c68c6509460e7c3f2873b271230ec02193870b1a3194251839f0fd61d849d184fb02494e8e2a6854b01fa04140818c61189218ec24253a18a9a152c9cd53918dfa1c2c9c88045008630fc61d82d7273f1a7c8e1539198da4e1c9c8539d8c5e46fa9cdc11108fd4e6633f8502a72f0e548c453958dd24e4e0d48548a72316341ce87e50e764e249c7c67f23854e363f2873b0fd61d443f18737265d4e2e62c91f718854e262c6854d0a9e4bf462c91f7188616ac2e0938787e22ff29c2c5f10baa10f236bc71b0dad4e0e53493818a5e298a9bfc6c502e20cc29bdc347068226fa920c71d0d5649029bac6270d5a0ab2911c06f2445475e29c864510d6475c34a52d386a646ea968d2d325a22932961d2c313054dc639786a4a6db4a0c2df535f87da16349a25221839248829a8c30b04b94d3e032822690a3022c42853498aca11d28a7c267229d45863ab9160a673116c208533388e6002c1db52ff8d9a29a2962c2790f3949ae2c79116a29f05fc8a79116a473141c8e4872f0e254726283866f0a0145662d5805b044d36be2d483e500ba0ed262dc5a907ca316a404c475101220ba6d5c5ab2549357e3c687389a031d840924cd18cf64b12666c4070795332601e80371ba9218e391837910c61a520d5c36b06d206aa588c2e7162133063a287d4997b07b49354b1186d60db41b78b1115c2090c5424cb5a5fe049a653c109194d32c62ca8045222d329e31484749533052c03f48638fbe218a3bec2ad0f6a1df242bc34715310236328933910ad017e103808d00be0042650c047192704440964c758afa198a638c30d135d30f628584748497158c155421f86d60db466f821f18e2092c65a8c3d1982324c66882cf0c620b2463a82c3092e005c0128ca1018e0f6c0758d13180532860e781d7087606c2649c21f049630f46498c41194d324e10f824b196a31c461e8c9306d60db416180fd19be330424a861f1941324e66f8cc1092a187c2be9333194e324c6504cab8e6a1d6a650c43b0866332465e80950b9e142c23a88070829324e66f8cc1092a187c0018cab18ea0b1c6588c930fce211c32886cd08763322649ccc1188b12541d0424b859a0b2c638821f19be092c6228ca11b5e371c8ac84971aaa30dc643c3e902924732125cccd18e2092a63ec69f152f1a348e5424ba61218fc66f836b0dfe1c341b482cb058a092c63e8d0f19fa34040218c8722aa1a7c68b868d152d321e3ae87e722ad092e6438c831a8a010c256861f020a0e1c1ed82071aa230442d5886500b61f8c3d787351066092c1134c879926321c6af84ad020a359c60a923907e24732649c63f0dfe1c3434f8c931b5632746198497020a05241f591cc99270dac1b4868d239248e46498bff0c3e125401c83f1240148e63468043095a0524612861f07d24802666c63f06d61bfc386836905960b146458d591a7a35f434f8c190d1a05248e44c7198e2162c2c88d7c98e3087c622858d1b8e16341668ccc988b32d41668d80843f08549a78c71043e311464e8cdf1b56125c08280451aa245bc3c3875f024a0524619515981fa4d7a6d3c30106062c72689c05b07d64d62638cc451af901e602d814900f1087e6228d7d008a087c62fd31310b1087e02282cf19be087c62f8c71092a48e210fc2c7269215f430d810f059e337c0238da72666371c328821f1a021b348ac8d12843f087c6b3534b85fe0c0c4d0421f808a087c3c393398fd20e82999c36b06de4ce26d3c0472666011c24a84a722b2369a999cdaf091e45646e1532d80b601fa622cc45008a4c4610e87870fd235b26c6c4951a131a343274cb987b6315e112823e988b314c622821d043201046458c41058e4d2a622cc190f021cec3c3874f07b616ac1b7836900b600dc1fb932c90a3142c20a43db9972315c1ed8045006e4dd460c43db90a2315c9a88cb91b1a163c99083db1a120f7c10e877f0f0e1e0439b874f0fd21cec1ce932f26ea34121edcc571972098c1ed843918890f6e65c8d8d0b1e08743bf87870f021cdc3a787e90e760f6c60c8d6d87d20e721edccb91b1a163c4289321265e0f6c6b64c57a6da32e46c6858f18ae4c4401b91170efe1e1c3c087370e9e1cec9975311997236342c7937126664c443fb53719b1a4db462b83df0b5232e42c791170f0e1e043f4873b073a16fc3078c1906de0da421c917d053d315e65c8d8d0b1e214499082190efe1e1c39b87570fd24ccc60e8cb91b1a163c428932107b635b421c8c5726df03c499b536d997236342c7885126424dbc01b91170efe1e1c3c087370e9e1cec9b6932f87ee4cba9b7c85126a2302a9b6d3511a11316e02e9236988b21449a88d8d2642315c622937126de))) (q (q (ReplayFast.packedGroup 6 0x2562239c0ab03c6074407d854b0a9e11cc5e0845b12b111ce05581e303a203ec0ec854b0a9e0edc16a81b308b62972206c45b179d0ede0e881d90a9623d40d985390dce25aa1d7d39d0156078c0e881d90a96326c64881af192a142c1d78c0101f603c447a43af9922326c9ce8c950a16152c0c28c890a7614f43738be2875b163c0e3c03d222d02362858ca6810f0b5c65f406183ea071a02fc0871b72017c9ce8dad011a1bf438580611b82121c352829c80c301849d7429d89f615342738bda810f017c0308d7f273a36b40f1854d03a2153c28083fb186a363c0438dc1086e10a463680fb1b3e034e07884412492252a043c0611afe10e4295805f186a021c6b4939d1b5a078c2a681d103b2152c63681b301f603c40c288f311ea11ac478408780be021c16a8c9e81a312d42208bbe810f023461a81491aa501860438ccf0b2a011402f939d1b5a01842478dc12722327c069843b18da4e4c049d363222d021e02f806127221032030c05f010e018402180452776327a043c595199e017c0468d5305ae327c0a48c3480c3017c9ce8dad00c204140848c9f059e34c2030cbeb01a60e7c3f18cf71b1e017c2a684d9100a4e746d6838d0a96153c0308bc111862f5c23a80d1075e189439a8087053a0244049881c853b017c9ce8dad0a9615345eb84b7011a04cc2a78bc103ea2fe40e3c7770886154c37a4087811a152c2a68bd70266153c5e081f517f2370404387771062476c22d8459170e256414e8bde810f021c0498c6d0862367a030cbeb01a60e7c3f18cf71b1e017c9ce8dad00c214542a68503088202340fa88050e6e017c9ce8dad071a2fe46cf93a91a32082406881c708e6158c1db83ad0c4a018c3ba43ad80be1534297865d17b9071e1c6846d075901865f580d3073e1f8c67b8d8f00be13649ce8dad071a152c2a788bf00c21cd404281c71b3e0ec62ea8426838f017c9ce8dad0a16022c6e0843b18d9018602f939d1b5a153c2a68bbf096e11b40468133117e07d41c68bf900c20ec441985150eee071c41888210a32142c6e085570e361b945e345198d5e2fe46cf85192752154c68c85cb1071145628785151b81207640e8d9ea6eb01942d683b499ef017c2a6808d1aa6034c0ef870b0a9e47dc67b82f9186a052402d9359193e116c16793b71661103616b8c9e875b152c2a783af075a1cd44198085081a171c2138d9e97d736e404686fd0a9a1c2c27384fb0d4a2f6a069c54d07aa034c2808db89407187c501915480bf017c6bf843917d537262a5854f0882142c52e4beb80be35fc5f5842b1b3d2fae9cb8c3518da017c6bf8dc903c6074407d80f10882363c5f5939f26e94eb62a6854b08fe46fc00f857723194e7e295850b273e36b25f5c54b17d60fec22b8942a73f370463681d103b24e8464f81af030223c29cbcc3518da017c6bf8dc903c607442a780fb01e2252a6e4cdc9272e327c25593b11b814e5e6e493a11b5a12449bac4351b8149262a6854b0a9e2534235894e80bf37249cb805f1b72208e37e870b273d017e02f8045199e010c64f8dc90b22034c1cc87e7108e354c347864f0c420b2c69845158a2a10bc6cf481da752346202fc08d00be19fc8e184fb1b7111c6030873480bf372402f861f0b220e849a187e680bf11c46e4859107421f9c42387e30f561fac0468bf90a9a152c6d68395231234c49d686210ec216441c388230206194432781e902ba4dd415682ab0a6e145c1a08131103a20843dc87d10eee49d402f924888e337242c883a10fce211c3f587610a9a152c2388dad072a46246988621276637049d08c9f104614f43284beb811a1bf42a6870b0a9636e434e84fb09ce2faa9d9cdc90fce211c3f587610b224ecc364854d0a960e548c48d312742152464f817510454ece6e4854d0a960e548c48d310c42192433f8bd70a064eca238cdc90b220e843f188050c3e11c437e870b273e4eca9cbc4ad092a4e5c64f53bb85ae333a39fc73f0fcd4ee622c8bdea76f0b9c69853b581e211044a74a63815607440ec854b023e06040d7850b0926298a9d9c54b0dfa1c2c6dc869d09ca2f829d8c4ad275f10d46bf53ada742327a680cd010fd54eae2a58a690a622f8a9d4c54b0a9e27ae05385e1084d271607888f091bf0074063408d93d6078c0e8854b011a36b49d48c6d01f630d407888df08d6236a046c08d275231b2046c54b237e15f42a7854d08fe00942138d9f071615dc00f918d1b1e4e8464f84811a62082c07e89c5011a1b242a481750076022c091875b0e6a017461a53a9887627129cbd3a11b59034e1f78c3481a303440698734811b27149d4843508764e5c6bf8c6d0dca00fc9d08dc91b5a164430f849501194ea664f89c5086a10ec6bf8c6d272e151c37493911ad205fc4c05397938a10ec0f181d10a9e27c422d80fb11c94b0e2a593a8a3f715342a59396940747ec32849c59b821c1437e870b0a96271434f92c30dd60d749d58a030a62261a9d5cd530dfa1c2c4e2869f1b921a3c8e18db8a74f0bdc17c82b3274b08cc2c352c39b824e946e0854b274d27166e0854b138a4eac502d2c30a6214f450253ab8a9a152c32e8659237e140c6d68db9090e4ea64fa8531130127166e087050dfa15340e881d90a964ea46b48385036606c416793a1065e36b44e2865d0a0610cc6dc8d9f090e) (ReplayFast.packedGroup 6 0x2ac38281e30dfa07440ec854b05a2166c1978385047a03ec62281750a921d64622870b0e0a18f41c3805f0e1e078c2a6854f0d92179c2f6829f051209744338085003a168c2dc80b5079a0f548d485bf0e3e31b40f581371a3a1a3469b41eb9b621a346a34137841607ac3d581090c52004415582ad1066032c1b281370cce1ac40ad85c9228131b66ca8da11a4a18a424a8650988b02dc98380850116343461ac5d704b9021e2a586e50a9205d405b808b010d2fde6bb8cb71a420424314823d1a7e0aac1738ce497e71e0c21a8a5b8156017c0f186fd03a21c2c6b68cb705ae360c34f8d3f183603ec34680f112191e0e21a93a100be152c2c7803d14b61b942a4817517e61fac6b68d73011602dc3c183ac97e700f4566c58f2669296e01e805f0b1e10d452d916301a5296e01e805f0b1e08143b484351ae635dc5eb8d210716022c0848629075a1dfc3d5873510660ab42e385cf0616341c42f8ce500b6306a069c05f0dfa153438580d3073a1a74479c3d50a01230e2d585a9103b32948fb8cba8ed30b3c8fd843500be1da4165877b8a9e32dc6698cc3197e163401f849501160e8455c87eb0eb2116c05a4769859e10d402f858f007a445c3c288470f0e1fa48fd86fd0e161a7c069877a896f187c6c640d38ed20e7406984b68ef7163c2a6854b1b0635dc69f861f0d1a2b34327476987da0e72343c1fb0e520df42b3d17923b512de6bc8dbd188a36921d7c2c505a63204651820b249504d60308135086a323209ac0611922022c02f803f0b1a03bc1ce87eb0eb2152c09a854902ea02cc0788c00826b03bc2c6803f073a1f9439d84b90b8219fc3728ca30d16470c64c40ef87e23002068c6e50a910186055805f0a9a07440ec854f075e018464d8c9117e606bc651838b0116162c0688c8d007e129c1d087e30fd61f943d787ed0ea21d6439d84b709b212e43bd84150ace17242e6881d191e47dc63d8c0100b60fc40778735235201fc11481350d021a34343876902a920766518c9b191a129c2c5803f07421f8c3f6808b015607440ec81af09b21dec40ac44108211dee25c84a70b1600fc1d087e7108e1f8c39b838b17e615342a5850b0a2232541ca91891902082c31092f50d021a1c41985c9081620e440a877b097612fc1ec806307691dee2a6854f0a62296a25cc54d0a9e16ac2d48c7b23ee323a25bcca319363234253805f0dfa1c2c2a58c990d3a1a2c221c44317c10346651805f0dfa1c2c0688c990d3a1a2c24e847391e6110e2988a6681a3034464a850b0156078c0e8854b0886300407d83f708e511162a5854f07be11045ce44438156078c0e8854b0a9e0fec6478c0101f64ed2068c38f01160e2c2a6854b231232048df847f041615dc07e801f231a300464780330882017439c87ef1b5d01861d780ab03c607442a5854f01a2110c9d08061088a12dc35783fb01f612e46c38c27088203c44a585158a5a253a25cc3af01a2110c0308445096e1abc25c84910a291abe2a685008a2b02ac0f181d107f6364407d8c390a1f1104078924889730ebc068844300c2142c0558518896f4e8437e870b0d3a15442a58dbd1b4a124440e444581a20ebc221806127424e3c222447381e2250a222c54d0a9611146de8db1090e230a222c0ab00be1a2c6d284910b9501ee03d868d0d16352a03dcdbd0d26355a030c07b08e636849d08d9509222fdc05581e30dfa15340e8870b0a96153c34e850107f6361461180fb01e2252c46d895912ae111409986af0a1e12dc03044738a9a11cc2818d9880f714549d08d951b42187c02f858b09220e3461a804f18da1dec3fa874f0b322fdc05581e30a9a07442a583a907aa0fec61180fb1b0a00cc078895700ba36bc25c84b7088a01ec4ac850f0a1a0182636c205041632fc1658d24986b15342a785ab0b5233ac8fb8d8482fb19fc97e40ef807e05f407780b28ed31da437a4bf98aca15849994beb8dde13025ebc54d0a9e16ac2d4885399ca47dc6b7483d8c9e20f442948f38a962f8246ec54d0a9e33c48fb8d889187142c2728bd6904315342a78cfb23ee364240ec50b17c103461d780d081a715341ea850481a337149d08da91b3602ac0f181d10a9e20746bd804f0b320ea41ea80d11b6a0fec07d80d281a3122c068481d81560e5c21e47758a9a153c2d585a9076f33cc8fb8d8a875f0ebc1db844288df175c2f84443815610f21dbc59d009e0ea41ea939d088614541db8db51b5203446da80ab03c615340e884f109b603ec61880f111b90346045838b0a9a153c23780d11b1511be05581e30a9a07442a5854f23ee33cc07d8c31040e016c9d1803301e201f44ac874708de1cd21dbd39d076e15446d243b78156142c2e58487076e03c461543b78156078c0e880fb0a760eda2e5c50b0a33078c0e8854b0a9e2f0422d80fb12b114566cc84738aa2366a221c0ab0b3a013c1d4939d03c615340e8854f07f603ec28a8bf71b2a366c6118d8508e603c4287850d0a5a252c4ab85530aaa110c22284b70972450228ac0ab03c6074407d859d009e0ea41fd939d0a9e14546d480d39862034c6c545158156078c0e880fb0b3a013c1d483fb273a153c239850b184e361c07884410a5a252a239c0ab03a207642a584730a2a0b540d98a188a2b152c29d8ac288e702ac0f181d101f6152c23980af0a76)) (q (ReplayFast.packedGroup 6 0x1da422085cb18b11df633f843917ae163c2e088450f1245bc01b8c1a8ed3152c2a7865d088b2f0429c8bce85f7017c2c782490ed203bc9d0859700c2017c17d8445009e10d4215843918d20ea462e8c610b970fec63284870b9511162c793a117ae35dc6728d3f059e3484314810905ce0aac3d687b10f1a1e14114800122dd0bee3b480ef2742018417d8125088a35da17dc0ef274201840ef870b0a96153c21a842b087231a41678c5d18863164630844118920bec2858c4d05ce2cca3b4c0ef2742018414a876918c210e46bb47698a9e15348fb829501de01840e881d90a96111409a8c5918aa31a42158c5d05aa110428581b3178214ec6e4444580be10cc21c8d731ade10ec6bd850b088a470c1fe4295852a017a092c12518a903be02f806118761da41ea80ef191a04de2cc81368ed3018461d805f000631dc14a843919190a562c78249808a4d9209bc04b0751000e09b843b0005091e1f183d91af104de0308c3b00be077c37e870b189a08f417c8c4305ae1a7c63981370d1a316416b8c7327423184026824716820b9c1658c48848f12542458c5518ca16840f5c3fb075104de626805f2742318437e870b0d3e31cc34681eb096a04da0f5d3a118c215345ed848b026f470c6324135824a10d462a4005959a29c2001c061000630ec2198c91000a04d409b8ca300be1c1437e81d103b21c2c16281b119120cc4642838518f904de02f8ca30b1631fc2e78209071612e464086210ad21cec642868d0b82117c2de413580c230ec0028c7f19361c140ec82cd05a632041998c89061a152c2198c9108724e746468c95091e142c5b040058092166c38281d90bae026c12e8135065e0b3400241358bae026c12e879d06a60d442f88295228d00162eb87050dfa07440ec81b10dd6451c14d85f08007166c38286fd03b20b4400185d705960b5c19786eb04b20a3c2f840038006092400282d103b21c14198805f0dfa1c2c16b82cb0d3e1bac21c8c4718a231cc62481371899001621c8c6880070b4402f83870b1a0fa4092813508660014001803905ae0b2c0f58d9b1a2a1dd46b28dc51a5a173c310830d0ef907ae2c68769274207ac24783990fc62014123868d0c3e30f46a147699872163425383990fce1f94423873b2289092616881d90e0a0cc402f86fd0e16341c6bd8d5b05ae0b2c6c1869f0dd6348469f81378d9a0c343468b6e826b0b4402f813507d204943f187e70fca10cc40288470e760b5c16581370eea353c6e2868d235104de2c681372742091c0f584a70d1a187c32886cd1a75091e6d08db11a6e142c2478ca6826f16348d492fd0ac616ac41084a72401018602f854b0a9e01849d48783085e17542158427010a091c09b82491952345468382d1026a340c3f581850eb202dc05980f110cd0926124854b0a9e17542138085085610bc02f8769026a1fac3f287590e76296c05981750a96153c2ea842717e7009400a812c94b70fa42c68a5b18092afe22d8abe94b70b5c2328c130b8a1a3461c4769996e35ec1688d5b04ca061498387590fd6017c3b48a5a849310ac21780ab00be078c0e881d901f609243ac87eb026a32dc6bd82d101e2356c0d98265030a239a124c0f10491244e13283af830a02da124c0ab03c6074407d854b0a9e17542138085085610bc02f854d266e02cc13281750ed2092465b83e91ada1f8c3f587e50e6e1d4439d932f00fa32ec02d91f71949092602f87050dfa1c2c2a582d105ae35ac6b286eb0d3e34ec346919e848f02ac387870503c607440ec84b918fe31dc64683e9070e163401f839d0fc61fac3ac8c0101f603c499b80b317e60ebc162823d048e0924199828912252fde94191a897df187c3274acd8a622fba3c1c03d00c21e0c131805f0b1e10ac9d493111a0d1e0e01e805f0b1e2b343f58d6d0f052b3601e8acd00bd2fce64d818519111e0e2a580610a9e17542138085085600f402f858f22c22f5c01e858f016a1194230924d222d1dee2209374896f0fc442641358b1a35b2069c3f126a9021e53380af12b9018609a8061086a021c09b805f086a1da49d0870503b21c2c3bd84b705a2166c16b82cb01a608f431e832f0fc61f9c3f287af108e1cec3c18d571a6e33ec61c82e71b551e0e37e870b0d3e017c21a876927421e0c8e1807a8f07017c3c1886707e246a42b185ab0c9e12546764867982e0994606478380be1c3c2a6870b0a9e175c433825d0b4616e400e85c107aa0f3225bc54b272a1dec25b93a11986017c21a876919660994654878301a6334c3f384950c3e211c327867f0d16470c66347838bae1c140ec86e50b2e0b3c2f8832f051e096225bc77b00be10d43b4870503b2152c1318267096e1b942cb82cf0a9206a46b68d03065e1f941f485d710be1cec2f88ce10c1e16ac2df44b784ce1dec02f84350ed24e842a580d3096e4e546b544b78fce211c02f84350ed24e843c18d61096e34ea3c1c54b27291dee21a93a10a9635cc1c5808b0ef632dc13393951ab51dee6bb8215059608f46908bf719ca306c10581090f66016c3a047698b1e1da2043c061026a10d402f8783026e021c3b4c58d0b1632dc16b8d82826f00fc0198c1a810f018409a878317e61fac02f81370eb2021c21a93a10ef504de3c18bf30fd61d6404393a1086a1da43f187ab17ee1f9439d87e7108e) (q (ReplayFast.packedGroup 6 0x12e40f583d90b1a10a41748043020a0e7c3f187eb100a1d843c4812722de10cc21d808c88530f643be408d997e332c214808d059232b225cc1eb07b2000c021858d05d20a561cf87e50e76032c14a446d8e424b3a214cccb030632ca207cbc308b6256a14ec39f0fca1cec14ad38f0b8105f60be8003047d05f617481eb052a33941ec84ff0b1a0e7c3f2873b053a33c40be91c28817142c9a48850852b102c67682e903d6152c2a7840f19d611045e0850b0529103e604811f03c607440ec8429085a33cc0d78c4301f606044e2401180ba0e24065854d0a96153c22088bf177e2f046d7846d0fee1fbc008840f0ad1102e14e8cf1273a208a14ec1eb07c6102c25c8ce50a1e0ba414e8c088a1f15342a7806101de310c9d0842d19da33ac25a8441173512e60f583e30196163427f84b9000603bc652820511860e2425a8489073e1f8c39b880517f220cc30f862919f60b3c66c44b989fe163420581eb07c61534174839f0fce211c25c8ced096a2e9225cc54d0a9612e227fc043008a000c65244b9872a46249ce8cd9151e33ea205c40b03d60eac26c83fc886f4e649a042e985d210dc25c8d83094a208c6bc44b9895a128c4118dbc886f12e417481eb273a35dc2c68043094636946a38437184d12e617481eb092e12346bc83ab0a9a10042804437a386052433f887485d307ac17484370972129421a88231b6912e621a8dc4886f1bf42a6870b0956127c5668dbc85d34e74174843503c607446188da9087210ac6348d9b01f6143a174d39d023e078c0e881d90a9e14ac2498c27087210ac07d8c61035e365422080f1030223ba0f5c437097207ac2c6885300a2162c4108589000610e427f843510ce10ac6c58d85273a298c174459f81e202ca0f5c1eb19d210dc11e84b8853b052c4ef41eb886e12e40018b610a9a153c9d682e9071a0a74410859f03d621040098051079a214c1ea881c908310dc25c8003053a20842cf81eb275a0ba41c68b6109fe214c1f8881d90ca1f9439d881d23862d841f880cb0cfe46a240ecb6111ba052c20389de89ff153c2a691f707520fec46e840b8aa20a5621a8cf283d74eb41748295092e23740f58852853b4eb417484370972000c24c93ad05d20e34205867f0d160a72205c39116de18fc2a7854d23ee10dc25c8b6101961bf4385840b0d3a13fc2e088430fd2219442986498b4207ae02881ea89ff1534479440b96c2032c20585c107aa0fe427f88dc8817153c5e2854b17c223145b080cb1076210c42088330fd2211c20588650c9233ac429852f085233ca25cc54d0a9e207221bc4b901de10dc9d082e894b720cc3534437871a12e421b806110ce2d845eb87870fd2219452d4bd7a64e2d8252dc43910a715342a78852886f03bc5b0854d0a9e4e84174843723ee296c6008bd71add3006030843910cd296e4108491092a296a21bc0ef27420ba467484371042122c24a88dd19ca0fec357443781de4e84174806110ce011c5b0843719ca2f5e1f8877c886f33a42ce8437075233cc1fd848711b912e62a6854f1802237425c8bd705d2126424b84931042296c8fb8ce507f616749b583cc97af15342a5939d08fe46fc410801f0aee12ac256918d14b7362c21a8d6e8973296c082810317ae0ba431d84b894b72d8498d8a5a98032d8401b858f02960a548a684b923f60ba4082930097eb163c98d800b25c90a56252848d05292f5e2a6854b01fa041424282e8979f1b9c2f84b6f8a9a152c30f862105d2462425c4b33808245ba501c105091a36724ffc4990c9d1e0e3d5820b10660ab42e39350897315342a784b88eeb060c3668a02852b0a54410429da386237214ad39d05d1032e2d485ab0196237414a806110ce1e0c174829d090e12243ba843717ad0a762d585a914b6032c46e86930e161bf4352829d13f11e0e14a93a101dd12e669191f719b10a5606585a90b56237452d814d0e161bf435286930a9a27fc26d89f8819716ac2d48a5b0ab2153406591fb16c2208c14a82e9020a140425c8bd716664c6c166878296670fec5b744b9820a125c64342e98a9a153c67691f71b0d032e2d585a914b62ccc25c82e9019600d460f40cb8b5616a452d8b3309722d840a480cb0f060ba438286fd03b21c2c8e1869f16de0b4c32e832f1aba27ec4cb833f13852dbe2d4939d1b0e125c2498bd7086a1dd2174c5ab0ab2168c2a6854b0a9e47dc1e5918d19b230241ea83fb003e040c0a48bd7239a125c23f8cec81972ccc25c85ab0b52296c2ac85a30a9a153c8b787870e9e032c8fb8c0902922dba065c5ab0b52296c2ac916f0f021cec3c287c50f0e1d3c3af877f0f562ccc25c85630a9a2fd46918103055a0aac1748b610292048c8e1850102b619fc1ea85c50612020c9728727067207b40658cc122412dbe2a6854f079646341ea805500fd2d862a6854f183e47dc6044b33823e0a5600187830a9a208c28083d505292b3634f850294b715342a78d4123ee3372461d3a119d9219e2a6854f27151f863d787468f1b011499f47838a9a153c461477d81de000c030805f27420a546618c3f086610e421d8cbf196e332c2c6848f07321f8c402808d059e32b23b4c09b04b5172e2eb87e0826b018409a8c6885f71d443fb429581de4e842cb806100be0bec14a877d026a31546308c69009e10ac1d48c5d0a16) (ReplayFast.packedGroup 6 0x44a426a4d9981d207926c7c5410a4d24164828457120534c626a8d3109a1363604f825a9b1746dc2944d8583a6135a6bfd27b0da912be257846919a135ce08283d89adf04840c64d6d82ce150c2934d6b8a8a4892430c8610d2935a618d82589ac30abc8af4d5d83d21c5c29e84fb1ab749ec36b4139827212fa6abc46508b224126a9d17b0aad350e02e930305f70bec03e4d4190aa1b5a64fcc9f19c934ee38d85390aad34de23584be96870c0c17e8b428ad307f42b443778a7a0d1c1bb4d31827a120a692c2af25a50bae09882ea8e731d2439c4d23867a47f2690c5270a4205ac8db4d1da3a2143a260c66509813466098815499b3048419e8cd89a1b47dc2004d098b52493a683c4e717b1340e02e8c8726f133fe89b814499f713c427d8ac699ef0ee43064cf182e205a42414ced8906134a675c03717fa0f9402e916c99d3050c17c4093808a024a672c5ad269d216e1a3885a99c3206c3eb4cdd807a458499b418f86360b7a0c6c18d0372063a66cc15b23c1333e0df818899931ee41754cc78a521522661c31b06bd32fe5bc8b2b05fa279265dc1f32469328e04c8ca2996b32d41fa83e71c0d32d670783eb1fa532ce6538a0709e22f92656c171066532ae02d8c76973f1c8c0f98b9e9953116c5c04ca789f613bc4fb4c0989f213ec5dc4bb198122ec2652c74700f911b627d846c91bf004c46f4ca3832e031a64fc7930fea45c264acab506062a6a5cfd275173e0de2648c2ff1319323e37d87090cbe1a7a644c32104b90dde8ed917906ed321e8d9807c990b017463b46b38d6645ca640c025018d31fe11582f88f1f1d543c74c7d8cce1a5a63bc03918ed31ee22d8aba98ef01f48c3884c98db05941974c658fd212da142c2850c193166655812698ab00e41f8805b22b21f863f0807c98a307f40d64c4d8c42040c1564c49a6da0e72623c127001e02da622c1030119310e051825a987f0a1412c4c3d91ce23fc1a0890e857f160c15f4acd8ce62b3261dc58b1a111dd6249877492270224489493f8e2e24fa61cc1ef25b5308e38d929a983f1b1491641bb89ca06ea25cc1ef0971062e298818a979f165c5e74c178b564d7a606c03f0741302627d92b2980314d48da4b618b2a2d82429c13f10a52ff601b926a97f301146644bf58ce64bba18bc341062d107e2a1841e97af07b49134bbf8a8248725cec543247921961c3886486ef1ca41bb4b9b823e000a5b7c54b22492d86022839c896f163425b4acd8b0a160c894802f07821352547c52d24f9298e0fe927e938b1074070844e92a319ec94e493f89de475a175c66705d52316462894308b62e72479c88d127d23760b38524918b118422b894e911f1af444748c380da0f3245fd1a51cea0f5c734488f82ce11dc2a18524911b118422f845712a1219e03481e490a708c417c481d903a2eb427889e8903b13b427c89fa8d3b2074429869d07be39b2429c853103b0fac40e48538d3a3992420c3e11fb9208608183d8903b0fdc1f090d68d3b0fa41eb8e788ad3153c06e81e48a1f07cc0aa44ff841e0e442db86b6897314c42ab44b5911a223c2c3421b89ca086a21bc4f10a763df2214c6030b0d0f8e0f7872924f10ba604d825c852b1cac34e424783fe0e120c5c15d03de062a10dc721258105f63ef824e811b18841554011802202349ce817d043631946d2843500c236d4531842b1b31086e046939d0aa2086c21a8da8843707ac1f1821b023e1df210dc1eb00220f8c25a83ab0a9a03bc1748405174905f621c808d802207ac123877d011a0ba400881eb048e1634021839f0fca1cec3f587510fc60eac2a6840302fa086c2738ba484371cdc021858d002207ac9978c2a82fb00440f583ab08060ba412389de811b02349ce8d76811b02340f580111af212d417482470a9a2e940f583ab07f902360088d7903d6000c0778cb7274235dc25a858f1af207ac12383ab0a9a306c2018037174a13c427788748023153400888f30ef9004610d808d02fa32dc2c7939d1aee0ba40828041002231548a78d5b0dce0a541ecc04119690a562a58175030215246bd4011811a05f410d8cb700824e746bb810505d2163c0f584331ae6306c9ce80111aed086e14a821b02fa0ba40f583e503c6074421c80fb07b211042158cbf17ea350a1ecc3e50196153c6d7894b0e6e03c4232883b187e163c2df429583d6086c1f2877c8437086c030843917f9086e9ce8c27087210d42158bfd1862298c611417d847a05f2046c295043610dc04681eb07b21634214800305d2010c08284ff073e1fac3b08c1709722ff2214c295086e02340f5842903d60f642c682e9008604141cf87eb0ec21e248b78cb3097230fa14ac21b011a0b4c14a81eb07b21df427fc03903d60f642c682e926ba4cf214ac1eb07b216345fe8c0500c200ec8b782e924cd086e21b808d03d60f642c680cb052a0114626806105d204141cf914f0fd61f9469d87890e76086c2df8cff0c1e0a762cb85d7179d0a5604681eb07b2163414e8c3f00060ba40218294853b07ac03082e9053912e60bf8126853b0f64065858d00c200ec14e4437811a4e746308d4700c200ec0f583d90b1a0ba41cf87eb0ea200ec99e8c26811b07ac1ec858d273a05f4046843705d2010c1cf87eb0f1208f48b78cc2886f16342a6800301de4e8421b8cc2811b))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c39087db1096117c58c8a3f02620c046cf8b7290971c845a1884a94771c842e887030be62d5458e8b4b087210ac1b2866724421acc2938b86944328c42e88259141e29045198a21048603742e8870316aa290c21c842b2442113c29383fb148a14b48264437824210da518c6e91679261e5c9845f16f5212e5918a4722f62e223edc9d708be27320c3c1e9030d05560aa879986ba07f4061854724fd159e01e924e8a23212c30a4269887603ea0aac5d1051a0a6c288815513ea261c14b828d0536055428887090ba245e42f78b0f0e5227d49af87db10961f5c3cd87d50f421f7441687d90eca0f542f98567145a28943cc935504d1289638887030e1e1bec1a98a24945b27d438887030e1e1bec19a91cb144b1bac6da82b7059a084c2c385b5047d052e0a58f4093eb1bec38489bb8cba1a7a4c3c4d9080a33dc88f897597b6139c4fc4799a3d212e45f284590ba22d545f08bc5087225d2134c729143a29bc5188a25130e28ec30a813104861e640ab827304d200cc2d5924e8a231c2428884d90df61a945d849838832113a4bad221177d213e3938615109e4832463c34306722a52288c28d053645e42f78155052e159c38186fb0e121444375869f12e9144638486590cba4d7c3ee882d0e522bf4288842923aa231a2b3c6fb0e1214ac372869f0ace4d7a4bac3350a2247a45d5845f17c91446537845f14a905562f7828d053645e42e887090a222c3c0aa84d90ba228b230ec4fb2439055628886c9183e0d4c374829b052e4b6c1468723066a44843ea87c70fba20b43ec885d0eca0f5433f83610ba203ac38185f316aa10e421592210a4e476c4c1866705fe31f434a88350b1618740aa897523d212e44fa415585fe1c8c09889bb197600d40aa4c1f8a220a5c146829b0cfe4b6c2e887030df62cf4375863f16aa10e421592210a4e307c18182ff12ee26348f589b6983f1c8c1be87d90fba2174416869523b6199c4c14b558802101c67b8502967b1b9421a897d080d28b62028cf7145713ec277921c93771c8c5cf81311976055402d84ab00fa1944423874c9307260c25c91d51679260e515852d145925f62e887030df61bac21a850319ee1002288c723052e4b6c14d87090a220df48908303130625f490289ba8a2319fc5d8829b0bde0a348bc85d10e121444587d163112a072c0ed80fb15eb02ec0609126912b458c9d34681a2c6050c6748dad2749144614d828d0ace260c98790a50e4614ac3ec885d0faa17bc8bc83610ba203ac38185f31c9e0fdc44a8bcf06a6429c12c858b0d02409c41a8b0f18ee421c21c842b2442425c293851116aa2bd41218ab0961f015402d92352001225629587230e061bec37590790c7e196434a88952542199c19c8c1f161d33761318cdc93070c0c17f8982912f11645cc4895a5a210a444b845f112936d68e38db523754dae1318fe6a6cb072c0ed80faa6bf4b6c9af9365240a472c9555365a6aa4aac1a18a8b13394d7e1ba837d0e4e4d7a4ddc3430672263a4bec97d08be26124c1c9b308be26ea4bac98312f225cc92c8974a6c7141c5d88742a6bf29bc1a18ad6a6bb0e441c783fea6ab28c417e89869393272417e8b1499ef16bc67b535190aa1b529a7c45b16e14d26032822891d714c44b5487b8e2e13ec43d48e991d223ac1a08928a68340642c347618ec221123ddc7a70f7523a619d834711d1480642a86ce9277068410149258236120a48ec2af24020cba468c92511a20c0c180891c924b24ec47182fd12494cfe1e38070a67b115c4aa5337877a01c299ac2b30c7925de4bd82ff12ed4cce4df82ff135d46fe22f91be9aff14f46bf5179872245e298dc4c3080145e61c9917926230374227530781b201c2981c5ad21dd301e4dd82ff13ad2d0e5a18c06a60300dc8b68216a5eb017402d9014a5df4bbc1fb83df1ce94bbe74783e121dd4b965bc8bb90606279296dc1fb03de07d44bd52c190a62e82959d2b307da0fe472b52b3a16a0fbc73052a18a6214ec5d3529d92a213da94dc5af07954a0e5ca8a4706822d3293ec853057d36766e08d9ca4f7163463b4b6982ba056c5b451798af245e291ac7110e061c3c37d9234a4f3026404b81e4a4d7004c00a80e8a49701a41e752498bb6096a91ec0a303c948d62da823aa45b125c4325227858a0cca90ec4e513e5481615792d32403074c17b51fd87e237728ebd0a3239b1a348854ccf824214fc38d84f1199d308e356833f18451ace35984b89aa714c40ae9150987314f46a98c38a387176c12c51bf88b227728dac7030df610ec3754c6d86a231b28d2cd9f037e467a636c2b718d9467e09091e0a31b33341fe518988c224128c3c5770afa1832430c1310cce2182621c32d18860cba6dac16d04b53326664877299f736d467d899ca2f704c46cf51798afe183249fc1f5127d1ece3a787b2a2e717442f8517182ca0d44157832ea2c7083c10982f4999f07a42ab8829104e1d943b58ccf02a9458629f914f862e0d040ad92a08853181c214514d856e0cba8a3ca1b068e2b628a2c2fd15193f761158fdca24b011c09650d7932e14e44cf4fdd85660bd2732c6fb0e12195c34f4dc989a613440a083ce9b830e541c884d0951729fc5454db984260e5431d85869b6b13bc67d89969b5b0acc17b4c7d85fe31f26cfc4f103ea048490291d49b3b) (ReplayFast.packedGroup 6 0x181c1e28452a7bf0e4c2cb93dea7631bec37c93b0a4d305ac017444983aa11242944379a4d20de29f8c44d089e1c249f7c1db09ad4a2e226844f0e064a2a918c17124614fb61ac83848d831af43608586a7d717fc89d53e98b2612443668b92a7cf037422953e5809e0ea29f1c049018d4f862e985d50a414f7e2ea8586a7bb185c38953db8f124c9a9ecc01f02594f5e98987fea7ab007c8db409d812e027489d5341871e0e8c9a053d38b560fdc6d583010b814f4631482aaa79f1a4c1fc85c4a2d300cc03e40d38b56016c3f180d30f5e4a923e1c5ff22d21e723a4c7c30e921cec2d5858b0d1a052403c85bd061203ac3078371053d332608080ff02063322994d1c3265244ea9e6c36d0ce21c4a9e4c06f27914f2e337869ea223444411d53c98b6e0f3a9e3c67709a94f1631b86330e254f0e33987130c6e135a9e0c4911fa1474624a8fe2a34318b431587129a970d148904d49825204ac8f94315a56e0c52404c0d523411a5e6a58d4903c9143639481fb06fa1f6442e86650d2e1a5409991d10b760c0c332872903f60d8422c86110d0e0df43ec87d50eca204c41a850f09824b64312850d020a017440451d18606474289ac7d91026130422d9379226a20ba9dfc66d0cd6161a9dec72b2777472434f42e98bae0ba29dbc731275d47e639791f90cd6195434f53b58cca13ac34b53b38cde4ec61dc912d03b6114a8e8c15723a2093a34ac1330cca1c8c1be87d90eca204c42e850f25b2126434a44c1826613ac2605391853e039c3059390a75f0d5c12346b58d721ad438084fd052a196c69883bf0d6d4e9e39689baa74b0ee495740838606093a040c66f09a90006041800101014e8e1a8920aa73315d42be9398a73f04ac06281b4a733120c00f83ce95e316cc38945f58bea17dc5785397887a4e562cc83a8a72716841d45107891e129c883539188a246ac144538f8916427a9c5c06907994db60fb91208f530d9c2fc87a904ed31d62cb8c750be14afe95f844c9d8b18bc23e489d9d8a43aa44dc89b113a00ba9afc6ad03714d562b585750be14c961e592bf87a201a489d41bd8ba617c20dcc33704861c9c2fb81b904ea06f40e092be83731e8c3d087c90faa0c640dc920ca647004402f530f840a016c9918216a5c3074c0ed80a8a23f0e4488f52bb867629c2953c7250e362e52516c53b0a5a29aa1ebca2d21160f5c8494079806a01e20ddc52d03750a162ed82849943069c6504dad8cea36b27eec6751fb90bae18082ea987f176c61f4c6d8d7e31b26b5c6b91ad533a633d8ce897eb04f45fa441f8d82107a93fc355254d49ee27292e0a4cf0b6437382dea23f16bc2c34b1d8e42155a4bac03d1639187688f861d12e92b064cb84e71581496626d84f11331471e1dc89509f2b21b48f684a309123dea7c8cfcd1de2098c8184b87948614c45c34ec9a35610f2757cd071d923e541328eaf092a3ada764c26704c23b2424a8ed09dd73bac24a8ef2849316541244d079a0e3e42762d107092e3e12683c26104ce3b12007c181024e003c05949fd9a0e27dc26d89fc9a0f13c468345b1855e471a142c5b1050948d65598459155548762c783e500ba2c8a3f0c0330fc147a672783f72149469632e85068743129c1d0519fa37e27928bdc09526491236246849f22093dde252849d09163dda506c30d141945e64638aa49f233e441328eaca2db2a7c50a8339152540b67768fc904c640b26e7c2611b9d3e567ce8f91092a3e52850c4a7091e3a2a7f8c2011e930d648dc4dff84ca37fa78ec089030202ca6f8cfe31e3a12647f74cf7958a116455c4cb199621654022926699b312247f24cd58b223fc264acf431ea212547a44c9185c61dc416d4c7d8e6e1dea60fcc1f095a125c8504c1fa11a12648424be197c237c46fb84951bf92f865f084ad092e3a2a5f0ce6f0932399a5edc7e30fda10525c9c61f0ca12e063fc8412912f225c5d44b55932627344e089a72576278a59ecb3d1cc20fa472b4b3d87ee0fac85a49b585fe26d2593c05b164700dc8b6916e8bb3111c2ec49258c76249258ec08904c6335258ccb19147e2a6c19e8b4696372a2c4c84b1996320d0c19c8a909633284419b8a34961f0834110802e948b0c0458d4a3b951632444ce4a318a0e4bba516c3e907be42024ecc9d926a928960ad919e9443496412187cd0f4e494a387c7110e1e27d695a847e918f231c50d8337147127661818976937f090c92949b1992a264a4d2cf77092a3d924c3c05d24f525f62ca8caa9097163c66e47db8e4e0df2049c59501251e665958459164d1dc6087812c8d67090c13945f3841e083411f40d98f3217bc146829b22f217443848b0f01b105560aa845f08b22dc20aacb7908ae2e0206cc5ef051a0a6c8bc8155052e174438189f50fb628c45128b55087210ac910852701b22e2c4ec8b93149228b45b484f1024214ec0fa87250ee2155a06cc5d1051a0a6c2f787db13ea28c406c823f22f228940aa82970be613ec27789d08be71c842e889f516aa10ac51887030872488429385f3109626944bd89b1137e27541b386670d65212e4fa884b08b225f41808a7f161a28a466c8b1c92fb1c844fa8a31144228ec090853b234a3d34851833505ae25f206cc5d10b6248d430680d900de1004215844e8fb727d414d8155052e261c4fa829b02aa)) (q (ReplayFast.packedGroup 6 0x4c24688885d054a098c21c8c628f5b1c3437f86a106da0da410d474990ba0a943a4838b0856365a3a4c74918c6023466293091a22098c0448c97020601041ed930f18511d2642e8439054902361ed81dd03c2073c0eb82d305a236ec64b869702060b9c04687ad07b60dbc61487491b6d21761ed81dd03c2073c0eb838719724c246888b11007e02246658c9712ee34a40818a0d05a636ec34b84ad10ba30a2506c9771a52332c64b8b1101564c24688836b039e075c6b181ad04ca05fc50649779996325c58880ab19724c24688839703ba0dac0f086ff039e075c1b6870d06d20b3466f82c51b7647b434b86a11ac606b4569826502fe29fc4bb4ccb962232e49848d1105a2358c13282cb1a522c5618683db03ba0dac0f081cf03ae0db46654b1199724c24688839707b607741b581e10dfe073c0eb836d0e1a087c6948b111ac60c3466e82d70d2e1a84173931d162933769848d11072e087c6948b111ac60c341ed81dd06d607840e781d706da325c34b82e7135e05246144b11872e087c6948cb9261234441ed81dd03c2073c0eb82d305a236ec64b8697095a2c4266ad3091a2130362538c0c999729f465ec2e70d2d326e2a69256992b4954161431382b60c4a645c4cf07a50ffe06e921307724d941ff842d2621281e5a18a069017074c19744b18aae12c4405882698d31c740ae85371979317e35f914c98a7016c618c58d07e24d6260fcc1f052e236a60fc29908ca27da04fc257013e48f260cc6710d492f3e60f8c94963724946684ae79e06412c1318fe295bf07cc93b4add82124f423dac7b5108929d667f81e494774a1c05949a3876210f2452c92525e60b6a10dc21b163522662ca858f211522062c68cd490ff12242508f04902316342c8910c8f63421c84e84971e951e4640890d48f1719c417b474185620bca1c6cd5f044d0a9665c83db071a347c6be8c191a7a16ac02d82e704521e443d882a5054e0aa4081862119160b5c6c042a58e82310468283db1afa16ac1c68d1f1a7a0b9c60c805b04521e443d882a5061a3564169808d1b011d061ed8d7d0b560e3468f8d3d05ce306402d82290f261e2c103836d18a64cec9ad887f054a1d041c588991ae2090c9958d04854b0f6c6be838d1a3e34f460c82a50206322c16b8d810d1a162c1fb83b690ff314c9ad933b07b635f42d5838d1a3e34f41738c1900b608a43c9820706d61bfc1b6870d114a1d040818c8b05ae360434f868d16290e361c68d3c8f170f6c1b6836f06d234f43c5838d1a3e0b9c56f8a75066e35641688c191a7a0db41b78c8b029226821c6c3db06d60db466d821f059a0b2c6ba935b1b02322c1c68105093200ec60c885d840e016c0a492e88f1734f41b5836d06de0da456e8ae705fa268a353c2fd1335086e1b88a3a82af13ec23087d910ba204c3b2830308ca1c842608133276a086c0ab858b00ba44d21dbc5ab05ce170441d87af0f5608a400582aa815b30c402f80ad1af612dc3f2873b0fd61d443f187af0e6e16343538ccb000600d41db878b265e01fc0f593d31a9d02b605686a71996000c01a83b71ab6017c065878b085a08f46cd8cf31a9e0e2c103814900fe1d1c3d78735044e025413792b91a2902b63538ccb000600d41db8d5b0f16078c0e88c6901f603c403e8d4f0e8e1d340a4887f119a1d744408123015a1cd23c1c05127251a9e3538783087235ea39ec441105d1a9e6188c690e7a37142c986a71b364ea468a8b8181e233725b0d28910991a9e39e8dc50b2631a4045838b076e00f43538205222e1dfc39a8d5b00c11cf639e83b78a9a153c02d805d076d1cf66348b611b364ea468a8089273a36a41c6873d1ab604245c08c9a96c331a41c5808b0e7a356c5b04b81859e34b239ec03d0d4e081439e875522d52d860308c688d4f1a9c3c18d7a8d4f1a9c3c5c05f07ee30c2353c6a7273a36a41c68205087231a401e826304ce34546b293a90bae2f3c6cd860f00be4c8c030808b0b1e032c2df8d5b107647ec39a46a78d4e3454131878b18d1296e5c08b608f1734542198d9b0b9e0e2c6e290ed0b260814618803714b51e0e12483eb18611a9e6e293a91b361e2c878878318d2022c2eb80411ab643b42c982050d4e4ea46cd838b0f561cd462f885f19e647ee02d8c3098bf0c2c18d82ad1a591e0e6e290f11ab61e2c9d48d9b071643b42c9809b23f634b494c8c5f0f054a6602085930d4d47ee04d80412752366c1c590ed0b26081418d825d0b8e296e52d8c5f8196017a5c9c59318be2e4a878c05f00c231a421c8d7b21e209223c5cdc50b2635941338c6901364ae4962826f19e6017c06590f11a9e1a343c5924ea1e30f541f481371af5356e08281031ab543b6310861f1ab734b48fd8da890371c6c6ad4811a1e2125487646ef808a010c78946ed8a7a07bc94c44d18cde134225fc6ef0dda11ac25f851710362042a06c36f0c121c4a904c1ef2411502e304829ea813150494a526982de49a2a03c6c127be149a9f7c5070a060ee49f74b21a2be275649291529373275418182ff137127564ea830116411126226844922754fbe9f78452a80b1b042c384230a4d50060b8923109025002a01c17128031b1419753ff8da24ff643887df224144b633784fd22594fee2cb8662a7f3100428353f78ae6161433153f58b3a0ea400c8586a7e7) (q (ReplayFast.packedGroup 6 0x6a1c7c591073d006e274801b0726222a00dc8ab00360e3c1c883d71172366445884b508b6221225ac8ab00360e441c783d7117d0e5668e824e803713a4455888919e622ac6ba88ab096a006c1c8839511063344280488399e635f444182fd115135f614b8cf29aeb117c1c94d65a796356628086a299e722ac67949bb8e5626ea679c4e9111531a63f6917a98731c0c3754bdb8e621cbc14f48a9853622a249fc35103fa030c8d648c98ce20be2460c71b0aad0d361a68246917f0a6c45c48b38cce22ca45dd0b3092a431245bc7010dd522d60d2843c91670c0449f47398e7201fa455c38f07221002453cef91e061254787489f82ca3562448c71b068a476c8c892a29117221422d84651162366445c482f8e4212e23f9c58b0fe620ba2c1c1330a1d15fe11288088af30d048f2457186560cb40e486f7070913ce900882687270e441c98459262222c2274c38f07221a7226ec34718d104263148108896b12d427984e91112137444544e989c213a445944f389b24d7225ac891118213642c185710afe15e425a84f326ba22d244dd0c7091242da448c89b09b2359444884f11191226e27d84ef111520467e0902b04c63b9a3d8c6ab0e3a1b4a3cbd2b7062d1e460ec87128e7b32f477b42398ce20bd2084c109061a0ab43cb823888e31cfc1cc425d82ca0caa047c08f08e10196102803d01164572016c71b1aa500a638d8c38804710fc8bd401b871e0e4445f88bb049222ec3c882e500ca0e4c00d90971fbe08f487b8d9b202d006e014802d0046006c9ae889b05ca01942bf873d0f6208f46d9880b1156097440882cb059a33ca408c393072a0bd417986f90e021c240e581db0a420e1414488b711064af444f480b855e0bd4179870110151ec69ae80290afe0e547f08fe717b6142c12e830b1af91cf61c88811007208f497a88a70f261cf480d87b12029229e3fa87e9109a12dc2ac923721dd1cf66d59303254901961c883931cea39fc1248e0f047a3a3c70f85a900ca08a43c987f50e791e4645d935d114e1e447278d750492383a6bad35d071e0e5411e8e1f05ce38fc16582cd17c222ca408c3911fb60e4c7ef843b1d62110407888b1262222123c8d35d114e1e4445d8039072209247f48fdb0f6316349c684b68f2322ec1c8823d25ea4d741c78391072a36dc3c882d70f6222240a483011efe3dac2d48a7e8f2300e41c78391072a1e44408884d18ee1f8c3f587e501e21cdc3a8873b197a4cbc21d8d749b6f4d744594db385a60b446794d9b81a612da679cd9b116522ee1c7908726ba22ec4418299052e22e4232888491774d746d982fd0606229c67988ba9b674d744444cf38ae215fc3388cf326e217c26d4c67126e1368e2858cf88b5b16b49a44bdb871e0e4c1ca8fe11fa63f7c7f38e0f238a3e5c2858039073602542e78bda9b370e3c1ca91ed21ca365e7c08497220122be16982d7036922b626c8f949107365c4578d99115a116c14d8882838b0cfc0e24d979b360e441c984591b2d366e2328882980314f40f7871b09b6300493685569b330e441c98d5a9b2f4c444564d818a02472426b4d7d87260e544559231116d35ee0e483849aeb0e3c1ca910921fe123c8714d719ba6373c6e64d658cde37026b1c2af05b5357e87e90e1092a442a6adc5ff0899232627d84e71ab6232433788c09ab713642738dc11181356619886f7275d353e157878a82c3058409481b090c3191427a88609a8307fc1ab81b09a7b04cc3b288130a1e124c25e4d2d83ea21ec96a82ea831f063c17143158d5a0c5228ec7130a3a0862694c6e10db61c4a68fc42f2275345632f86a290b714f442d83471a821f5a688c5d10ba61c4a682d2791b3133fe37b863c99e71cac3524cdfa506337c51c834716d9337e19c92ba98f731ec4854cdd8a82452266ac7090df61a92212c0e10849196e32a865b0b0d30663988c18999713ec4cd4cc59ed212747b24cbd90fe3c0424a8f0a84af096c12b85df065d325e01f839c98c719bc2694c29811602d25a2c391077e04f45a24bf7812e44ea5c9c5910b1a42b25a2c4d308f6161a58bc03f162b16342d58c4895a72b4c5888f8105a24332588c2d705a63d62569cfeb1f920b5478d49d1983e2742212c42522751e362ca878c951b116c4f643b78c420eda53fc3f117ee12da513c3b927cd28363618332937b16ac9a2497780b64c3242cc5b722be08ea3a4d1b30b81178605385e104b508669e28482811b095c0709328808302346948cdf1b4625dc6d989bd1ac6010464b82cb059e33146dd93e90b2621643c48749043101064de8d6312ee36cc0468d2919be368c38386ff039e075c08f8183092606c40208cc5059a36ec37592fe808302346948cdf1b4625dc6d98493137a358c0c181050082049c3ae87850e924bb24dec08d1a52337c4bb8db31b460b1416482c7198a36ec64b885d8b2601042488105172614f41ec47ad962e0cdc546408d90ba0a9421a83db039e075c0ee81e10f5a3314506869705ce1c3437f82d70d4236ec0468d630e0e0db41b48db30dd61b345a28b25060626f2506c08d1ac6073c0eb8c9712ee36cc0d8818319aa0f6c0ee836b03c2073c0eb836d061a32f4513497790ba10d415243af81160eba3d6ccd5011a358c58a874984c23352046c08d198a073c0eb81dd03c21d2434b82d50f5a) (ReplayFast.packedGroup 6 0xc0688c8d0292048a02fc3f5000603440a881228007017c0018c0501a2032c03080ad086a32dc53f854f0d1a334a24bc3eb049107ae01b924e83c7136c27889e083bf2dd427389cc83b32e9427389de83a31a9427b40ef80c210d405640d1800632bc60981e303be15340e881d901a21a5c07785028247017c9918a2d264d03be33f803700c202b402f80cb249e10d41f88d3e81a31bf42a6870b09b21a9430e407b8b22404a008c62105ce31148998c3a8007000c2a680111736140c30e8c990efa36f4615803500be162c03d887513f2362424c93ad1b490046001870b0dfa1a7a001c05f00062e6c0778061015a004421a8d3e80232e6c00180ef0e0a004424b81eb006a4e740a4807f0e8e1ebc6d582e701a20b3469340d1800605240f5803500fe1d343ae8061015a152c082812302ea0342382c54d07aa1e0c2808704892f000c5cd80ef00c202b421a8c1a81df0044065939d0a9a010c2c680ef184e1d8424b85010a060f543a440ef8b1a010c065854d03d60fc40778a030a0619fc8d488430e9e1fa403f88650292125c6a34a0383c6077c0e881d90d2e3694069922c8ec3010c6098c271856305c3b08a0294bb317c2c34a2da2ce28b209ac061015a10ec09a47498cfe4a141cf40ef80be0fe40f580cb0a9a03bc54c8a2b0e9128b601b932c940b034c43248058d422f02205c7ed100a102a222d1570fc61eac0818621188a16448ab84450fce0c049a148f582a228123bec1e303be07440ec8a5c8e0b35e41fc8c1a8a330414021812723360e6a243c0f116c111ce47d852f11e911168ab80431a01018622280610a32153432e850280c31c145e081df03c607440ec8697145a1c1423984870a32018437e81d10a961df25e0c54d0c39297634b8c2b02923262239c48700c211ca516c48700c24b0a3bec30327da2e1a382c4450cba14622a7c05f1b364c8a243c5190bda01843be854b08b228b2222c54d0a96153c24383b10856009423f84450e0a36c42478d828e0b12445e3451980c21c1428c93aa8e0b14b42a5853b0a7229b2243c061088a1c143be8441090e14b429d854b08ae29423bec77d0a6a2972382cda109221c1252ec54b0a9e14ec52e448797821244243848f1b2236f41fd8d828e0b36549d0870497832f0424e84a70e0a4e846d28d8707f635da5e0cdb1275a36423bec54b0a9e14b452e4705895603ba222c0610a3211149d5451980c2152c29e9380888b17b422285310ef911162f680610a9e299422c8a58824b116c5bf40618e0a0d7429581d903a201840d780c3088901863828b9b2742069408f8061024a1462030d3a1023e0184630849118e6315c99141259782142c2958061024a10ac62e4bc7894e35da5e0c06118c12b0e564852f15852b5629c852d15a91c16382852b03b24b9c222c54f088a14b42978bc708b6257a222c54b0a9e223422d844492d714e45e0488d92b214e44b547058a5607440ec81b103664b9c2a785ed08722234382477d8a96153c9dc8bc0824b07440ec81af024a047c03047058e0a1bf408f80610efa4c5c09241eb80b601740f551278c7a161a4bcc4ef23a922b69bd8979067625ea09cc66902712216442891d05ee1bdc456510d8c324f7287fc5e50bd6161a87bc54b01b21cac35c871321e3179c2f78f7ea1df197c32b8586a1db43b44d484fb160943b627784f11355436e021839aa1ab092c11450c787a21a7229bc53724814316121917e96df150c0b38b6e9583496456050ad8a8602f4210843c90cf01b4433504b82e21b1496f8481065d406e7e481ae96df07f48c2454583fe1cb41ad816716de151492e501781ca00ba80accf1237511d6082847495e31c2437d869e8b8b02ec07d45c38b8a15642e14a99806a2a6232dc5af15e1006e00d865a9fd3006c9fa4fe38036501a7efc01b28091b0600d86c09fb7006c9344fc98036498235ac01b0d693e5600d91f89eff006c9df4d49803635227b5c01b24652bd600d8af4912b006c44a468180361a02587c01b161d3d9600d92c08853006c2144f1b80364b725d0c01b174139fe00d91a69ceb006c8ec4879803621e271fc01b231d1ade00d86b69c3f006c8934e0f803644a2017c01b005d161e00d8586908321047094dcf87d2325a1f1c53107c5371629289a29b8300fc1cd4dbb8cde13f49b8479183ae1e426dbc503080935ee0f78d7a805307bc01443d7893a0f5a6d9c0dd1a3d216603788589b3313f49d94d758b0a35d215fc585057d322e2d98c8a9b1f1ae46c74c0d8b223032440c5951101365e2c78b328e831cc49f6413b82761d026bfc729254d16c61a985b0884b180c2124d7d803617cc8f9400f8076003a6bdc71b1afd27661b889d89aeb19d493e4d4387aa462268ec3e51a850afe33a82be891b1294246487b83d221ea679c0e5266d2e7e17e8b9e917f4b9c06192209173037489d4581840246e22b9c5730b0217c2458c213041e08e23fec7fd22f522b60e58384915707fc92f4019803215cc1d448a984c638a2445c6b90dd5181630282889113090c2fb91c10c291f3e0f483170a7a1f3c8a7882d029a2302442c7010df20d2c6bd832e9107130c9114769865e0cac2ef87688b07139c2c1486d8d321a6c38944e98cda16e225ad1ed10da22b46cb43d78942122c86d4393893a126c24390de872348840d6401b9156)))) (q (q (ReplayFast.packedGroup 6 0x109a645c3f71c112d461ef83e11c25292e07c8d110006322a51ec5cf012a1104897877a8bbf177c12c4a3396a228f4519833f14954a661628cac947b0cdc1a28a3ca51322b44c44b5186860d2419e8b50965b2cb45be833f168d2cb61a2833716b526ce59689e713660bfc4e652878c720b6a596d36105fa0c0c59652858baa44ea8ddd18f05ed1d9e098876724e9247e4998947173e247a0a6c14d2375489e02793949913489c1af4bf581463222566cacd168a2fd2941d1f90665369624f8f82965330ac6d24a6b86022ca2002c0050a7a14bc53551f38cf63d92569cfd315a612547f0514f86d6152c2a7c54f23e52e3e38681dd09a9027e8a7809e937326e45c7527d90ee17c2191c5df064532b63628caca4f321dc3634f9d8d1a3e7293bc2c5066649ce0b68169161d49b63988866a4d317bc2f3918ea2d700748b55261a63e457c91143238646096292fc41d22754976784868d1e1549665b786c6a4af000c1e8525583fa06ba91ec5b50e1548e6690847ca46f463c2a552338e020c7c17b522da1de1a7a909c6711375480e26c929ca40312a44d251fd934a12b48e751fb926e236c17e8920a3f3174c8f9c6bf0b0d47b664d86770b0d2246297889098034eec2834b25964a2e5a4b4c3bf0b71258e4b188f912e230044b44b918a5a14e45c8488d911a14b4297895ea3cf07d446a401b80362bc28f2c2c1066647663618586a3470b0419986c508f9377622c894a829b468c6e5814d1bb9471677e868d1df5470635091b6a377468c6e851a79dc21a2c77251a1a55e27aa8cdcb8913ee0bf459f4be98d1a4422533cbe90a7a299a8c8c53914e5128e25684ab21c1127e25184a5093e43a28c7c6790cea161a8c4c6c1230b3f6c293517f899247da8bac5d70b0d45ae0128144a2bb152c19986af0cf90c8619080a31869453e19081e4a29b1b74371854a9e3b0d244ed4e3f9e3a054471f514981b245ca267c06d099d42e6722907307de41e25a6ca47067a2d32571d0b915c6434c34790ca95c71a3434990cc93572b8c17e89aaa26f1a3485b5135854a30541f88d66a26744d48998e60a26b44cc1f090bca2670f7c1fb8e58a2571cbc87791299efe1a7a888cf0923fa3bda886c1291e3542e683f907d0d1641e2494c929067e24f2809c0bd161d0ede346858b076d3f1e20084cb080d2446467830112213f1647b892d1af625ba7bdc3310d86297276fc92305fa24e204cc099018d335e1c4838b21712c9666b8b248a333a6c76c8edf179e14627b0c59b08dd2bae5758ef0990b321483a4f1d9bde053472e4b1182a205245884e3f82923d620a5ce45029641e26dec22507b61abc17788770b0d36c616182dc9b4b08941ed81e51c3e1c2a52ec5f3044629726d0c68d20a1365622b89349b2307540e681b09aef1c0437b869e971b2e346bb8a3e971b0d141a18a5694d32e341a2834314d12e365c683491485362615a802e9b0f25241a289328c6b3dfc31a4d838dbe1c4a6bccfc708823f126bbc34916f931262c68c489a8f016c2d5937695d71a3477949a795d6269c1818af698d300e403e8c690e8d350e2da823a800f16342208007073934fe9b886a30b2e3dfa694ceb50d1a3ada693c10f005d344607c80f703c912ee41488251026206425d84bd0de206fc28b4d0583aa076c08e45dd8d821772555c90111fa0bfc486490595562412661ccc305bd334e70784d6996f3f6c2924caf803e121264cc0a9005d2cd622f8b34988f1b042904c0780761d7c3ab8c469687044c0a24217a60a085a503cb43180e281a59bcb8305fa2cda59ac45716692aae6a1845b15551c1e38385269667164c5994c958bae35a2614c03d1851323605d802e8bbb1774213451f8a3e1e4263cd34f12651d6e3ad846126791d6e4a4845b1745102e3608526824f04140c0803b08161d6c0934c739fb610840544c619d523ef40c08f1498bf14f42978a5098bb05b4615c169005d133e2679272984f3c6c07d46b38bee1aca60dd37f1249305e0788e62910b0abc1a5888498270fec4414c059cfe2f1e6be8288978309e42f0406b80d6019c0f244878072121a5d2c58b22552e6e67484809533164490149a5934a2a647bd84a71ec12a6624784911ed126964d28f8294eb1aec1a786ea945b17fc89d84511b191bb635683410dd9219e33784fd0d49000e00188668cb7000c32d4a0380064432436c00310d927d60018d0490ef000c688451d8006147210cc003043121d60018d28907b000c53a409f8006027a411c00319292016001940c8efb000c4fa476180064f0a3aec00324f11d2600193c48e27000c8d0470b80064442382c00327991bf600192388d5f000c92a46a180064ad234bc00310ed16d600185b48c6b000c71f454f800645d22a6c003226d152e001871283cb000c0f2437983da0ce41bc91e68a1b3dfc35043ad88a218d20e8c00310ce0f3a0bbc003041e1b6436f85e70b6a161a09ac58b1079048e01a80f11e3903be0808177024d03462f092168197158420940ad8aca104a030c3030a19017e63c83ac8007017c030800301de092460d406187aa1abc1ea805f0dfa153438581d11855017e030805f104501860018061015a032c9c38249086a35e2065c70b0dfa201402fc05f023e04d202fc05f00c202b40688435019503462a683d50a024e1a065c0030492) (ReplayFast.packedGroup 6 0xd0c57153d98d5e1b1a12ac25505114b5e96b899a8a3f147c0f24c8d81823232865cd6123ed413e8c782f89e133c248658265209d230e67483cb118616cc17c538f8b1a4e3a632d15918ca1e4a9c7c0d31099438e305938e9d1f438c74783e91cd1438e1fb83eb21c54e3e0738288a63333a40ed91830cf20be24eec047021604a405e802e8c0b116c4ee425384a61812946c54b0cb619f28e1c01327b12e6e8c782f485e300e40218dec85072e6c66d410ba24a2fcc086810b1a224a3204fc38106fe0c8c98c91c30506152c178809ea6a73aa41328f8ea34f044c161482ba61e45da329c3a50182014a326c49d271d1576329855d0c990e6e1cd87eb00164d4a379d1a71dcd14460fa87210a7a21ec1a48d5d232620ac34686f30a2129fe2d58a7ea49309f492453e9885222e20c5c0af0315036e06d8d8ca7bb1cc412353d384021cc41c253d188521132537c8f908ca29ba615c32d065e09446154b87970e29b629d853914d9126e24d849e9f8b15f47e253cd8d0e2dca9e2c52d0a722eda9e1c181180d4efe19f919299bf39fc14446059afa1812474ccdf08ca23a2092c125126d4eee3668117822e116423289549403136c2788a00967704c459d46b58cde036439586b50a9518a67f086291f553f467e88fd89deb122c77a4fd19fa6122c7e850af8942122c85751818f2206b254fca6915922a7c1a38a1497bb46045ee53b98dbe1b6491b53b58c3217ac97453b38776106c2c353ad8bca1b1c50148d591aa116c4e74199834606640f253ab88ae2aea8f2cfdb0a512a3646c8465151905a60b491e4933f29a44cf8a9ea2f306840cb81e4969b2c6c281411792de116c5e941138226045a463c8c7169a45e29d4c645216d4e864b486b6a73b33248e7c5fd0b71437e38686ff0d4926968e789a50956437a9c9c59710ee1b642f85337846e13a228fc51f266d4e36395869ea30f461c38951bf94ca1194478519f88f2318a4f6d19f237e115c4f6538788524f9a46cc8e108b223629a7d34f120d4b0e1b6867110ed484690892c2a7031cac8944aaf955e2a6a9bdc72b0dd548de1b6923699333f2464c53779e0e05fc7be536b81b221d29b0d1b7096911162568444a6bb19c45d0535b8a7614e452b534f88ca2b129a4c7090e0618f4214534388ca23f2996c48f220102fe39580bea403103c23291638d0e24da8a4c1cf03593f162b785f0925b23dc7e283411259297e52f845b11ed43fe2148452a1b71c0438185b89ec7463c7b54dc5a19a3d6425590c89a0749a4665c0d922992ae66658ad6890f241c22d8ab8800f0f7c003438987d6121a0bbc5ef02ed023e1c4808e90c31c5c43044df83e6137a252c3e51a05128e25284a29b4b0a6c8a440ef807603ba69ec4a921b5171606b85c48d0319ec3404d018d7e4d0a43ec1ef10f929d63968a7492f31c844bc4cc98be643fa194c639065116d611285b4871b081c1c64b6180722d82032c38b00c9218618088608d2b138469e44df89be1a5242dc365199113ae0f7885a80c313ac0304ba1a2c62e822eec42f0bba3712662ce750b712a9e56d8aa695434cb4550449b8936369224fcf63093e33121cdc0431a020e6a7b1d0e121ca12ac7b14da589423692276c4ed03c5387e17b91631c3d46ee8dd820f05e5437e249920121bd3dae8b18f6aa68b2ef44f4830316f9045e08b81e4a6870adc196533d8be63c6a99dc631065d47f63a48c46a3c7383c269425f8146097a5a2c02b1689473e8e791fd23c6269299bc6a1043147b68f6854a931f263c4c84d7b868235ea05fcf7f0a1a1b642a540b9817202fc0175279a4f226423c8c1670f21412e1578db495b728741a38ada90af0ce442b499f83f61ca412786870fba20b4825498f933e0cec4c7532d942e0d1c567532b825204ac017532987be39ea93cc99f068e25ca3c8c1d70f22059493c532383fa030c07d4aaf956e0d1c5084999955e138c27c8998a09714ac19a92cb209645b48ea8d3b143d397672e83f721952abe4c984e7155d4c7657a82f8a62f3eec8528ee100bf00f402f512f9f9244ba7cacf950cda26ea2fdc5fb0bfa43bc57845b587b616d25a5c58b1a8d290e5a5833d14854c3e1df83c123113e667ed85228e0f075c3834eb39d6609947cc4ecd84ce098476641278926049a986d0791f76099c7704327864e491a6e0c1d30152387a51dc03f1476370283acfc9107940b624084b486530ca408b82c2a04341d47228fb3243a41f27cbced71f66098c8104ecba05e3bbc1318fca9b171b146c54eb1a05a3e5c76582611d613e5e13282671f2d4c1683c8ee104ca409a6bccd7908cd4c0e2cb92e88f5303543d45255975a14f452751938e36464a829c0c3244249527f6cfed04c6414a97fc54d0259480e26c84052405496692c835e95eb2bd49b252f58f861e74976c01d07a54ba63898662a5bb3f1c28152d5877e140a961c761278e161a8adc3e722b54b0633b85b8a577161c4b4c67712d14ade826936b1e0d05b60548fc902da0d7a950d0231db2098c7da4471910211c281bc263206d415e2a489a298bf317c9508a569e6b3cd482b84ab20a529b62968a6ca56b4ad41fb83eb21154ad672383e91ca54a9e1af82af0665340e2c78d02a5472e340b28b2ca53b065c18e835e9a0700dc681512f98ba0d7a213c56b0aee198a052c0a51fb6)) (q (ReplayFast.packedGroup 6 0x21b428085d3225613a41e28905051e1da411f404980ea197c14c85f30bf636ec203840110da0eac35485d322560eec5988049051e183c95a8333016e2a4403a863f053617cc7ca81df047e2c5c12e893d12ca257c12786870d2a1f6212ec60f152207d4279852b133e178421e404980ea101c34c829b0be6197c2fd886d0ba644ac7ca82990cae36ec598860f152210041dd83c307564ad40ef843313ba10ec16c881700920a3c95c899f028a4eb47ed85550a4611a42a98b2515260df43ec881304ba2a1c25e8ace84bb0cdca0a845b16bd051612e8144952727c422d88e4933f0a6c29c8125133e0d1419d825d1525235646a834521ad2cc6166823e964b24f422d8b8489e71c6c27988c0962f2354343852b21ae06144578989868a2622480d36712012a862f9914f06560f249394a91a0fa41cc72283f1281d2976473845b142528a65088341152124ee0a0893a93bf07e446049d9a50e2e6249dc0e5267d22b64a3830311ad01d611f8075115a0a642cd81df0be617944ec8ce9231e141417a8e8f059a24ea4ecc9b30a0e3a3a4dcc0af131f2764514897b0602292249dc2cb205a24a65d589df06062dca456c07503be183c28386048ed317b495c80490b3617cc307940f165a2e34951920b23f250443b480bd07923622302d2b51c9e4004843940d21490cce93d8ee485e30c0c30288d6816f4ad417840758bda08fc03a859b06660b1405b829904420a3c16882d3066a100420386190c2e077c2f9892906a2491c45688e385ea0bcc8c781db0baa3702456c29b11a217940fc88ad03ae073c0d7852b0a86238a456c29b080e140c46881f90802101c2f983b9098647b435488ad0a56504a494c59b06be0dac30c86170be6179452e48e396ca22b459286ab137122b65b2919316490cce2f683328a33076c6e04333866608fc1108299051e166c05b80750802101c30c8617053617cc28c850319d20f041dc83bf09863f2447188ad05ae452497448ad91a2086c5ea88ad182e03c45988e57092a396a456cebd1dd63ba2210c3bd084a2c3a199c23f04420a64147859b016e01d420084070c32185c2f985e50a320ccc10d836d1016463c17c92371ec60bd40ed8dc108424f62199c29b06660db41b588d11466313c0788c148667166c20383330a0518e61a4834316490cce20083bf12760ccc66445198b364c2455040b7880e140c14d80b70bda100420386190c2e17cc7e383c1077e130c264823f0b36012416282d1229e0a64651811d20260d7a05bc075080e186430b823f053202dc281417da71e305205bc29b0b36100420383d50be6183c6748fc7077e132410d914f0bda22b4a038a3307b60a946b3940d182901d60be823f00ea0b4416982c50442166c14c84070c32185c05b850285e3415c178927a816f17942f6860f07aa5064200840703be0a6c2f98fc707820ee41df84c323da27d48978bcf0d820d7c08e812502ea00bc28c80850d0e02dc44682f181e2391c58b8e16816f422c82b8a3a80eb101c2818407080205f41478299047e166c30783d528322a842f285ed281e088430c8617053617cc67483c1077e47b44fa93b5199218e416e893b02ea04a401780851252263c96580b700ea391c01f8dd0816f45ac17880b701e21d6472387eb17260e72965d417120d45ae729908b1dca2e4c1c449298536183c494905722d649ee6e88ed900720bc28b5c0f104ca389a178c2f11d75415e72980f11dc924ee2f68bf312752a862f286190c2e17cc12c8a5d8a0627d61df91f923d90bc62d582f09277179420085f307720efc8f690570d7a3322199c6af0e260b72178cee518923b620bec29b053205f449d86190c2e0f54307828f047e4ae416885ed06660d7c17889f5047d0bc61ed82a505e235424fac0bd0536012465182d1058a100400192dd161e27d408e83bb0e923322199c04919460b141b583510666501c9f187011f8e0bd48b5417d8532186430b817d0bda22b611f8401080e02f421d88ad0252140c1e08b0e915b22b40eb81cf036122b62cd8401080e22b497482dc915b1abc96a8cc882fb10041ea829b0be6183c21d85ed0bca17ac219823f281e205c02481451466472c0be88ac902f42248548e51281a400a0bec401075605f4550930f259505f693d84c10306205c0be8a0e828b088404c93e3004a237c1b58a5d1016501c1df8144a8330f6c1528d51162e312a93bd27706bd24a6494834528292f5622d8bd4a82f23f448688b3121d4b7696e8406a82b24f419b893097ab50545928b3905fe2f52a0ac33f068a2d22a09c9a51663049422d8bcd05fe2cc2a08d20b1ef61c042dc42f185e22c52a07d07d1c8a41cc7fc940d80722c52a03c2032819238e2f9914f0e02482a465c1f903de232a40ec81d11c529865ea845b12e123e647c845b14c14ace01c80451c05274e84482491f7926667d9824920e5207622d89ee83bf136414c823f280e2ec435193710cde26640ef82d30cba076495983451039077e0ef84f909c6274a75ecee91de23af45028dd2a81b1d749f1540789b2101aa02d08b07f2391a9a3ce551bda126472652898e9211f2858d0cd216212548614b9985b64d1c17141e39282116c5cc41d983c607624edd07301263eca4e5c0e90a9922b6456928913b60ce44e5499588ba2652461d3c911854fd66589072a7db) (q (ReplayFast.packedGroup 6 0xeec2005263962e140a651cca315b10ec68d580a70bc24b7c1d8802f077a4aba64cc279045a32620d8c1b5018a06c47e4925f87821002747c3690bce30e43968e8ea42b48541dc81cd089a1bec1c251fd8b3608f47b091730511477e7a0907b03023b5a8e8d119211946b68af8502a3233b34694518188a20a7a28cc51905ed44de50d910388ca239a3c6cd290f1a341c7ced137216934a66948f9d04ca440c7e74f9d9f3a3e6a66cc4a119b145ae2eb8db5248d21d637086db07de21d25e2cbe512ba11745e2514986de0a7a465c1f511954516115829e9b1b3b643c68ea8850f0a1c6c64ecd9d9a3b2a89cc22b19d144d63468ba4a25f146444a51119f82024c8464a4d8df22932679c231027e33ca883d18f0b0e10a411983bb0b7144169fa8fb2a2071a347e650f98b32101a735d1f9066127764ee8e6aa1d7463c44a50e7a156428c34590a89a87350c11f50e584660be286ec233047d3c06200931f047d3a867508f0b09323c02084d051220243e4084906ca187124424e90c2a1b3460c8fb8288a15f478c97084d29b8b37148644cf1822e42bc6e288e926fe33c44464dc59eb237147768181237d435e85d90bf205e28f480550b38776181c22650af96924802850c5770e0e47f283ad13b089e181c1e850578c76046c80bcc811faf10a489d4b499efa442c24c90fc896314e42584881969222047ec858b1fad147e26384c50a3d3f2e85993151f95404e64084529fc33f6c4804fd5805e320492f4fc78b66498a7bcc935127136166c283e907d63a527b1d3ef083245da78ec4470c193bae0958e0f18093ba66a481ac94cf299c75ec53b23213ade09590749d1f2c5c8f6489ba15e226a48fc91f11ad097e0d991ad04bd2dce5b98b7c9ccf4dac3708a4c9b8318dc5d64b2f8bae08442db931f23f248da170c481165e0b826c4d22322a64c7a5b9cb73147d361e2618480835b07540e681ac87cf0f9c7474cb19f9a32c485a4d859cde0fdc875493588b2119449a4d5f977611645d14cf188ca0012651c46511d52e365c6854a9903038480b406780ce114a61cc6fb1871313e37d85b8916f1be445b48ef88b223ba60dc3c52581305e7f084951fd50f9e1fa83e707e639b2602c19f032a07925eac6db10ea196c3064b8d8b6a18325c5c19502562d7c0f24b739af62d1a5afc0a91c1d2d6e35b86ea969322042c9858f21d52d066c2852296633f3c04990b6962f1c0c9d04a7f962e29fc5984b2f8e9246f21ebd107165d0e4e1c983d696634f047ec4b2fa1ba12448754b179fde47447ea4acfa21e439c24a9102917722ec8684aaf9f96024c85949dda142399c2488e6e87270e4c55784a713b92abe1c9932d21c918de2978ba689134dfc492863687af357c1eb90e90912441231bc32d065618dc6784aa182ce148a549c2b518092a46900840f08ca2232543c7010e1247b2542c95d08ca2f9253fc4a7091e3f92534d1390b59293638087090e1a47b24eec49121b1267e60d8cda93132d348af497b867a0d245ad489d913a477c7bc84951ecd2406360852891ab4e24000488f88b62932438c68f102f1a4c78847ad883e223c2c3479199b61b144924769808600e46f7469586be0b1c656466b8a761a1a302c017190117ee2f092308aab166c11f45538aa626244bd455386863c72274c30116190c7618e82f287df132494643eda2220fbc6f083ed1ba90fbe1f783f91df50f0e21292ec839f2e34557417d9d6e024c77e40b796820bf45c54075898a1472024c0750e5e012411c867116621a7a024c0750cfe0124152855325ee195c38689bb21be0dac0e781d706d217cc2fd823f05a60b5c0be872f0536332427481df0aaa28cc05b8a5d08b60f0c1a08347169115560d8843b230105f615283db1ace44d40be455387b6304453f8d5083bf0eec1e285008093012403a872f028a0b4c11f404980ea1cbc02481458d3e19ac3368cc8822b0d1458540b792022332024c11503be01d4397829b0be617ec7ca82990cae012432f85e5199234fc7bf84e90cb61aa40a28501078a02dc1e144bd96fa27a417e8b2e828b01d414d85f30bf613a47ca83bb028a0f0e5498b2505fa2ce422d8926828b01d432b829b0be63e542fd872f03be02de0a2823f05ae18fc05b84f30a5614e429e88af14d228520a2c63f047e0b5c0a243338e3a4ffa0a2c0b704b9045603a872f0be617ec7ca82990cae197c2f28cc91a7e3dfc27481150a02132c261843b08660a6c147823f25720b34a038aa10f22148c9d6411580ea0a6c2f985fb0cae332427485e500920a647ca83bb06660454147823f25720b340a28b2515260bf43d64115866601d46dd85f30bf6195c66484e90e5e196c354865f0bca3dfc0ef8f950532012466483c3077610ec2f284330c7e0a6c2f9828f047e088495c82cd028a4eb47ed852326d2009408a80e903ca079c279853911aa049417e834515090cce14d85f300ea17ec32b8cc909d20f0c1dd8dbb0e5e196c354865f0bca3dfc21d8f95086602ac0ef8299009218fc147823f04424ae410a82cd028a4eb47ed852326d2009408a80e903ca079c12e8b250e522a4c136914484bb1c6c27986d10a7221c409287df255502de0f3918125b5012695a829900ea0a6c2f98f950c1e012412e8a91016e361c481425da56a01d432f829b0be617ec0ef860f0c0a) (ReplayFast.packedGroup 6 0x60c1a481168bbb177418083b091d329bc1a48bf108ca25c246cc075086a101a411d1f924151fce10d86398c72263a321d39f1eca214c05e927a877b0c0c522419f93562bba050c3bd202501d60cf859b014201d43f9864311b2166c7b093551f8a045c2f885d5113e060c1a483d5047a208c1fd853d21ad23662f9872d0dd608f49314823847a0884200843d11be181404c83d31ef633a48928db08c871fcc0cf859b01420da42f9843510461fcc0cf889f12a601d40c1843b086a13641ea8f61022e0d2411e864315d602bc46c81e9069214ac40d85110c8a103a44fcd5718f5208e2f3872d0a062a1c396836905162f5420047f380ea067c44f88228f5b2da43f987ad08ca48241a48bf0913f166c21d843327c61a5c5fb4823833e166c05085f310461a5c44a842b0baa17c439686eb24e61ada44ac43d07f61132411c0a1085e485428147f3815e1eb64978d7b12e1190e1a487e11c8a3fe48398ed70c86191402d80af26b10ec658984651235067e03a819f074a32420cfc07501420b8c1b4810b033d085e89b92c91945067e03a80a105161eb41ea819f0fe610f42f086cf14ce085c12483b125411fce17180a100ea0f54217850317e648543ce81170306254c1a48217133209247ce47ad85c60b6c08783690bce17bc39685150db6140c8e186811a8514568dc81cb0e5a0da453a8c39116e1eb20cfc0a105c60b6c150828b00ea4d547e291370a2a10f42ea823f25020f54780840105de361c78e8f6318f6045c0cf853f0c8a29fc04990e88a2b44dc08f842f0a0615245f992150f3a31ec28a811726fe067c0f4916108ca23fa3d6c89510451b3e7668eb31d95177646c8465138d132e0e981db16bd03268c78518814301d410180a1019217749f18503099645243ae45dd814201d4302912505c505f619b8a368193028421c8400814301d426c83d50be6140c0be859b0442028421a83fb0856032464985dc8d2f30e48b945dd8a060b74492921719b61b3c67440c9a7e2334425982210be608f414f826f0bba0b2c0968697021a148c4ca80c915221bfe0c1853f022d17764ca80c9014a060e52f84650f5902968ef818503063a6a050c50326361fcc0be859b087a17542f888b7187208842818075040617cc9f7840107820efc26580a50d6e177437580a10dfe07923f9c07502fa10bc29582210b36140c26c85f3047a0a7c2008ce9274a0f041df84c3099226547f085490fe60b2c5e792008f5b23bc52f44999d463c3c24c8f0283630adc549417d80ea32441d282e317e6047c281829f22724e943d683d5047e4b1413f817d132a06c44cc486f933e175c6dc47f38bce17bc36d91268f5b140c14f93a5086a14ac26c83d505c644e408f8995133248040d8c29f2272136411f8401044a09e42618eaf03611b3e33d898910a61b3a3c6cfd507a505f63c689951332274c6c68185226e05f4537478d85b608ac1578abd21c630e44a9811711d226643c6910519621a3459846cf8466462234bc5e70bde30e445b85b90d6e449a0bec267042d01d6281807503fe05f434b843b087202f40b0925f161d1a5e0be859b00ea07fc2f992b1044217c411e85d50d2e446c88e843d24f60fec038469782fa166c03a92b10be2175428185f3047a485467493af0e2a06f47b093a326aa1eb414584d90a561a5c4a981170d9e1f84322840f08ca245449581c58bee07123f0cee720fe099481546cf8ece19143f086cf0bee071423288d90602246a367cb670d9e21bc41689df12460c0446c47e18fc2119448847e1922e116c57d4767983e0c0459f846512411a5e940811718f64d0c0cf88b30a2b31ec23288cc88e337fc702417d80ea140c2f992b11f8a0b8c145812b02fa02f495c889f23e62e620bec07525623f149aa85030be605f42cc843507f61eb4928898917310ec67ce8267238905f6281807505c604ac14592b102ea0f542f98f01080222148f983b9248e02140be8953022e085c12492a11a0e4ea43c642179a524d4c4cc417d91024a0408b8c7b033e19140be81e71c2a0e247ec41b198f606c40fd893483cf00f410b41b198f611940f3419f88ca241a03ac19f0a0601d42f9939f017a383c21c829f07620b8c16e859b080206c41e083bf039a00bc8fe82b90bce161a1d8c36f0be6352434b41e7919a23f43b3890c80eb140c0cf81b500ea0b2c8af859b0252446c9cf84b307aa17cc14f823d04a209bc9d28b170d92179c61c88b724fe25a45e385870f5a46ac30d863d0986265406481e707623aec8028ffd1c2e3ffc02e84410fe603c428a43b1993e424c76d8e4922b2016c07887e083cf425464f90068193424464f900280eb0b6c0cf81b50252446c9cf85030be60a7c89c93a5076210ac03a829f227247d436481b5023e13641ea85f3080208fc1e084c3044a09e493d887903ce186c0648995133220449508eaf08e126564688465140d032610d80c918f64d0c3b3899511990ec664c823e80eb1ccc281829f274a0dbc0cf81b502524e7c1ea85f308562e2c77583b104fa01d2775c953022e3bac8c889990d9a20428c8c5390f193bae8c889d29717086c4cc89d3277644420cfc5471f8a10ec2178503033e2e2c2f9829f1a9209425c5c1ad04a347f414f419f8be60b8c16d934d053e067c09491391a920b0c5c582511dd549ee7e481b2a4e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c7c033823a92e32acc2328902823b075408e48a9924e24f44b88b9f11c921fe43f8c691df916ee2dd91ca88e335c4238826711512a7654e8459154933fe37c8cfe9a0f1c846834c058186042a12bcbf304ad06ce0fe81b3025204ac60245bb8b76231a693cd27259a4dda693cf591dda06048644d078e4a2b5a14ac5f321e20a52682ca1108be286a539c88114e634141248f8b00b63812682cb3d14e631dc1248e0494e729cc7e14ca981860e425cbd35508de2cda593c3c1195129ce8048b271cad0e460fe8390949329cc5cb8349149133ee37186dd0bce47b2678c35f19b34d542cc857308de4a0a2ecc5af0bb1334666883f72651334687a83e11d2932f652a8b7b176a13745de4a8187ee2c9a068c0d11959264e55a8a8115362e7c4c94cb18cde0a52657d1471549102e6c79355081532a670793069947140c98d8506993f0a6c96b4aa9898e47023dec7bd1551326665783d2990f13342d986330cf9313e64385c0980b4cf46024c17989e305c7e84c7ba05a0b7a634ccbd1de9313e66c8fd09857196c1e84c1b80b6391258dcb1b22bd2fde29d8539143d2fc6037823e97d31e0c5af82da97ab41ec82e900b21a20edc8674bc986864b425c5c433236a44ea5bfd07720fe12548394b69841e01bc0174b679cca323c2144b5f8b3a4f9259bc5f31cd52cc65bf845917112c5e70c8e631c8a0edc71a4b139d7e0edc7694afb85924a0a51aca4d09ad28a68b5846e92f728a44bd8a57067e28d2514ca29156d2bbe911828921c64a6a39fc5910e7d2bae14685e095c71c0437b939295b71a4c8e64acfa44608fa539cadb068a0d0c5394a8783f62a1a08ec1db023a3202551caa31552487c50745fd8bfa25a2566c645157f2afc48743998b1a0e62549c3b927a12a467bc8465195125ae297896a92cb259422d8bc8950f07e48f34a6f8c0a4492536c6ad277d297e1a4919287df174c1f78876936b26d44e74a4b822e19142074a4590ee2e32040c4cb0101272e2da823a8a3319c428c49ab8df2313a213c42719c624024ccccdb046636e248dc54b0b721b0248bcfe10a910f5e1eb8ace921b0a246828bc68dff1bfc20748f59eba3c5c7988def1d3a163c5c048ef97e6272c09648e9809e324246cc0890116410a452cedf11c11936458864c877b0ef459b449b89b2126a411c5f31dd11826304933682d300ac0b441198902046226fc30309bd2076072927082c702f40b145db8c0e306a12ac71d1a95037e06f8254827b04f48cf42878bb60a1a3f0c2131a4d1eb6108917482db00740b6478f86d645723b3c56f15991c561f58c688c9b19c49164643842636f22eec5971fc514561a9904a86df1c34525425182e2362a08cc1192345085e5369382829b0adc6154109921a3bca03ac91b114a10ac1d284390bba166c46c85f3047a0944145892f029a04b4649810d0a4601d430e8cfb1d1e48541b7407591b2177448d842b04a222942cd828b125e01d434b8439021246e40e6913b113e060c4a9840f1e1214ec8eb410991b205342ee891b074a04b4086842b1926148c12888a50b360a2c49782cb0ae208f494f807506d2101434b84391f8a06f4084840f0a2a485438a928c8213266408490a3103a429a084c1091e1223a4346878f1e1504269408109042e2fa228ad1bf269e145457187670de60614873451594ce1eb20a6c8d904a222942cd828b125e01d448d8405047a10ac1d284390bba17cc16e814d0c3a33ec747930f242a24941b7c6430fc21934207414d914a246c16e88d904a2166c14580750d2e10ac1d284390bba05348dc8515039a046c89d8183081e14ec5a4414d925e1a5c0de814d1b8a23bc44f414d85ba17cc94890571b8a05345a48ea114ce223410b878f01e24d1a0a6cc1f237e05340bf81851ef9094648d842b053e11441b788a5047a0e9421c85dd11b201d41018251059604b4649929f0a9a09ec4d5889f132a103c3f090a3103b124484e4251923610ac14f84511356229448d82dd0bba10ac14f8451047a166c46c8697074a10e403a82510bce207448889251b8a060c20789171691207616e85f3178e23f408d8995213a428c84b8ee1024e3d2a128c8a512360b742ee842b053e114403a8405047a166c46c8697074a10e47b08251178e4c6408d899519e1190e67d864314ce20740a88ddf1cbe0994718478f9e1209946d046438d261a3c88788f51d291776452859b11b201d42f982210f1e4ebc0ff92b10df205849aa8fc51ec217c432188230baa107c241891b0872405c88e84d30c3a227c2078953022e2664322833f0bba429a3c7c0750f1e28de21c84068f1f229414f826f047a166c46c869700ea05d488d911d036a094414482cb0bce49fc8d58c352376021489d89ab132a3b848528e4f0f1e4002452c91b074a22946484917830a3a82452c91b11b210e42f98917114926ae4a984ef081d1e3e078803322b21e3c059440f881e11946ee4999a192430c8664917a5623f1448b48a59236166446c80750d2e10ac21c911b227606d4094911d074a17cc14f8c99178e175c23790eb116e35ac45284d30c3a262644f8995261924d698f8404925f491c53a846e924702847ea491b80ea101a2aec8470ab9245e9d781ff24a21be43218b988a2b179c2f785149223485c35c92951869243681982631f9d23f68c7912e91df) (ReplayFast.packedGroup 6 0x15e8b38000801b4c9c3bf87370f0e1d3c2c780370f021cec99787850f8a1eac1fb809f18ae00342d185630b4a169c02b807d00fe03ac07880f501da0a7c11f8c6f1dfe0dc4773931f028e0b9418282a905561a441858107248e45041888ed080af002c02a82ab055a0b94185823b248e3fd41318ec0801b0fdc0a28c57264e1dfc39b87870e9e163c01b87810e764cbc3f487ab013e07ac2df80ff0c26184412685f316460004006800b00ae016413b83630616491c15182ab0c36188c31388370dea204c3e884c1029e098c64b903f1fea48ac18c903b0b6e21645848159086a16647ef91f6829f1e7c1b1826b061e20440a7877685470d8c10582a324ea199c41987bf0d621bd213bc2a7055a0d9493a86670c4e4a5a0a2c33504ce098476892470f3a45ac0518cd90492297207fcc5701fe0fdc2c78037013e4c9c0f5877f0f0e1e0439b874f0fd21cec99785bf0c220934000814504863b4481f8ff5192e216481d902b244605441fd9050849b4c9c3bf87370f0e1d3c2c780370f021cec99783f701e208fc40b8eff0492216477e83fb2445051699387870e9e1dfc3d5858f164600040058057054e09dc3dd927481ff0fdc62b858f013e0904923830b264e07ac3bf87870f021eac3a7873b0b7e184413987a50f461ee43cd826b01e245a4000800b24ea0a9a053c92f053d027e053823f20e2027c13c901f04de029c7d8858f1c86416c145828d045603fc76a814504c6071c3bf87810f2a1cec126856107ee170433f838c81ff390c07f8f3f014e0e6c16d40ff814e3ec46cb87870fd212dc07f409f9c8611d476a9071014e3ec499387870e9e1fa482d82db110e027c075921d20ce216491188e307aa41b40a88000813f027c14f48e3814e3ec4838858f10b2488c1ea83fb1551221e83880a71f624c9c3c0873b0f0e1fa423a8ed50b1e183c9e7906d01e2487483383f7192e216491183fb20c9027e83880a71f624c9c3c3875708ea3b5469a834b110e027c80f80a71f6200f49b74887814e3ec41319247203d11d6053847505b515c6338938c88eb029c16f839b834a34d40854145811602248348bc1203d029e11e80a71daa416c7fb8e4320e2366c07fc43920c902c62548035073634f2053d05b014e407c058826520c2207c721814901e241c41fb80010e961d443aa87eb024641bc21a84b720c902c682d8475016208f472190711fee366c83280ff103e051414f826f22b21e4c3a780f100f105161ab83bb086a051207fd05b0b3611d47219071047a3fdc6cd906501620884053906105ba10d48378697030a0eec0948bc7053e4ac4053857105ba41848388e430162088423a859b041a17c48b985d501e20fdc44f8c3d120620740948fd48163088423a80a7203e02ac82d820d1a6608f414b828d1c8641c47fb80b105ba03fc1dd81fd0252309a07fd061030a41bc21a8d9b20c902c602d803301d602241048335103e052403c8887133626444c587470e9609c439a875501fe040405881ed1982483a23ac475014e02ac2cd820d044208f44714475853221fc14d905b155603c4721438d81e22aaa0a2c18120dd029e2eb814520c22fd42cd80a70f3a30d414792d308dd029e721823d1fee016c83885ab028a418440f85d717ea00cc2cd820d1a6a021401280a720d20e2c590826f051e09f4632838d08de419408284350dc61b748e984749643029c8348025047a0514830881f0bae2fd42cd820d1a6a491c19192d30be2012430c8617086a41bc293812708eb11d483541459c86175c2cd905b041a0cd411e907117362c840428cd314520a6c14c8619028a03c44684cd3847a3fdc721803304de4564632879320ca10d43ab906f030a167a590c23d1fee41c472185d723e2166c3ce8c35249209bc146828f18ca11bc8328435085649fc837913b030a060a554cc9720c91fde98987f694bb0984133903b25723bf250fc4d916421872116c22d053d287614f8a1b84fe08fa50cc20d053e08f466f4a179552079250ac03d2616071a509c59319de45ba43fc72f02891cf643f873c941f4c548704a0ba36e0e4a4b9cc5f13a5205e37988171e15239e0da8d270775224e0ae91dc89b72c6425dd1af039d0eee1dd8a1b12e6440a1ddc29b11ce224c26d83bb14ba0e9425d926f1faa18146a5497389b6285414d8a1b11ce116450984bb01ba14b48918a1891cf25cc50588e71435282e14d85ff14b9239e23288e70536286c68284591426037414b8a0f1416287427d830300c21a1c50b83b9130634a2505c29b1436116450986030c0e1bec38488932459136e5088d0508c2334a25dc4db0832286421583bb14361c9423288e727ce289c4b983ab142e07d42738557097611ac50a44db9172113447383ab03f211842328a1114360ee41dd8a1707f628542f684db143e23044148813245e282c4b984c11b5228721ddc29b11ce11844b98a110536297420083b9142e0a6c52e8299141e239c1dd8d57143a35ae0ab80829aaf224c664857d0ade44aa6a5c52b0bfe224c6948d43883210f494890b307461b02694ca190a5a2852669c29b11cd31a63438b78973f199c3d447978f2e2f5a59ac5930b2a4232353c6a715111e6614d89ed02aa0bf459a8798900f19bc6694513847a0122242c947015e295223ac74923da121220bc5cd0a2611d4403841680cf)) (q (ReplayFast.packedGroup 6 0x360c318827d22d51b46368859708de4c246c18177053a0a3411f82cd14511b462cb8da48d63166421593e8838b1c640e246919d6a3e6c1328f908d0b17bc35b91ec8ba31744306466788be4eaa31ecd5f08ae117c5e9462787762fdc29e8ac88c470cd40da8a9e8c23235c23289e48c0f181c22685b7047d169e6c8843b035916962cb85f087cb103c29c8116875f12345a4430987e216342d2400d801a3da41848dfd047a3e147968d9b1ea10cfe13c8c948047008c9e443099e3e00347b4863d049100366fe800d08563dca006cf8506123c7c0068bfd0f0e1d5c21c86231d4900367c283091e3e184421c8ea5067e098c1338f371ebe175c13c8d6900190c267c284391d4a3d44019833f085608f47b98f2d0116016c1d783e51f020fe4349815112ee1d1c3a6874b0f5e1f143aa8dab22b20c24173826f06e2207c14f8f5f01d60d0c05943e58c923dbc1f280cb811600cc07880cb19490ebe21c8ea5047a3cb47c28f51075e3dbc313843507f60fdc7c18ea50066169c40f8f5f036a061450846279f0a3e04351869302a226722d3c2e71b561e4c3a7864912ee3e021d7c23d1e5a10ac7b983e5075e3d7c40f82e71b561e4c3fa877a875f0f942158f73047a3cb463e80330ea60ebc21a8f828b4b31dc0048b60867f169c752833f051e3e146fe83f70c32185c11e8f1f0b1e16947b785b7263e4c9c3c387e91bfa0b7c3218599109a3da22d2cf851bfa0fdc2d38ea50c1e4de441d87371b5e11042d245a79f0a37f4019829b0c1e0fdc07885a71e5a016c2d5807d0e8e1d443d788450452170c14c82e50cfe23447a845a78b4e3e146fe860f0c2203c42528f6f0b6e189a31ec3e91f09189e7c2862707ee37f2313c6270156085413182671e6e3d7c13c8f85192a37f442c92f50019189e2c781c70f0e1d5c3f48c971ed210ac7b98623985203c46fe46158b1e1fdc3bd461385ce027a308cf2d042a315a300c3f70491169e11e8f1e8b4b10cc7b9455d87ce21d434e454d81e232aa263c0f116951216355852f232511d60ea81cd035d100e975901a876b121465e438da2be190c674432f8b2e01bc2db83d109920f3c990820f0d3621dc2c3862d0c62326c305885881971fb439b805d0882032c1da430fa446438c9c58aee8513383c51a41a78bd63314664419b9ac2488c17a4191a3ee0bd2001c00314dd026e20188f2800706440d382cb05a20b5c2f9859b00063524147823d0d2e0a2417492d31ec1000e02384330b3610e4001812905a20b5c2f9823d0d460124187807525623f1480b88f2800704a40cd81910be606ac02380bd005e026c21c8002813706ac0c8819b008e17cc09480bd005e01ac04d830f88720c3a18cc3bd12d627c209fc13f05e5000e00193b727f1026e0c882cb05a20b5c023809b0be6066c0d58d4903ca383c18c832f025200bc035838d15e20ba414444319522045c1a2889e87370e6c8e890aa87370e6c84f849521110e6e88c849121090e362f981ab0322066c023809b1a9207947078502863335dc281409b8be6352404d83190e060e3218cc09b0be6352418c838d847a0a2218cc09b003a066c0d581910be635240f282cb05ae1c2437d82810c024ebc17a8eb70446131c31e8a1883570e6c0d58439054a0c641ed838d0aba35521c6cc4108ea0e6c21c82a5071a0c641ed836d06d2125497b92fb086203ac6508d45184a364c6878a0700b6116438a44758736153421c82a50b22069c1c6831906d60da497b92fb01d611d46198c15152e30422a6c439054a0c641ed8d551b8e281461b439b815610e410f82a5071a0c641ed92fb01d60e6c6178dc31a5635346df83eb076d0e6e1ed839b0a9a157661b8d9b1b8d15361ed8591094e11d46078c3307d20eda23acd1307b50e6e1ed8d55182235442538c52871b0f6c112833f8872012218cc2d719710a1e2268287089d0c4613c823e861f012414f42ad847e1e0c02442a9a0fa39146188c1b1ff10a8e7ce907284ef3e5c882424d84020e1205fccd5017d053e7da884b2045051e38f85f7067e1ab40a386851111051e356871f25e2212443486150d1a1b4206fc5871cfe037a0a2c4b51755041e30f89fe81ff099c01e844101160ebc3a987570fda1e1c209855b222d019e9578066817314f452f407fa2ae01662ae87e680af38b403f80571f2602e4165805907aa2fa481a83f12089016602b8f9300b23fcc05c90250596407416b9047076e411205cc0b9204903d62568a9881733ccc02c8ff300b6015c7c980eb00f21d1c3d787ab0172411c166901d05ce040c86a40b99e6601647f980eb00f21d4442280591fe641141fb913480ff01647f980571f2603ac16982c505a24094823901d1e660b9c03c87b31889016602b823d1f25015e822902500b23ccc0758e2d07ee015a02cd02500fe40d402c8ff301d6411405c8e2d01ea4104163921d207a0fec146926081eb00dc2c780eb07f205449718000817338b4812904500fe40d402780591fe608540759327243a1e1c81e874f0b6e01bc1fb800102a241041fd83cf16be48ec648407fa08a01fc7168ec70b2a02e464b93db0fd502e61f4904480ff411407c80f71c5a0fac075807f1e66409402bcd970292015a03fce2d00b23fcc0758d0b0a9a01fc90e903c80ff011c107806f16d202e45f940599c5a4114075858f1501) (q (ReplayFast.packedGroup 6 0xb72122c4a904890dae51983bb10ae1ef21b4c7010a9d09f613e8a28863b07a468c4319854218fc16e430d8cb219842c342bb802e0aec70f42ffa7663f5a153d31f22a647da152cafb06bd0a1e1ea90c684e34abc2f08286848b129c006421f92e2117c48541dd9bde077474e84391ea63d741f8821f04923c5a10fc23d1e82366c79141dd83ba3c5c7ae823d1e46016c7a0803307ee03c403e87470ea21ebc4228dab226a0b9c00682cd1e71077610a80ab11ea036c3df821f001a3d741fb81dd0b3210ac7ab80cb1eaa0914237843518723d6c89d88f3081e0fec24e8f58848b1efc7ae83f7006602ac30786190c2e4fac3fa91f704f216dc1c6931e843f03c47ae83f703ba16642c78215006602ac47a821f1eaa032c2158f56843f00447ae81e11e46351c3078ae308de19d436f865b0f5907862eb85f3258a16dc42f80a30b0e47e499d41dd9eba18047a941d788ba45ea0e3c5f30ce2202c6b1891d0466197c32b91d8820f074c18e40b7816e369c4db82ff13a102de05b89f88023004465c40418f0a211c083401180821e0c00841ab95be143a03dc3bd136a27ba020c04108720042020d17d25f6004402085f30e2207841b68369189601ec46885ed085610d422d913b18ce1c1c18c4041a2fa4bec020803322fa17cc1ed805b07aa081c112836d06d2183c078807d0e8e1d4498487af108a08fc03d8a8711a2354467e84c71a8e36ac8ac85c3011209c46aa855f0e6a0b5c42d8c8280f700441ed82250e1a4dc497b83fb0cae069a020c0110856004403d917d18662fec9848c0b07aa0fec02092fb0c1e06ac4228789038e300c86f805103ba07840eb870d0152187480c874f1991071e2c78263038d06ae2e18693182101ee9848c1d18160f541ed8a3d184210ac008c07b1866004465c40f58b1a4ab2008c07b048a0a9460882d117fe0f6c16982c5186e303c256801080f732e4289807b25f602ac8be407b848a32e428992fb054a087c07a8c6b1a5e35440d582d3193a371c0a4807a81eb03ac1ed805b00720fc4419807d0e8e1d443d787eb1b560f6c16982d101ea184c6aa40f581ea1a34641424599720a941ed836b06da0da4984851325f603ac40b8245186630546088c0b0b1a16ac132821f17f6303c0d582e7061a2ffc58689af02060fa418182a70f6a1702122c2a50a264bec075881726120e1c1ed82070072016c40f8d5119fa34e41f88c5504ca091403e821f18961d1c68d81ab26ae1cd240fc2a52612144c97d80eb07b6205c6cd8d671a2e099410f8c6b0356207a419c05b007216342d583f1189d207e1ed836b06da359c4198d16902f4c241ed836b06da0da440b881f1ace345c6a8821b25ee0b5c1668833993a34bc0a482e718e1207e1ed805b0b1a0fc463b481787b60dac1b68369182a3044605821b25ee0b3460782e7061a29f2408c58d1b9d1fde2cb8d3f1cea21b2015c02b003e04a480d468b89fa10121fcc05b07f21a2c8b491b3174901ee1f5807a8e7f139458e439f873e1f9439d87e7108e193c2b191a889270fc458a403b807600d40218dd4891b04cc59d43af875e123425584932201128e24f84a3093612a4885407180e22c3a1c7c73f071d1fd674e8f5d098e3c8a3f4d40323411f461f5884c8ca319448ff88648da31b445ab47c584ca0eea3d2cb2b110a2d5a065c05d01951d9e01387a48e9f15f43b346f591621d3a33ac6e70de9037e01380de8a6b14d444940a18cea4cd2010c02101411c5629c87148f7f175c8f840db8536036a3ddc36b13e91ece364892c82db00540b641b1842606c20a6c5f30299144627d85108f4b007463947a3971e48423b3c5850ecd028600980a08f3f150448847958426415a085c1ab0215154e2a992788f27165c9dc477b8bfe1cbc38991288eef29a49ba47759d52024c76c4753883222e23a7c6711ec91c6611283db0e1601ac9ae471583ea13c446046d188b22d4a2aec71f0e322ef224cc60513450ba64208b5119150a5614a909307c2394a14ac3df07ee3922148c499052200342498f04852312442558e9e84b712446fb417f9be205fc78f84931fc905fe24884ab1e3103ee17491ab0e2a30d206dc5d701b605fc36880eb0522096c2b585990b3617bc20383e7264603ec0e78a73258a09e442f801d1ac608ea12dc2110bae11bc148817f051a45ac92382b70b0e36942f088b92362145412d8025002a4ae42c093090da20a543a7852b086a399c2ae861d080e1dc49b089b327991d3e14a93650b02028c6c78025010a00543a7861d20324e5a3a7c0eb0e9e1d4c503898f08b20ef44e793ed13dd1d4e83c90a7214a393c98690a31dc2162c01982cb1e961dd4241909c8e9f239c10d82cb262d1d361a190208523175c14b8bf50da20a3412d92471ad2005401292d306a23d840968cc284d32bf40aa830313d903ee1488201257203ea0bfc28d02fd097e1748ec8831f130c64c417f8bae096c0bf92471ec2097c3688bf3031d05fe134817f248e1b4435d835326f505fe13485070bae096c05185e123a6491c95c82110bde4d9421e83fb0a0628d41a9892522d5029605291df1dc605fc7a64677949a3dfc282426984224c24134850321e24daa134d30926d61b842eb82110e1219dc342425f851a07f42eb92b90e9a097c2eb91f104d11d361a892468e2b00549cb46f5a612) (ReplayFast.packedGroup 6 0x3732475c66709510e366748233071906468af83d30b660642274d333060613a2451c9c9169d228622d807a911f04cc69b48458cba4ef204dc5ef0bce026c417c65d100f17cc9c0409b900e151c958835d0be64e7c04d88531f922e8497380bd223a36b417c90e51992451204dc09b116d04fe118813e900f4ac42f6835d0a8e201c45f829e900f4ac42f6828d1329067e0cf934b19cd006e2f785e700351fde24d873118011f8682a8f0f04c63fba3e7c49117dd1c1614d8a2f130a0bf452340b581d6015c05a462f8e0a272c11f44d189a218bc69844738be63f521f0c4730a7a23aa065c3e101951a862618c46808f011c118814322be1a843f043a18b220e822adc08b142a33d42ad93728ef74884198475d911e23b2389c4d9238e2ec2385c6e50dce1c4c88d86d90dbe026c38893230e16091c14f470b8db21b7c04d84dd0b2e1c2a389c6d90dbe026c26e87110b2e030c958829f0e17196434c4455a72223ca04dc75d0dca1b9c389911b0bda18ac38485f30b2e1b6432e85e709ae293428184550856114c04d44558cba1b9c3728713036a165c2f985e7149a140c16b862b0db2135c934875d22361c2c2f6870908aa4ac44c4475d8e261b9c3728a628e27030c21c84330bda18ac38485f30b2e1b6432e85e709ae2934226850301351c2e32e85f30b2e179c526861c8d374f9c07646998be639fa330c6590cc210a228fc6810a05064e2f386e30326067436e884524d21d7210fc21f08c225c2251c52d1211127e2f688f2893701d428342458936127c25182451ef912f626c86a3176112a6482829b246902669ad9254812f17cc43f80970caa178c36c87f6812f17cc04b85e51a7d025e43f85970e5e0a6c2f9869908761c2c21c84330d3639d466487f7051e0a6428992b90e2608fc2db82351e02356c34e85010d32136431f8a87012e031493581cf0406147c25e4097950e13643bd81cf0406031c04c8097095212f65a08c5f103612f44e9477b8be602f401780e91c1e201c23c881f0912465a389d0dd19911a6e43f86990c5b18b4388451d868a0f6a271c3fb2489135e2cb86df0bce196c2c343ff8cde1a6c28e84d6873f45cc3868c7486ef1b9438693fa834b069408543758b220e7a054d22101510bee87889ba80af0224045805682f3150c1bb410189f2138c4f940939c8e024c70140eda55e0a7a05cc44105f50246147823a80e701cc030891501221184579409193520ffc03089150be6024457682fd15c2119422d8b0315f217942f5877b220d02460308915135207c41ff85f30e62119422d8b0315f217942f585ed1a7e17fc53c8f7f160e1364048407380c224544d481f107fe17cc0398aed0e621184232845b15e62c0c57c87cf0bfe17942f585ed15fe29e47bf8b0709ce024626e86a901724ebc511407380c224544d481f10e260dd43eb879b0fb21d943ea83611142228c394882f15fe04cc273858319761a1c01a8a7900e603b4078874502f20404135809118b120be030891508c22bcc3e7c3ff00c22454232845b16062be42ff8d988e270cd41ff8a79068a0d0c19b8b0714462ba432e86bb0a8e4dea1ffc7cf07fe1f3c38990ed135220bc5828061122a116c57c85ed1ad61a1c5838aff0a5e0ee458084191ab520be3e78b0513520c0c1ff47cf9606018423289148e272bcc030846112290ffe14c8aec86ef2c6c2804061851a01820bec37122da0d0c0be401b803618d2030c06112362bcc14d8b03135224442f9837705fa2b84338921315ea0bdc5838d4f05422ba43e78459144648ec57c437792220a6c5818727135207cc2f9837d0fb21f743b2882d07fe2bfc27385830d0e047c295905314460ddc25c8b070e262c021ffc29b160613f41ff845915f10186488829b16061c9c4d481f3160a0c0c496837d0fba20b4876806108b22bfc57c80dd24760ee44c18a23105e2c02496caf312370a6c22f8b0292230a5c1468aec85f736bc02e82fa91eb0a0414f48ef81963b8a473cf4501963d1a460d09b019642521d7c8c1075e3ddc00648e3843626e446848d785a208fa12dd199001a096c6fc48c1875e2d2400684911ee91a16373886480230044342477b80221dea3fbc0110fed224e00891a68ad300442b4488980224bfa05fc011017d221e0088c0490ef004467d41b3802206ca43ac011185521b60088a4490d3004468143ef80220fba432c0112605216e00888ee90af004448d451f8022147a424c0111ccd21160088b8c85c30044170484180224a2241ec0112519044e0088112833300440cc4837802249f235ac0110d6920ce0088ae2903f00448bc481780224daa3fac011230d1ef6008914c8f6b00446654789802247b23bec01125d11d8600892568ebb004491e4635802218d2035c01100d51d260088d1083a300440e84177802205da389c01121ed196e008865a8e230044501470d802221b2385c01110ed1476008851c8433004410c4707802220f237ec0110ef91abe00887608d4300443ae461380221d22300c0110e25157e008870a8a9f004437e454b80221aba287c0110d411376008854a83cb00440f241678832150c0b3843d244e06ba1f1c15d07c5131e4a08aad015e293a254c011142d0f6e1ed8d9518f10f6e2308c78877b0804399438797be2f9c5c484dd14c9085e10b85310a7614f45f1436d823e)))) (q (q (ReplayFast.packedGroup 6 0x138215ec5750785083e910936500de083c06e82ff0afa0afc8dd802524360af461f8fd490b71e0c20285a110fe179428f878307aa216c21588c11ab60a64450490985ea0acc9ce48c19dce230472a48bb88ca2eea447c8bb1f95111675f8ec11d32111475c485b8872144a3b3c393244e0eba3a7cefd16263bea286c6df0a191386270888e8bff17fc23943698dee0da2015c017005516162c289088ce700543b3457b8ce61d3a11bc57b046d0a9e8bf82a68577009415d43bd85360ef2010c01f00411fd63fa858682db470c42d4027804e05b2008c5e7002118960098b2687df15f41f74427a7ee109a0cdc2af033501fe256807e882f189420b48778bde21da0d9c1b318a1053635f814c921315bc8504903855e0bca316c35f063e0b7a0c8c191128d0f86315862c800b0f8462f84630009239e9268d9686ef1b947e2883306ed08d61af8f6511260b720d3c577046a069a46ed13b0e064892468c60127bd2296145823a91470d6414f40a9804e009400a8f1b0151228614d8889914223422b5c99713a20d1419b834313f6270c93f898084b3175c621825883cb080c0f242378ad615d411b8b9a90931c0416382f68cdb19b48e7481780de0f3a022c04517f2381c0198eac8ffb1cac87884dc8fef11948fd47c3887a05142a441df83be43ba3d8c68716f91eb604b8506879f0f3c27e83d28e8719c47b546338c661c4203dc07b08b2281a029c0c500a51c3e28380568dd31c749fe87b08d233e44348826104ce3b3a370c18302422a32020c04116651b6e3468d0882fb05f48b643758d1a0dd2321c7790f4e09d2076c6e70be603b48dc81cd0cc2114a2f1c46514a51436300817688ff1b643fe447b8396076c88e8888889f164c5c0405f80be25d481842f9a1c6492a0a2c6430bde179c36d85f30dc2051491b926910a60be47ee869885f3113c37485f3028a49a421785ed05de1b8436d829f2372072c0e682f920ea21b2227c5ef0bce17cc0a2814321d509f6463845f163106462328bb8828b151c21a843b085e15042f685ef0bce0bbc0c886e90dc21b6c37285e3237207240e581cd0c860a2c3fb870f0be61434479913b089e1c2488f931f047e0f9c0a2887508f6134c90d892504f9051600f893b238611fc0a284b514d511ee43a84d308f62c3a387c3e70c21190e37485ed0bde179c17785f30dc21b9489480748bc717b42f785e705de06442f986e52702265222ec45f08c22292177c5e908ba1b9435185e703221ba42c086e50c86166c40b87090bc60b6c177823e8c87064437485810be6205c384918f0bc70a6c5038db308b201ea0c8c1910dd217cc37086e50bce17bc89485e300ea178c2f4c6e50dc2179c2f985ef225210d420388490a05178e37286e10bce17cc2f79129097b141c5d88056894712f402b445d8dc21b9460041918322178c2f485f30db61c445268f950a05064602b85e30bd217cc36d8711149a3e5430e40b989ee015a05ac05722b65012051c3810c85015e72790a5016a400422e8ee101e202e402b8407080a028c813884b047a3eea051c42b00de16dc107874301460e9421a89072146462425140a38b6e1d0c3d685d700de083c11e8279258a1efc42f930d263e028c88a81912376457c3e1913b039610d4205829d0e1e4d2205cc45d1dc203c401991e9016a400411e8fbb0b1e228c8138bc10622036c84b890301724c348478c9524c1228e5c08ee088bb02d4800823d1f76163c51b8137210e00dc2e59027096e1f8c3f587e50e6e1fb43a8873b265e423c9e4843f22f610cc84b40b5816a0fdc45188dd11ce10e48438b15096e11743f187af0fda45648bd826f2572409a46ec03911b9239e02d83f700fa228c3a887eb096e237621c90869147315c1fb80b500b63b8401980f1011601f43a587510eaa1fac0598811210e228c21a90a2914706040c2808505a241e205ac3f7212e016c2198ee1006603c403e87510fd62044215908680af015c7dd8407214a03ac06d90270872212c770405780ae28dc7704057880e393c1ea80eb015600cc11e900100b601f43a5875501b610ac02b80b501664c1446b8435010a060485141afa65606ba426ce85088239ea038c23d00e105f60be8a428e7320cc36f860109ad19265248aa6854f47dc26682a68b2b1c0469044f592d229348a744e99082184c95d449795aa2b0a249c4e911450fe620784f512a5092e3d787ab04964a920f0c05b0e71075e37b88dc810b021474d81d708723d0a042cded010a3d3a053c451014d021607881d71e8616640428f15047e163c1fc84a51e8a2e040f08f2f051e185c30c8b2f248d0fe630781e1810a3c542c7823f03ae3d0c2cc83f717023cbc06d8311248e11bc14f842b086a0d3c53a81e111cd02160eb8f4307ee03c411e8f21010a0fe47a5842b0c92239a042c1d71e8608f479080f107ee016c8b487470f5e4564137874b0eaa00cc055800d228610d41698f4d014a244c0598f2f010a1e720ebcded07d63d3c2c6849703ae3a6c078890883af3d3c2c68ded07d621343f187ed0f5e125c24985950866242479781d71e8d242611e8cab1e4116566f692b90b9609bc8ac8f208927124c24bcf15092e37b2249cded1e9e00e4249823d1e410e26044859504c60e223fec6df09b91fc662d84410ffa1fc205cc3f70171011601f8039008a) (ReplayFast.packedGroup 6 0x48842a480ab134a33dc59883870e4a09b2104c2dd05864dfc2a48217134a2a7c054cb65166100d614b829b014215cc7e2935507aa036c2cb883327be45cc386828d080e101421a8439074a488405486f50bba4c7c11f82d305ae22bc1668f7b042e0dac83d902f1cbe42fc82e900b03ba2c4410480350716025408181e0814302840c9c5f305f502860c982970141064e2f4829b2476414c45f828d0be60b440c9823e8143179c2f780db0142101c20285f3085610e41d2936501520aa430e80570572413c10791f685730c6406c88b885530e942bd93408143140c05080d90be621da050c5e90a06179c2f785f306c630e451382a905720f341df85870d6e028418cc29b00f50ae62f98ca306320ae2154c5e90a060d8c2f980db07820aa481490a91ca210dc65184c3085642443f89098886f17a485490ab0b16394436483cd213e0fec30f839b0ca242221e0c3630be6140c2f385ef22be33a418c83cd077e13fc05085868633328c1e1892485530d8c06d82a91946122466d82b9874a0c62154c5e90a060d8c2f985e70bde036c1e683fb077e0f041cd83170b0e1adc0308cff04de4c7c15480c101760ae401742a981d6488466e8331088605f415482a2879b179c2f78401146a10e49b243cb89fa1a8a1e1c29b0b3210e421584352442102a1dec33121b62cda1b1c5f30db21b7c2cb85e701b21e24281434f933e0c6664982dc862f17cc5ad4027a4420d7c9538a0d058e0ad43298f1b184e009c1de802f0c4a1e3a17fc61d00ad0aee00e8c35061d075e9c691c90d45071e3c1823e83770f2c1e6857727a9061e5dc830316f105de17788b682bb26cc22f8a0682a7165c3c985f082730d4440582af22e208cc88986c30c99033e4cd81531596139c067866502722b64562871509be19144598829154a2a24409888525b2138454a846915a21bb41dd93af0a86075a09ccac50272033c33f899b02a62b2c2f984df0a062a94396835902ba151435c83bb062e1bac21b8a890cb205dc93482cf05e905764cd80cf02a62b2c26f8aa50cfe140c09c84e715a206ec235852d152a43f47628a748273054c56580cf0cca266c27381f50a56150458e8ac515a220a440984e0819f054c565899b09ce04cc56b81870e62071c1dd813915b2033c54a834f057614ac2a08ac515a2057425f91d510522094409881907850aee35d865d0dd5033e09c8ad915ae071c1dd81870e62054c565899b09ce04cc0ad80cf06b2197415d8ac5097e2b442a0888a819f2b5c0e383bb02b60d8c09c8ad9030e1cc40a98acb1336139c0fa81331fe21d041ac865d1216072415d855722a220a441280cf1026206455d8bbf05fe2b4215dc52b0a621bac35c8ad082732b5c0e383bb030e054c565899b09ce35ec0a98acb1336139c43e882910261c6c3988a95069622141268a8912160d9409c84690516054c565899b09ce04cc53d80cd1aa62b442fd937e838f4edc0c3c319154a266c0a985f3095e0cd40c388c701360bf456c8a89067619c454a885318da23840e3891d10160aec0ed822304421bdc38186c3046608ac3c68d7721fe1fd20c3c4af066a0c643358ad1030e1cac32e900e895f2a94394899b03ea44843ee882d095e2b445478ac4895f2a940a98acb1336139c5b2852b06321ca409984af030f061c56c44af813648fc0d5889f023e414a18cc3bb063214ec5624319954a054c565899b09ce2d9435388c685ff0f0c56241ed85fe43fa0a9c1531335061e29c8ac482a717cc0a9818715ae07b418c889f0772271456286ad0cce026c1808ad9151233a42578cf323e608f41cb932b00a5199e18c81ed113e0ee456281530d5a199c20046ad8a7214b456c923f15a1199e1cb8153118e2a9425792b115b112be0c38ad703ea0c640f6889f07722b144358829101a2ae44598645095e2a2218cc66703db07b414b8aa483db061c56b8303118e14ac0a981fd0be64c8c06185c517a207540d7418782a6061c18c81ed156519ae2968ac48ccf2acc230890a8633061c10f41eda476199a0c3c4fd02a62b14433872b0e624ec456c8aa5113e2c2c99180c326ca0cd40ea81b282a70eec0c38ad902a62a940f68a8905fa14f446341ed830e2b641dd8153154a2f5c3eb88550faa1f1c3ee876f158a35840f64153958a0eec0c38ad90a7a07a438a84f1024220a441387650ed615e454a83bb0242061c56c81e9110a0d2c544813110c2054c56b93d30e62242c03b88671565061e1dd8319030e19ac9d38aa48cd72b14278866b23de0bf454a8d611511061e56b8319077613ec562853b024225e44148825104e20c43b288190ed61f7c0418aa50e5a0d643698a89110a33a41c28a950392056c0c386ad05162b4435c8bbf10d91b4e180831c8d5b02ac28488851636457c54a89252452454c20487c307f6141a18cc67b151219bc1dd831795ae0c040988d071b3e2b120f6c3bb15b214fc552871d195e07b454a835f0d5a15e418b86d3023e0c62463c687158a13c44cd46a7954a231c65789111a4a1a9a488c1d31336238618182fd15ae353c54448d38802233e2cc842b08a2113446788a322e5233e57880748adf15bc7e28697828a1a5a466c59b106d1f4633e883681a73bf46f18f111dce3b0406987d091433dfc352457591c2239446688d3038a233a29acbd719c2487a1e1c5350de2)) (q (ReplayFast.packedGroup 6 0xd1e030895b08c22ea420785f306da2f9c1ad835527220a7c1a3822f274a006c281436d93ee0d5c19a8061171204f44ad84611752103c067837b07c61f64295852f10262f7c1be841925162f6446e813316b90d1e4fb809b027a015a18ec9f717ca32cc6bd887b16c620a4442834b0eca2cfc6968301063a0a841b643158a5e0df45ef402d805a10645ef423997ce1c6c030895b068e08e43ee936c847314f441691db00c2256c2308ba9081e17cc11c89fc84ab20a4030895b03f2486420c807306ce03343b98159177e2f9c43e89df14ca14ac46e837d25162d745ec412f93ee04bc0988133167e2f648af91c7077244b45a6854306f9018614b8b8900c2033c1ff831504aa026c8d8923f049e2d8c8628bc284ab0c540fe80c307fe150c5b78061019e27dc5c481f30be62f9c12a87d50f42100c5b189bf005604ac5e18c81086f106446e44038a8624fa18ac0cf13ee2e240f98a65062a2f9c12a87dd105a10dc43e431587fe0c545e18457080510de4fb84f90807009c5d443ff819e2e244fb85f317be0ffc5328343080614c45b289fd196613e435a8ba888072f7c5328b89019e0d0c4fb81f30a6e2f9a1ffc3ff018607f45ef80cf171201848c5893f178628845b143ff819e2e244fb852b0a8e2f9c1a283e3827a2d921bec3b9066f1064945431581b21d4a0f8c12b00a504f626c81f5196627f427c8ba90d4618fc0f88be70be6154411c840f052e101c9918b89074a033c78d8345027a1ba45ef423996ce36620f8c65d1961055e18a826f00c2256c4fb81f1066e2e241be8a65013644e411c824f17b2055c5f2437d862a033c19b8b8904de01844ad80af07c6116c5ef921917850cde145831580e60c545c492b1110a46e47f88a6516c607244ad80cf04860cf4057845b251e2f0c5df8bde862b0dc414f89f701b2484c5f283030e4607cc039837d0faa1e8465380570a0e140c5138ce90afe2f0a0fbc1f701d60dc48cd89f706062f9414f82398ce208ac7ee8c7f019e08e40ed82a1055e2d8c19b83cf24262af45f38241062a09521e7cc8f0d310f367f68f0c8787490c1ed43c19b96376c6f1885d1b990efe1ec8d73020638f21dec0ed119d0e1e1dc88d286df130c0dd42278116104c20885610a16089c70e43638b5603d218cca9b156e49045584307947e295c9208a5085f7207420142b98a72464a154c15525a20d1c31e42a38e1630e213bc47107ee1a42128d29906bd08d639888a0841f0b9c125830682ff14fc0578d6e82e714bc4ef416792ba236c18189368107059c4a4829716fa0c0c27d808282cf13ec0b38b7d0606020e33f80830f61059e14c88ba81072eb404c816712922ef44f48b7d010613ec3ec87dd102620b40b98a8f176d059e5de8bad13d2059c41887df01060a5c5be416783fa0a6c0fa872109de155c31e852d0186059c5db41738e4207d42ab852b117a119422d8bbb1746481c20c81cd01ca03849458aa102ce0eac06284c1005e11e45d9414b8ada15f42ea93d08227153c280850707fe35da084c89b216103e639893ca815338fc0a540a185024c7a01ac59b037a3222013c29701420a6c0138439080202ec060857326aa02a401a823f17e20a3407b80f9165100d614d80a1006a009c21c8407015202ec06080c30ae64d5406d859b037a042462e823d0c4a140a084cc891ef502a6050829b006a31d401384390802101c21985731f8a4d54054859b037a4fa40bf80c306be02ec06080f701f2221c16e8235022605cc1b740a981860d7c0608c90804f0ae4050829b006a31d47e283d501b64d9414b828d004e02a42038401087a17542ec850319461ccc2f884c90b361374780820f117e0dac13b8045111e299c31382a30d2204242538374841f212492c40a9804e0a5c91082b901420a6c01a8c750ae6036c2cc81bd015208f4128820f17a23222128c0a105363f142b9803518ea0ae40138599015208f435883c3052e22fc1b5825107f6085c864907b143e01ea128c29b014206f412840a9874a0a5c910936505520d7c0fe8bd10b8a06ba013c28d052e488415c80a1053600d463a85731f8a4d541ea80db01d60bec2cc842b07861ac466c81bd0be245cc5cb8925058a24fc01382af263e101426c80a885f70a3414b80a1053600d420384010a061ccc26488cd1ac23c0215cc0a1053600d49aa852b085e10d421d840708020a5c26c828d0a061ccc1dc84c9119a174441b8f0109ba0ae42a18d61232909de5bf827685731aa414d87c325b61b141b58b6523262e14104c459172905fe200817f0d4234820bfc43b2442328c480403581420f5406d8297006a2bc46bb83cb051a05fc2cd8599047e3c04686923b1b6622e43a982170866488495383310d9e0dac557417f8412100421c922126ca00d46bb83cb053602847e285f10baa10d491c857307860e949f486a309b20a3414b935507aa036c0758251047a0aa405481fd0b8a1c62054c335042e0d7c9538a0d04760b1c02a80a902fe096c14893011646098c2c78f34855306cc6484251880210e49109365086a0a6c05085f10baa0f5406d823f260e083c0d983bd042e0dac86b420fa4ee235c8294209853602842b98fc50be217549f480350d4613641e58d77052e4d5406d83fb079e47dc15e8013003e2f448e18bf10e8646dc96d821504120cd41af8c8904a2) (q (ReplayFast.packedGroup 6 0x49c4108e2f1b0e3892077ca15030238c48bd843f014f4f2411f408f9bf237a48bd85cf087e21440478df680c73a046fa84ab2785003e21c803d1d2e02b40e1800b0082164c8b787810e761e1442387870eae1d7c1fd84350856018c9e4808f04b6072c0538df71c9a3a1c70e800f1d121a342d5913508c616f2053c61f014e049c0e28084814f394461d8e90811f0fec1b740638bae036c21a842b0b3228b4053404187f610d42158e93001a3a140c081270116079c7458263098638cc9ca81bb0f7e00541d6400b815a10e401e8e97038610d4215859900163a4c73d800d109a3a140c0812701fe156c7458e6304c638cc10885d704e20c8474a8cd10b1e16a447386150c1e388c2f8828508161b8c43b8840801702b421c803d1d2e070c21a842b0016010474084ab1be9010612d859322de1dfc3f687ab011601042558e77043a11048bd8413082238c42e3850910be24941858c4d1c810106045859322de1dfc3f680851bf237cc2208413082215942998a130d1a37ea005c439007a3a5c056859322de1dfc3f681c3086a10ac09a81cb0116002c6fc8df71be6142c40a400b81160e2c2c9916f0f0e1d7c3bf87ed0f5e0814077800b1ca230b473b8e87088204148aa8041082e104c39a808f02f61a0c34485c900c64502005c5930302049c1ec8c07077e39cc005826704c6110472d8e2f192a09bc13c822683973a046fa885d1cf904d621c803d1d2e02b42c9916f0f0e070c21a842b026a3a046fa81811042301c71d8263124a38b490b85d710be0a0a09ace970b2645bc3bf87ed0f5e022c0e581f7043a04d40428de7088203fc67285ad22f6077413782e71bd232546f5421d8fda1ebc7288e21088216b420882e70a12249472041f79cee37cc0c081e71042099c1318e391cb238ac18d82828397022c2c981cb1cee37cc0c081e71042099c1318e391cb20cfc71541cb811611a474b859322de1e1442387870ebe1dfc3f681cb1ca230b46fc80ef0882104c20885650b92173428b864f0fa61a0c34488388397022c74b859322de1e14423877f0fda04d40428441082615940e2cc3b1bf504d60458e970b2645bc3c387570ebe1dfc3f6800f05be24942849338815b00f40e184350856382c6f28e151c22022c0938e0d1c2610d47088de5095610ac70580ad026a0ba2056c58b1c061a3409a8e090b5202b49be85c0826b304c11f40ad8b5211040568134807b070c21a842b0b324f941ea83fb007a380c7098e091c163854708868d0b1616a404584410b8220ec39b87ed0766104425985090a164e6c706403d8b324f941fd83d5038610d4215803d038a39247298e511c9616a40458441043a1dfc39b87ed0766104425985090a164e6c72641c5838600f42cc93e507f60f5421a842b038a3a5473d8e850c2a022c71181cb26621ffa0e5c42b1d0a16649f283fb109a10d4749804f22f6104c2088e330b8e142428592c510be3a2c012917718da04b20e2c03d0b2645bc3bf87850fda211c0e28e791cee39c4346808b249e15842b18415187614cc32541c5807a164c8b7877f0fda1cdc36d8e831d22022c220841308221584284850b07663a24259939a838710ac21c85991bc637346e88dd90b26070c9f28de107aa0fec3468dd7088244c436d41c3887237446e68de31d2e07149ca83d507f6070a0e2c4391bc637346e88e97086a377c1e08dcb0956005c6f0859322de1e14423868d1876158c30d924f236e0f7c2618dd68387378436d8dd6837f17cc330873901d90636146931e810f021c5634173896a00b20accce30cc618ac269413d8d725022097c57d08362a4a054cfb3262a41ca030ca0b07260444122402d805a241c03088f10152257c29e837113a2232c0148349081e117c4a0812f069624ac6bd81c509ce01cc9d28956825f1cc41c281cb225a255c2738d7b090a24ac4ac8419280102a61ac865d0be635dc2f786970ff9018601680290e62241c145834d256201cc495895f038a22342078b9d106635da016c465005300a45f38193015100a6054812f14ca01844ad80cf015e1b2438d8349081e118411c8ba9171249b44fb813d17b200a496781330382070c0ad8bdf005a2d8c0abc34b280102a60978a6500c2256c06780af17ca055c364834913ee32cc43d853d08c211b46bd8029104e2d942078ba917be2d8c0e081bf02b2070c3b58b89005a0d2c0c6831d084e48c408f80a90746328a0abcbe713ee2f94030895b196611845d48157171235ac14f840f274a2f620abc721025e2994030895b06b2055c8dc828b167e07240398365026203346a98bdf177e103a0afc50100ad04f6659926d13f904be030895b049e2f9c0978b89081e11845d489f702e6057c5ec813d0d0e14ac18a415f80c2256c2308ba9068e103c0978b89049e2f9c09984e702be05cc2c1811f0d0e14ac2978d91086e2f7a0b9c061171207dc4ad415f80c2256c3b18765101e20a412a817317bd04be030895b025e11845d4412f851601842078347049e27dc09e93dd13ee2f9c38d806112b607e403980cd06ce2f941aa852b0a86155c5ef8825025e091c3a2815f16c622148898b3f05421edc17543558be607fc0b0939f048e1bec491424fa56201844ad84611752026c4fb840f17120a7c127813d0fb2204c030895b274a4abc5ec83ab1ad648bc5f29213167d) (ReplayFast.packedGroup 6 0x6c02784350be6023c21c842b0302061416d840511ae063c8489029213242a43f88e50831f085c34a928b07020a6414581bd1f8a21b429084c51a4106161fd823f01fe16dc8c482171f7a42ac7719029089e39420c0c599003610ac2f985d708de28b443f8181047e0a3c42c91f68303175c2cc804f17e6324c144850305fd05466e88e2704c6380a085c0f11dca3b6c76e87f11d85023e913801a8103006c013922680b3222402b401b85be166400d85f300b210ac419926718ea45cc237870d08720e9428c8081023a1012040c0590036023c93382d9066a009c63a808110ce1cc404bc40f15222c2c546408f803601649338087906610ac2f985990b4a31d48b9846f029604bc3868439074a146408e4081a4ce006c02c8027022d016600d80270c7e185c30c860100b213641fd9267085604d42268cc91b761c3433682d90d52089419a8233045e0a640408b2506c24aac39487d90faa1ee43d08965011e19a40438835135a17e44f8408f95ca202459c408785fa0bb2040ca8704b901fe5508351232d01662f985e50bda34fc09a402d880a0a9c11f401b805a006c30b861905b21a14373823f065e1c34354842b066a18fc14c8617089a0a6c01fc3db0eb62a1c199402d85b21b9c00d86190c2e18042f985e51a7e4fea00dc01b0b3210ac16c86e726aa45cc11f808111e5006e09b922105b20a5c21a802705361b9c5af905319e1001e16d8b5f05b100067d78f9f012e00042f385ef000e3e8c215803f0be600b400d9381013e0b6c2bb868d0dc61b744a9865b27a100fe0038fa308723a9c000842b0bde025c7cf80db01363e3401f86e702a21f147d0403f804e027c346803f052e2bf42b88798807f369445c401b800e3e8c000842b012e3e7c2f9801b005a027c16d868d12a61144451402d800e3e8c21c8ea7000210ac04b870b0dce05447d083bb03060994228916b1f19001e0008007005a1c2c0859267000100b600380010d923e7c04f868d00fe3c4c04d810a800f0e5c00081451f5a1b247cf8ea7000e1b9c04f868d094e016460640079d4e00040a28fad0be63e840c282db0db21c2c1dd82651f1a19d412f916b087a135c3f44001805a001c7cf8001013e1a349138fa307d200fc217843b1d4e20443f2873b226a3e1c04792fd1f49020695f844d08a2216201fc0070002025c01692271f460fa404f8f9f0d1a3eb42538bab1aee2eb444b8099173a18da016c00105bd001e04b93551f8a15cc000802d1f4616648b982df086a3eb421584390b32009c7cf809f0d1a025c003849d09223eac7d483fb112a46f43458952800f3e9c7d680271f3e027c34680970052001c7d48c470a1611944ac402d800200fc7d682df012e3f140408ea7004e3e7c04f868d005a0b6c0d48087072e128424a8fab1f524be4200402d85be10bc04f8027012e0f2c8de8fa9092a00b48c0840e807f000404f84a71f3e0f542c580971f8a0204753803f073a1f9439d91351f0e1a340138029150a00b48a287f681030f5404f858b1f3e1a3421d8fad094e0e643f3884705be02043e78fa881033e7c04f868d012e001e01391bd070e0f2c5e24001812e165c0008ea7087210cc21d846f1f463e9c7d68f8d0ae63f149aa8081000e368c8bd8cf91f5210fc22085091f4a063c2a88faa800f0fa42c68fad1f4e1fec3f687ef0fc60e74003839900621bbc7d2848f024e3ea2040c09700023a9c21c8fa307d216342cb846f1f1a10cc7d3808103021fb43f1839d034a1bba0c0d17b087e11040538fa48103025c2cb80011d4e10e47d183e90be206f42378f8d08763eb42198fa71f4244fc4bd8d6d05b24bcc7d48e011b461fe425b4001800210d47d188110fca1cec3f187ed07d216340c08fa70b2e025c7cf917308de0ddc7c68fab22f626f421f84411f0e3e9420393c8800306040008f130156165c04b843d16be013c63a917308de06f416a8f8d0e1a11ec7d08fab0102318c1328ac08303165c04b85d50be1000670080971f3e0fdc078814900021d443f584b704223e8a0a8c6e50dce3eb40c28fa0812f3e7c2f680971d4e060421a842b1f5a3e9c0a88e008303025c75386190c2e3e7c7d1858d10220fa43f2873b0c1e170c2df868d0b46027c3008cc8812f186430b85ed0c1e10e404b843308763e8c7d38fad07d206041cc87e30fda380402480390b9631247c685a31b4633243098fa88303129c432809e82a303c4045860f07ee032c7d281811e26013c10e874b107e00042e181510d1a3eac271809e843b03c4019829b0c1e20043aa84670b3e154421f853d1f560fec3ad418187ee03c40198181029223542cf42118b3211bc7c68439086a3a9c7d680f111aa048a102c5d503ef08342cd8f7f137617c20f3c8ed1266252429a8942839712b41ba41c589ee141402b41c389e231a20ddca0117b905ee50484f117cd04d62cc866307c231d2093c111105646da08ec23f01fe16dc8fb8451047502062f992f324b6500c94a930f186a0202082c2970059019602e8065142a03f48b240ff80de1012077cc932386245a056c28b0abd023e9e4845124c1018e145835e8083009c03a403d823a3f5a007c8330b2e0e7a005c435085610e40e1803d1d2e02b400580410b2645bc3c3800f011e38b41318062811f3a5c2c9916f0efe1fb41fd808f01de098c71881810956))))) (q (q (q (ReplayFast.packedGroup 6 0x186430b802b074a17942f585030be613d411e8c9080b300ac215829b010d00ae1d28439085617942f585f3012e043408584050bca17cc69f83a5087210d42f6842b07aa17ac14786170c320a6409a8711246e1e2432d8fc70cfa4bd402c926f27d617fc0e682c1005604ba02cc29b0be617942f586170c32042c91b8d3f05320162086c10b080a0e9421a842b0bd617cc290930f0c6648e2085c5f3086a10ac2f5828f0216485c36085df024d042e1d285eb0be617b421584390bca025c38182991a7e1bdc3be828f086a13a408e810b021a015a097c21706be04a61b58bd4823b17ac2f9842b08720e942f28097051e0da485981270646202c08e4127885642cc1d285eb0be610e42f288fd023b0a642f2829b0be634fc02cc10b00b104362ef88fd016e086c0cf84930486414482484912099042e14786190c2e17942f585f309b2101c202842b087210d41d2861d261e29345a287bb0f1208642ef90ae81ff17ac024850301cb0a3c98f86170c320e32052c027014a10ac03a83fb1ab6116c064cb8516720bf44f8407380e63942052c927127a0bf447240a38d5218fc3c882cf06520c9c29181b5042e1b3c2798abe810f020414c808107f6356c00582d310b6136443f8435010e0cd41af9217042e028c7488e771d023944346844116ca2e0a051c08107f6356c00585990bca0b4c43f84350a3e10e41ea888900e742444779098801710e404080870c1e16641d284350bca028c26c83fb1ab6023c43f86170c320a64147800b00e617cc6db82030f1205b43164073847e08941ea83350be636dc1c6878911120c8c039810b014a42a484884a51f79029644692250d522a1c15c88a880e701cc5e680b70e422304085916312be252c49086cb173d028e11f80810b320e942f284390be6025e30c861701fe10142db828f0b0e08ec2a5915f25ea0322043c5ed010301d4002849f085611442f38783244e006c03288a305c501d60028087077a0fec0408599000a021c1de823f08560ee408e85f3074a01d42148d75228a0094958812d0566006a043c08100ea1c0c37d8709047e0a04436408180ea00142f38435087216640fb8081081e227c4a98087012e30e415182d7059a19640c191ad0d3202946da8a8d0dc20c040ee833d0761025e26c889f081e0d741ac818323d62a42043c6fb0be610142d7911f061a183418b828b1fba0b441ae88890dc20212040c3a50b321c0c21a842b0be606fc40e838711a610a42b7918508960b141ae83592692080c37e4075874a00142f3842b0be6166404081f7010e11440df881d124642cc89d80e10f3a161c0ea81cd057e0b042af807506b24e42043c0050bce02040fb8599010e0fec04b85f300ea11fc5268502812f17cc04b4087800a103c2f3808103ee166421a85f3080a1ce411e8075058a0b443de8b9b190e0eba040c00501ca00142f385f30b324e04215808105b61b743718877246e36dc1fd811c8103020400285e70be616649c082c700e9020600285e7086a10ac2f985990036020489d840f010e0fec072938101450396286823e814717cc03a809790ee36da043c5e7080a08fc39c85b71b720eba040c005039a3d2450e40658f0618c43038fe8800b00f447992270f06006c21a8081026e10ac2cc9173037a11bc10f929100ca001416486ce810310d42cc9173007a04dc215922708ea44ec479403d810210e421a8fc50b3217c40de9173074a10ac2f980871a86207444a812f089a109491c8217012e31d49ae811d05ae0b3401e40978d46187402b910922163c1c746868d01e2258c5424087810e10e421a859908de103c08b889f0306019429f86cf011f0b2416a801a810f10d41ea808705ae0b2c168840f022e227c0c183490a7e08f45ea4087881e045c44f81830692021c16986e103b9021e2078117030614fc21c84350b323f140de842b010e254c52586e10019021e047840e810316642378fc5087210d40408087036a11d41ab8a18810f22bc168807522364f7450c40818b3245cc1d28439086a10ac2f9808100ca227c491812905f5020621a83a5087217cc63a93b7010216648b9842b010e0b3c17d4081822e10c404b40658856166421a8065087211bc2f891730be6020489d842501ca4cac23a4081881e045c1f287e11496254c9db8a8d022a2a42032c4350b3206f48b9842b00ca085c94886fe80cb16642158fc508de10d421c806501024d548b987e10d9e028c9ca810d081e0e1c44a86a30c3a4ada051c599074a23cc228913b03aa073450e823f0146157a086c439086a3f142cc81bd22e610ac9ca810d112a1e541d7410d9496254c047c6a307960fec91c86e104b63db414880cb1ee102062f9804f021e405c207811703060b1c29f86ce80cb10e421a859908de3f140de842b0be6006c047804f030201941fd81270d46148410b87e1256e2b9c347848b1509019600d84350102023c21c818108560b6c086887f1ab606140c780650fc20a6434a821680cb10d402786271e1e443c8798fef21f61a4c2c780650016442a0c7c68d031e2b34243418f85321a5410b83cc830b10ac6ad88f914c210ac6ad8bcd1d7a0cd420284d905321a540f791930d562daa086c01b086a020421585f3009e233c9aa840f022e227c0c1853f0fc2292c4a98519025a470c11f810d04760a2c67841818b32) (ReplayFast.packedGroup 6 0xfc97240b58e2e01d45ba86650f52114c5b840a5934e0d9c4d886a9007e26cc0528097016a061c18185f70e3e2d1c1218147268a1ae45bb922b0f9a1f243d388730d6619941128ce916e902d65bd8bb915ee06e45ac40a5939a27940dc89c0812f2c6404d8b2c812301d45bd407f936608ac01f828d00fe11541a8880a80ff26cc1468203227208ac03f82af1016041c11b82f50ec21c2401f80750d360f6a03fc03f00ea4e441ed4075814a0c0c04b80a5136601d46b0830313c21994157813f0122269c0fd829b13ca27b44d880dd00fe41d44f4841b0a2902964d98075055e04fc6b084f7012202d414d8afd1362037483a85e1083216c45da8891177901d604889a7136601d41818b59014a02d601f8190814b0a6c57e80a5176a4af455a40a581ba260c3a987090df61c0c06c885310ea2e745de915f14aa0a843cb4075812207ec4f389c1012e0a6c03a89ed13d203643a98b54812f00fc3084091851a22b4232828f25c901fe13783450bee1c8c18183612242213c3ea87d70d1a20d442a86d70d5614ac06889e280eb0c0c14d89e5051a269c9af89b080e7165c01586e7053a4d5415240498092469400a404980921002032c025093101460138074802b00541fe8049804e00ac03a40158dce00ac2f380490d3a04dc21593950f062d7c16c8065002a08fc962827711d5012637385f30bce1b6401586df017e0124039805102a61e244d981c480e700ac2c088f280a317cc0158da528160c32024c02b01da36949f3402b805600fe0248051053600fc03980570be6179469f92a905320bc41ed404980e601442f685eb007e0a6c2f985e51a7e186430b80491ab6114c1388419085610cc21781db0f4621944208393175a2ab45d3894103f214bc242904d04ca3c1a039c03f0be6179469f8bb080a3012402883f507ba0fcc73c405180924bbc01fc0a5009200fc2f285ed0bd6136414d85f300fe0a6430b86190a2602d421e8051150e1c4435480b90eb60f6c04b8091066606dc42b86bd0d8218fc1198073173102e622981db08ea36040888112812300fc2f585e500921a7414c80510e221aa414d8a870bda1d6c04b8091118a14cc0f140b58bda012414d842f0a86356c46289050eb622441ed407f80fe012401f869d0bda0a6c05a852b085e356c3ae89050eb60d2414c83db03de490c3548710816b185c01f843d0812012434e85ed053617cc14c81cf0a0e19fc397887f0e1a18fc46885130d52168c02280b90832317c0f380b51e1a03d477c40b98eba1d6c1ed81ef066502d60e780f3060e02bc18c407f8bca17ac028403f8bd64f9430b8619007e152c3c1801a80a317cc33b403f9992186414c842b0bd64f9421a8137007e01449cb403f8bda0a6c024842b1ab6025c21a85e50bd608fc00d85b50d5200fc31f82e30c5a0c7c4cc807e814b00ac3d640a38136021a04bc0970eb5024614d83c30eb501260158091244601240489223038d024604882ac812f147448240918bd60392047c0b512e501ce28987030dee1c0419a802b0bda17ac14d85f300e60d7c8a781b710fe012454382250b6e08cc34e89b318be247c4c989d3060e0ed421d8507015e1bca039c29b00e600ac43f808f002a007485685ff00924f2434e80910146021a048c7030dee06a42838219010e12d4494408f90fe01cc38186f700560a6c048808f014a06a42838219096a025a052c87f0536028e38186f70a0e08641c98097925211840b3408f805601cc048808f10fe1c042f5829b0be61b042a1843d0832222411988c31211024643f8086811f17cc06281a1032e0124035802e810f141c25140738092007c01280170e022e840398577012101ce00f8025002e1c045d0802b0092332443f85b70d3a26cc3808507004a005c2f98d9d017100ae0158073010e16dc024408780561002039c02b0bca17ac2f9912b080e03fc20040598de2218a015c5e50be600ac69f83fb10fe17ac7bf872f0cfe016421c842b07aa183c30b860122564e742d1823d00e6021c0478eab03d6374a047c5c31086200c04785671c09023e07881eb1af1021e77890c11cc2032c85e4073853617cc2f285eb00563dfc69f83fb0e5e21fc30b8601273a08f489587110bda10ac6ad84d91b76016421c843500e606d400d808705322a1c1b582af0145021e14d8609052609fc13c80e316860ca40f24073853617b401585e50be634fc6dd85eb1efe10ac1fd8d5b023e10e443f82cf00b210d41d2847b23760a64043925b0e221aa489581a71f3201ca043c4d9024a121c2b58345091a02941ca4073853617cc2f2802b150e17b42158d3f07f6356c43f863f087210d41ea808700e6223424b8b91068a14b4206408789b20e5c052808706e612c2043cb9109e5016602c887f00550166169808e805700ac14c805880570e9421a85ed08560a6c30b8619026a1614664802b07f6025c043823d258216542dc4097886a10ac90b828f248e00ac1fd86170c32161466483a508720a6c2f99225154236dc38084790bfa069c11e802f0ce6002c88d4087810e324202cc02b07f610d42f6842b051e042c10b8059012e0dac9238e5f219e42fc85d87f1205d042e2f6828f0c32185c01583fb074a10e421a842b0bca17ac2f98db70f12042c19184cb0d5e0d44363410b836a447451a86af22ed025e02c85ed026a)) (q (ReplayFast.packedGroup 6 0x48c702823d1c322c5c58a82d70ed103d609180f51c0901f60918e0500fa03d6065805e80fb038c71a805b1c8a048c702823d1c320b9c2d5807d03ba166c081860f0be6395c59e858d0ed203d458b839d0cfe20cc3f187af0f5616b41558add1cb2186c72d84d719c501f607181231c0a016c11e82d7162e0f5403e8b3c81c7048c70282cb0246381472280e3059a398c065805b03ba395c59e87690395038e02f8e570ed22cf402d812f00be395c0918e0506c6038a097c05b02463814722868d059a398a091c123025e036c02f4123824604be72b8b3d0491048e714805b00be03ac03c884b1ba5038e11e8e18811b141c4ea4083a40628c202bcbbd010627a201fc08d007e00a44f284f100ae472407189bb1775038e04689e501c6048c52980290e36333c6cf834102621e92091d3b7007d038e046802913ca13c402b803f038614e44228bba811b00a44f284f101c6294c091808d16f1048e01f873102462eec32e8d64824700fc39889e50052038c52981210a7607d438a88270ed615e45ab834b049a2514559834902fd038e01f93b70052026c5dd853913ca13c401f8b79197e2d9419d813916ad02368f580ce807f2ee40718b790e460234529802913ca00fc604812109be06ac0428baf02622cac6b0915f16ae1dc416382cf06720de40279073094e41fa071c0e3011a294c5dc802913ca04841808b2b110a2d5c0ad91e1067a033a046cbb900522794604808d17761914071803f06022cac4428ab318462d5a071c9e518121c3a046c09b0e1d020611f8081031a4d9491081b305360a5c071828d004e49849e49223055e0234389827d0a0e3ac472e89b100ad038e9b29221036602042db8297031a353c909836b051a1e2c6d685f3004e4f245b388b90246220c2ea858721de04bc0718db30132223a091d3c91b1234544928423133102060138080806b0a6c0678035193e0bf454e408182464d9491081b3053603ac2f9808127a6049c47592d102aa1e643a6412796ce4f9a040d365244206cc0758081231609c410080cd024d020614d88eb01024b42091c12326ca48840d9829b0be636b49c3802711d64b4409a808181020d241a1863d0b020552040c0eb204244cc040413585364b449e9878b2426353c0aa82a1055218f489987970da1049e810829509b5048e093812326ca48840d9829b01d6036c2cb869d052e04d406c8d770d462bc419884d927ce2dcc47592d123d6225a09ac075204212ec13e4127a6ca48840d9859d024d04be32f812791d20b8a092cf890a9a3ed2091c3a3080104769de850681ab39b47b390632022052406a41158e6620f201ac4591505004614b829b0b3600448b985f10baa22e4013863d022a00d438e8154822b0a6c2cd801122e617c42ea88b926aa009c168833520a62dbc06e852b086a18f434e835106ae05540fd924324824b1a008c2970b36083408a82970dc61b742cd8027041a0b146d287b527ce22e4267865b0baa18d400891bb019a071208ac6e30dba009c14d85e71b4a21a43c487fd00f6071201ac29b0b3645cc2f885d51172009c4f692d103d223ac06d8335042a00d40aa9221015609b2080c1010227009c3cc410d821a0a6c22c802902f647aa086c29b0411042e3828459019229044bf811514b10406080829b041a2d9c10288b882030404083c027019904069b2829b004e08f41798ce9120601d416582c509ee14141c8827d1cb903fe11e813b161d03ce91093650365039614d80db0b3646bc5cb40e386be0dac59e40dd83fa030c91d922103a103660bb938c81ab040c10740d1a7be4fa2066c29b02b9032e0138782817f17cc654910d264502e657a88c881634f146e040958bc623b2040c29700e901f62d093e480b700e40158081167a42d402d82491f99016e01c805f047a2cf473090b520fa00e402d8ef1000607740a480b10876433a02dd00d00b641f4078854d22d215642c8874721a61ebc05c822880bf00ac04040398072017c7788079804e04da02fc03900be01e406d903080f300e403e81dd20fa3984075823d201a01e43a58755024610d4867407d80fa02ac9109365012a40c483e922126ca08f4165828d201a417c179832b05ce26bc4c6824313410256165828d0366095a03ec03920fa1684730814903ba009c9f24039a16a03ac04a900d1cc22cf44be8fcd201a016c01c83eb01d641f4655807d0ab216443a390d30f5e4a9405cc2e7059a417a04ace61017e430401380cb216a0fac06d90310b9e025452d80b8819710fc22093c9217902fe85a823d17823f347309031071210cc77840b9847a3f3202fcfcd1cc202ac015842b2182022c04080f101b61a4402f40b589da04040ec40a5866a0dac2a9891d0c722a2a04bc5f3230a489446f40918056166c9c2407580fe26cc4d389b1007e17dc04880b5268a026c052809700ea0b944e68a3f03d22d1c121815b01720a8418987cb0f9a204c3d3827324a608943bb8ce909822dd205cc24322be04fc5ba813301722dc405f80cd126603649f3922307a216cc17a40bf86ce190a05cc36701aa26fc3d38778814b02d49a280a500fe26cc15785b106a6096205ac03f00fe26c404889a7014a26cc0a38075139a2d1c8b88511147d029603f89b30e021aa438189a7014a358415786bb03360bdc17a934503b6089405a8090807f) (q (ReplayFast.packedGroup 6 0x4471416d800223d20b3c5f309ad057e000849a82bb000454241558002087a0a9c5f303d905462f9932a829f00048a240038002000a0a3c001143904fe000822c8273000450c41378be6102a09ac001149504c60008a86825f000461e412780022a42092c5f30995048e2f991e4822f17cc65b41138be63f82086c0011519042e2f98a4c820f000430241038002232a080c5f3120103de00088de81eb000408b40f38002060a075c0010f6503a6000840e81cb17cc8f140dd8be61e2206dc00127c50366000888c81af00045ed40d18002227a066c5f30bb9032e2f98fda819317cc9ef40c78be63f22061c5f31a91030600088f2817f00044a940bb8be61ada05cc5f31c1d02d600080c68167000407440ab80020a7a052c00104050276000890e8127000447f4089800224c2041c5f30b0d0206000891880fb00044aa40798002253203ac001129d017600088e480b700044a04055800224ca027c0011291012e00088f0807300044af40378002257201ac00112b100be0008936805b0004495402780022582011c0011271006e00088f6803300044b64011800225ba004c00111f5001e4b380018be60024000801b0022001c00c87090069001e910801100321c24380828d052e001c91d88b90bc221a49534011803200040048297004619ec14680070022140c0164023853609a200ccaf5052e001c17b82af003207f43da835e8033214c57a82f70562323400382c7052e00240088001005e462c03a88c30105002601385f3052e002400087990012001c008804a8013001c00886711162214c98e8af504661e2c00481fd01864c8c91080d705620b1c16481af005e1a8c06e8178801322c457a8007052e353c909835e800f001c05f812b1951001e013801900120a5c000829b242601d4011827d240a202c1578d610cf208c411e8007050d008e000829700120064909807500fa0fdc01c401980120a5c0008027019a197406c4009806e008c00480190be6012e146823f263e049a01bc0230012006400082970be62d9c0808035886622e2011c0090002006e14b8106801300640048001052e17cc14d80271f8a2bd43588b3d00ea19c45b3878b10a622e4158841d08662c3c04040198012006403e800100b60fdc00d8023047a020406080bb0de9008e2f980b880370a5c013807480330a5c089800080130a5c000836b0032006c00490cb1015006e14b836b0002006c01180a50e1222e43f9828d055e17841964023852e154c32484fb06020c0c00c83ab053635fc1b592db0be61c0438186bf0d861b1445c8b870812155c4148825102620642608aa30046161c1118081013a03047b28638804716dc1e2880b163d006e0008019052e0dac2f9801b0e021bdc361919d03be1a7a00dc29706d6000400c801b11722bac19884332441006e2f98703088e180c3058c8f18860adc9f44019852e0dac2f9801927ce09c438487031a02029464793868033006414b829b08020aa200cc29706d6006498893e704e210b4381877a80330a5c14d80270551002601a810b0692043406440018002032c0008009004e008c01b804b086a10ac00c922126ca0a6c9cb804f074e102c00d8925059236040538af11171012e00c80b524424d9414d8c630b3210d4215840b244e249400d4037804e12f2011c0270002012c01193630751008e00080270012008c10980bb00960a5c05a92451c1e075c94e87488047012c922888705bd002600080790101000614b92b50012015400080e501b6009c0118fb51c8e408c59a80370866420c053843f27ae45ea011c00900aa000421d80e501b6009c07592b30492380c7c78fc11f7a10cc1d085911f721f8c65587ed00463e22004d2b50536009c01f8009000202ac146805d08664c44475815513da17d40f987db109e1f5c3cd824904d6391c84087f121050156004800101ca009c14d863f0be608fc1468055011210cc37393110186055431e84eb25a1022695a85f301ca08fc146805500ba22640759073190a01f2004c0e501b603ac2f992b5047e0a34004805500ba09248458e4720460984675908080bb03940758fb51c063efc4c38fb680ab165c01393c924c216dc31880d08013000407292b501ee0a3411f8027053603ac44080091f6a380c63b805d1f6e4c8c930818d055e09f2004c0e5256a036c004911104c240aa004c0e5066a4ad421d80db004e0a6c12489d320461b341308ab7171623aa000c0e500020cd40404001851a0394022922126ca036c013829b01d64ad401f800102ea03d42b492a102a205544f685f503e6213c05a84b70b1a12cc11f87eb18ee34749e48759001202cc76d4001a5b60a3407280db004e0a6c075803f00021dd454d809314ee17dc4278309029d000606d80e501e64a8412480e51d52036c950800102a20a349109365053603ac1a9857326aa01cc7e0859118ee049402a823b24664a9a000c0e5008a036c075835f0d921b9c17782491f823ef47548f8f094e022451d838f18c21884163800081e73e5c4ed40e5804e0a6c0758011052e08f495a803f0206488407980e504fa3fe402d907300fa16346554103852e166c10a8027053602ac2198da5117223ac0aa89ed03e61c9c0618bc904d900be2e28653005d03d691d84a881c74b0c32640b5816a057a03ec0f5167a395c02d807d01c6) (ReplayFast.packedGroup 6 0x4d547e2883301923482021c6b9007600ac9bd8040807717bc32c8167009100c600a8009005600c401c803b0086013420c9219087a02ac1ab810700a2166c21085f080a3002400a803924324a4c0408f00809b00ac9aa91f707a608fc009801d00da01a4048881f0169010e0048015006200e4200403b80720ff4015803b21f206f201dc03921f200ac9aa91730be2175420f843d252203dc1e9403980563f142158599037a3482018c01500561ae437183590156486401884050cb601448c640318dce179c2f78017900e140a00ac0090056005c01880151f8a4d5401c80090e620e140e480cd1ab100e6004801700620054282802b1f8a002463a80391a421c0437b8703119a0e1417081c90a4500e60158fc5001210ac20c83e700c2225a00ac6b90bde1cb40c986eb0a0e19640b380148063005c1ac800900563f1401885d30baa3482018c02b001217c42cd823f24460cdc0da40178056005c018803900563d842cd8251083e17c2018c02b015600c40158038802f00ac00b8039847e051c911816d0359005e0048017005602ac018c03108320302018c13d1b1e1e7c0e981d502d60c3c038401780563f149aa80171ec2166c09c85f103aa175409b4017805602ac11f8311029e4dfc5cc88330192148466d925b05b100365078fe68013017400485430a8200ac067800d08ca04ba006c54300120eec0f78ac10056033c2a0852b0e4a155c232882701264d4404e40098a8610ec21a842f0a8214ac0158fc526aa00c407e8025003e01cc24091bd0a36005c7b0859b195a45cc2f88287047a03fc2e3804d034a0cd41af838106fe0dc414584dd0a1e00e433e80b3020a10fc0048043007603543a7800d00c638dc73783b71c35018e0788149030900360068f3b076e3c9201dd08d2116391c04290831db241647fd86410c8e00ec1c5808b0416452a021c043010a2e4c25680d31caa1534803404380c601f4021800d1bf60edc6f54043808612b41b18e9480fb379c2568e2280c7018c22280f1030a05247938f2b0116104c3fc881080c7366c031809f095a3cf2031c2e704961f04182404d8056166c8b99355086a10bc0078407037d005e2a0802b1f8a00c403991bd0902007c012801726aa0b7c63a823f26ba0b64031823a80630134018854100563f148db9355085e14a408088330b3601f2026c04d006215040158fc5236e10d40e981d502de022403e8597080e025604a80c0811300ac9aa859b00e20254666404d806215042a1802b1f8a071c8db9355086a10bc2818501001e2bc41ea8d770a5211240e481d502de30d4200807d21b2205c2cd813901ae0e1408282c5113a2f3c5f08f291b36064400683b71e7500c62a0802b1f8a46dc9aa8543086a10bc8e180310a06140400784011aee2bc422483d2806315040159355086a10bc018840719aa06fa018c543086a04b41f3854100563f140e38bf3186a0134018811f236e10ec63a861d03723ac41248335058e3fac5698629007244f203ec073085e48c42a0802b1f8a150c21a82df05c60b0c19a835f070200e4040817300f90206015935501c6140a039c42f246215040159355002e009400f81130246165c2cd87011aee2e844ec833500e6150421a802b0a0600e403ecc7b02b901ce2a0802b26aa10bc00f80170226165c09192310b3600943808ba113b20cd46bb8703186a10ec21a811f0c3a140c01c81b902ba02fc56992bf07aa0922031c54100ba150c031405d8a8200ac7e28543085e05c40e3923128020d2c15a91bd023201cc7b082de801315040dd80af0a8610bc29581030e4a11642ab8825104e1e843b584650012017403e81212432062404081c102b617dc13a80890482071c08c9230815f150c295802b13fa00a40678133005627f42a1842f0a56055c05780eb16ca50041a5802282af00ac4fe8543085e14ac0818b6514da291c0ab8a38815f07bc015802913fa02bc3b588271a7502be05781ef005600a44fe842f0a56348c0bf89c716ca50041a589d68267040c0158a7114122fb40088461026600fc56c80af1ade03d43b6876b0296204c41383ab17d6155a01cc5430a5600ac3908a2b020600b40e581cf17ce119401c41cf8056073c2328009144a01720e7ca71144a28220e5c02b16da1194044402d8aae209c42a881b0daa191401484650059071e3628171236e069c2924115851608ac08a41c381ae18ba0ceca7f13ba229c5c082492071013e232804e814b0dfc0ce80a4837f4afc06041b99dee40dc7e941b78056438c06041b5805603020d9ceb102a906be01581cd01ce46e405541ad88a603020d5d2af0181069e2178cc6834b12048de82dc834300ac0a7419f8de621c492e419ba1ce2b6c887868f2211029e99280a7032f44ec21283c702a206b202fc05f080d003e015800e82f700ac074814b82f6052c2d2402f88ca00ba076c03f08ca016a04ac02b0be245cc942401b88c2006a025c02b0caa1b640b380ec806b012c01c802f0a6a00d2000c0010129017e000805e807b000401e406580020192005c0010015025e0008096800b000400240738be601ca0c8c0010dc1063e00081be81df17cc077418d800206420b9c00102e5052e2f9814a830f17cc11a4185800215d20c1c001098d06062f9830c82f700044694179800211720bbc00107f103b600080ec82eb)))) (q (q (ReplayFast.packedGroup 6 0x1b8c39585e7000e17bc085802b001a02ac00a822f04fe00c45c586fb00560034055827f000e179c2f7810b0e5608bc01884530106186c37182791a02005416d810f27ca1a040a286c9008a00cc5b48163006e27741eb839b14fe26cc1f885bb216e3e745094037816e05f405440338bce17bc015800d015608bc04186e304f234049f2872b000e042c00a8681028a04ac2838767006500c62838dc8803b005c37185e7000e17bc085802b001a02ac00a801d047a08bc6dc82da803b008400b81110bde4f9437186fb000e179c006802b0156051411f822100060b2c5e3803108ee00dc00e893b134500de015800d015608843718145029a03ea019c0b7007205f485c4031810645dc80a89ab0792032c8d58d8e8043005c37185e7000e17bc085802b001a02ac00a868105ba0b8c110823d004200c4437863b13560f2443c40318bce001c2f7810b0056003405580150dc61a04171872b0f0605144d280b7010d00862f380070bde042c015800d01560054012811b023a039200bc02b001a02ac2f385ef000e03740a2810b002a1bac006835d25b60cd401580ab0c1617bc2f380070216005440380bf01d2049c079872122421f744168978802b1b7c36c88050301003600a83592372073401581930e5a17bc0a28007062e01049f980c080130ee40a54007800e00ac00b800d0b3645cc2f893550baa00840048357276e00c421c8435264a22bc0204031802e00241ab93b7001a00ac003859b22e64d542f885d5004200cc992800f00810026006802b000e166c8b993550be217540108009006200d601580048067003401580070b3645cc9aa85f10baa0084018c40726490026006802b000e166c8b993550be21754010822100124c9415e83fb016a1f0a010c021000e00ac01e8400804300ac060800d000e00ac2cd85f10baa45cc22640138ece009a006c00700563f1400b8007001200ac23e800d0026140c9db81050a920084017c00f05c62694215800a8043001c009800f0a0635dc00b93b715e2470c00b828b0385004e009800d001211f4003802b007a1a8c00b8007001200ac01085490726009e00f8028804300ac1ab8040803f1a8c10b819b08ca00da009c007001a005c2cb8663183208fc1458934801b002423e8017000e00342cb86630e624edc2a4801f030e467460c85d5047e0a2c4e5801301ee4e5a00fc007001d003628080070056001401084f7000e005c004802b003e0d5c0ff824703e20b6c17186fb021e00343b38c17021210ec0ca823f0e7a01ac133847301a1003600b8357048e1bec0f881ff000e00240158c1f004e00340ca823f00d611cc06040278162036465a8077262a39a200fc549042e007a010c017000e002401593b7020a15243b340178056005c055401f8726003200bc007001200ac00b802f1ec2166c1878fc526aa45cc2f892af0272010c110823d0baa03f401387830d3a007c010402f8056005c0608acf255d005e0038017006200bc0158017047a04fc13c827f000e3f14004847d07aa054c22885890b32165c2048433083a10bc0a88217033a001c004802b0052119401a402f8056005c13f80071f8a002423e803302a611442cc859721f210cc21789a509b200a4017862308ca03645b24033802e001c018c02b007a343200bc017047d007e6be80c301de019200bc0170056007c0038fc5079e4d541ea80091ec2166c1108205004e04e402180fd00420b4416580c301de085c0944021800e00ac9aa859b1ec23f1409c918301be002423e890d058a169c06d8549042e0dac72f8eef201641ec66b81dd0066052446c820703c1007e003802b1f8a005c1e7859710661c3423790e3000e00ac9aa803d2319005e003802b0e66007c00b8fc526aa165c34c846f106e19f4115813b157a010c50d401f8056007c91181aa803f001c01587331f8a4d5411f8f61119a010c09d867c802f005c015800726aa3f14399801f1a1a053c2cc87d0803f005c015800726aa3f143998031003e30d4024813b004101260158fc5047e010e015859b044235f409c401f802e00ac00393551f8a007c06f4031800e08fc013c02b26aa3d842cd8221036217c40b48252804319f441b801f8b32140c8c640178056001c7e280e702a6166c11f80e70c16001c0158fc502a6166c2b68021255e00240a7811500821b1c19283510c5a029438340078bde001c00f86e70bce005a003c01f0dba1b8c003802b06b20d4c05580e70c16009c22982bb10e9009e01580ab0c16039c89d842b080d007e003802b004e063c0208007035e00ac0138503031e2e2c0a28c39116e17bc2299223047e088401880430aee0c5c1e8872d003a007c42980ab178e30d463681c5136605d41f64043800e06bc0a2802b004e140c0c78c3900622e2c03081c5013600ee1f380399756060c0cf4031885644ea013c5ef0bce012c4034007800e00ac2f385ef105e005402080c0802b00ac419803a800f00ac19a835906ba064c96d8015019e049c004802b0e5244843ee882d0ede00e401880bf000e009c27284b8807300ac07940318316116c5e5401586b200ac093833506ba064c90687dd105a0024015845901e602fc232807900ea14c439f4009801200ac00a8031008600e4024804d0baa10642f88d0d0aa901360158fc51a4235dc02040498012005401880430056) (ReplayFast.packedGroup 5 0xc0158fc526aa08fc7b0859b04421e0c2f8802109a61be400b801311ae12d400f843b0075007e01580290016000c9f0801e8027000c01585f10baa06f400583850026072425a81a70a4e009a00bc0170155004e001802b0be217540de935500160e140e480ef0a4e004a010c00b0006001c01584cd106e1ccc1c0834e801b1a8c003866f0006165c32b86a50e620034398802b08de4d5411f80d7002f0be409c400d80de4f242db81a104760324228400b8006001c015935500160d440b28d61172e16642cb859b001a01040af8087047e0f9c4d981ff01590036005802b00060d440b28b970b36165c9db8d7701560c449d1400b8056002c0558357048e1bdc37c93b703fe000c7e2800727f60034219843b018a02f404b81610172120c0af84d2801b000c0158fc5001602ac9db93fb06ae091c37c81ff000e057c0068161223a22ac676400d8056002c055835700063f149db93fb02be010412386fb0df2491c003842f0a8634c4006859b044217c409281972732134a006c00327f600ac02080071732023416d400b8516002c2a1843b086a10bc001802b1f8a001c0068823002e3d842cd8138802f44e401593551f8a2e642cb800f0cc645cc2f8866f09a2101c053400d800e00ac89c800b085e114421a80031f8a068c0d4800d002e09ec14e889305bd005e0058435085e11440d4800d0876001c00b80530249005e00581a9086a10bc228800d14360662006c02b0006001c7b0859b047a08841629173121a030420084c3080d002e001802b1f8a001c00680170016166c8b9828b0272010c11e8221039a030c23a816108720b4c16284070796328c486400b8006005c005801d80560014203400b800600ac003801d0be217548b984fd001e057c1ab8733227220dc1f784c50042002c45a802e8043000c0bd401d8b2e001c1e593a5000600ac020833506ae04c489c80bf024e03d4086807b026a0ccc0bb8058802f000c00681b704fe0a040158007006a00542cb859b03e206d422983c702c6031c0a88d4122720b7c66d89a501da00ac0bc92b4802b000c0158094801b00ac237859904bd000e003802b0bce17bc085800d015600540018703017635dc1178969014600ac0018703000e003435d85e70bde1a0408580ab002a1b744ec80bb045e25a42ed82210d7205141d480fb00ca2f1a001c5e7000e17bc085802b001a02ac00a80170e561b8c0208021002e179c00385ef021600ac00680ab002a0074001808319fe0b2c018823e8007005c39580070bce17bc085801d24ca00849f286fb005600340558145045e176c1e4823f0442000c08b843d13d6268c0128bc68063)) (q (ReplayFast.packedGroup 3 0x552006c01300be00340ed80148027017c003800d000600ac9aa8143028216642cd8d1526c608fc1f388a513650036001801d0016000c003800d278e254426a8709036a114c03380e1047e004c06d8783085e0242009c44d036900360018007001a004c2cb815880270034005800300264f2411e80170b320f9c00f931f0142286c145921900fe347c047401f800600ac01f855d001602640038d6112f62ec402b818d020600b200bc23d0b6e4f240378003000e00ac2379173002e02ac11d8713071a0e0c1c082e3008e06ca00bc003005617c48b9800714360a2c68f8733106e13343b3801e8027001c674800d0016) (q (ReplayFast.packedGroup 2 0x43409a8d5c8003000c0158005001a001c00080130006003c6c284d9001600ac00a845f08c200a400891eb0c8a008c07c8018802b117c00d4001801600ac0008013000600ac01f804f0692002c04c800d001e1364003846503de2d9440d805b00aa191407c818c8027004c00180070056002406840138056) (ReplayFast.packedGroup 1 0x3000e00ac0008009000200340018007001e00ac27e8041066a002c05f80f501e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33587 : (runProg 6 (evenMask 217) (s33587,get4 s33587 0) p33587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h76 h84 h86 h88 h90 h92 h102 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7338 u92 92),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),(R Z5046 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5960 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6751 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z166 u20 20),(R Z3975 u76 76),(R Z7643 u92 92),(R Z166 u20 20)⟩,⟨(R u88 Z1162 88),(R Z5342 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,(R Z6859 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R Z4788 u86 86),Z7836,(R u1 Z411 1)⟩,⟨Z1404,(R Z5489 u106 106),Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6306,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),Z7022,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R (R Z4914 u76 76) u106 106),Z689,Z689⟩,⟨(R u88 Z1647 88),Z5729,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),Z6566,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7166,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7423 u92 92),(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z904 84) 90),Z5091,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u102 Z1906 102),(R Z5998 u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2921 49),(R Z6775 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4341 u106 106),(R Z7677 u92 92),(R u65 Z233 65)⟩,⟨Z1235,(R Z5367 u86 86),Z1235,Z1235⟩,⟨Z2150,Z6166,Z2150,Z2150⟩,⟨(R Z3120 u92 92),Z6896,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z472,(R Z4831 u106 106),Z472,Z472⟩,⟨Z1481,Z5603,Z1481,Z1481⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7056 u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z711,(R Z4953 u76 76),Z711,Z711⟩,⟨(R Z1737 u38 38),Z5766,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2577 113),Z6628,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3536,Z7216,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,Z7463,(R u1 Z43 1)⟩,⟨Z1023,Z5140,Z1023,Z1023⟩,⟨(R u40 Z1978 40),Z6038,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2971,(R Z6814 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z286 102),(R Z4652 u106 106),(R Z7709 u116 116),(R u102 Z286 102)⟩,⟨Z1280,(R (R Z5397 u86 86) u106 106),Z1280,Z1280⟩,⟨(R Z2214 u47 47),Z6210,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4861 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R Z5636 u106 106),Z1510,Z1510⟩,⟨(R u102 Z2382 102),(R Z6460 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3325,(R Z7107 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4992 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1800,(R Z5818 u106 106),Z1800,Z1800⟩,⟨(R Z2671 u20 20),(R Z6692 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3581,(R Z7237 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,Z7587,(R u1 Z101 1)⟩,⟨Z1081,Z5170,Z1081,Z1081⟩,⟨(R u48 (R u40 Z2048 40) 48),Z6080,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u90 Z3009 90),(R (R Z6836 u68 68) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4748 u76 76),Z7759,(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),(R Z5436 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2246,Z6252,Z2246,Z2246⟩,⟨(R u118 Z3217 118),(R Z6977 u92 92),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z645 79),Z4891,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6512,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z7131,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z754 79),(R Z5015 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1825 40),(R Z5845 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2745 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,Z7278,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,Z7343,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5968 u68 68),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6755 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4084 u76 76),(R Z7648 u92 92),(R u1 Z200 1)⟩,⟨Z1181,(R Z5349 u86 86),Z1181,Z1181⟩,⟨Z2138,Z6128,Z2138,Z2138⟩,⟨Z3084,(R (R Z6871 u68 68) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u1 Z426 1),(R Z4794 u86 86),(R Z7843 u116 116),(R u1 Z426 1)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5494,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2295,Z6314,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7028 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4920 u76 76),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,Z6584,Z2541,Z2541⟩,⟨Z3496,(R Z7176 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7430 u92 92),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),Z5116,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1955 102),(R Z6010 u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2932 49),(R Z6782 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4460,(R (R Z7682 u92 92) u116 116),Z244⟩,⟨(R Z1257 u26 26),(R Z5372 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2154,Z6176,Z2154,Z2154⟩,⟨Z3124,(R Z6905 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z491 90),Z4838,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1492,(R Z5610 u106 106),Z1492,Z1492⟩,⟨Z2347,Z6430,Z2347,Z2347⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7062,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z716,(R (R Z4959 u76 76) u106 106),Z716,Z716⟩,⟨(R Z1762 u106 106),(R Z5771 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2597 49),Z6660,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,Z7221,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7474,(R u65 Z67 65)⟩,⟨Z1032,Z5146,Z1032,Z1032⟩,⟨Z2016,Z6052,Z2016,Z2016⟩,⟨Z2986,(R (R Z6820 u68 68) u92 92),Z2986,Z2986⟩⟩,⟨⟨Z300,(R Z4668 u106 106),Z7723,Z300⟩,⟨(R u90 Z1321 90),(R (R Z5402 u86 86) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2223,Z6218,Z2223,Z2223⟩,⟨Z3177,Z6940,Z3177,Z3177⟩⟩,⟨⟨Z579,Z4867,Z579,Z579⟩,⟨Z1520,Z5655,Z1520,Z1520⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6474 u92 92),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3352,(R Z7112 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z5000 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1811,Z5827,Z1811,Z1811⟩,⟨(R u49 Z2712 49),(R Z6708 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3591,Z7243,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7611,(R u65 Z127 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5177 u106 106),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2083,Z6088,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6843 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4756,Z7765,Z349⟩,⟨Z1344,(R Z5447 u106 106),Z1344,Z1344⟩,⟨Z2251,Z6260,Z2251,Z2251⟩,⟨(R u118 Z3223 118),Z6982,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4896,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5700,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6524 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7136,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z759 15),(R Z5020 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1830 40),(R Z5852 u106 106),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u118 Z2790 118),(R Z6733 u68 68),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3639,(R Z7284 u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7359 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5078 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5982 u68 68) u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2865 40),(R Z6760 u68 68),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4116 u76 76),(R Z7656 u92 92),(R u1 Z211 1)⟩,⟨(R u88 Z1216 88),(R Z5353 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2142,Z6140,Z2142,Z2142⟩,⟨Z3089,(R (R Z6878 u68 68) u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z441 65),Z4800,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R Z5591 u106 106),Z1465,Z1465⟩,⟨Z2303,Z6330,Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R Z7035 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,(R (R Z4941 u76 76) u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3503,Z7192,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3764,(R Z7441 u116 116),Z35⟩,⟨(R u84 Z951 84),Z5125,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1959 102),(R Z6016 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2947 113),(R Z6789 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z268,Z4560,Z7692,Z268⟩,⟨(R u90 Z1264 90),(R Z5377 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2162,Z6190,Z2162,Z2162⟩,⟨(R u63 Z3139 63),Z6912,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4848,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1497,(R Z5625 u106 106),Z1497,Z1497⟩,⟨(R u48 Z2352 48),(R Z6440 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3297 127),Z7071,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R Z4980 u76 76),Z720,Z720⟩,⟨Z1785,Z5777,Z1785,Z1785⟩,⟨(R u113 Z2633 113),Z6672,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,Z7226,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,Z7482,(R u65 Z71 65)⟩,⟨Z1063,Z5152,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6060,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2990 u26 26),(R (R Z6825 u68 68) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4738 u76 76),Z7729,(R u15 Z315 15)⟩,⟨(R u90 Z1331 90),(R Z5409 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2236,Z6230,Z2236,Z2236⟩,⟨(R Z3199 u54 54),Z6945,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z585,Z4880,Z585,Z585⟩,⟨(R u90 Z1532 90),Z5662,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z6482 u92 92) u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3359,(R Z7117 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5005 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z5835,Z1815,Z1815⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6719 u68 68) u92 92),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3596,Z7251,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3879,(R Z7631 u116 116),(R Z139 u68 68)⟩,⟨Z1141,Z5191,Z1141,Z1141⟩,⟨Z2104,Z6098,Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z6848 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4761 u106 106),Z7790,(R u40 Z366 40)⟩,⟨Z1387,Z5465,Z1387,Z1387⟩,⟨(R u48 Z2255 48),Z6276,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3237 63),(R Z6989 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4903,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5709,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z7148,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z5035 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z5872,Z1834,Z1834⟩,⟨(R u118 (R Z2801 u86 86) 118),(R Z6738 u68 68),(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩,⟨Z3645,(R Z7291 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7387,(R u65 Z22 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5083 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 Z1899 102),(R Z5990 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6768 u68 68),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4263 u86 86),(R Z7663 u92 92),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5362 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2146,Z6152,Z2146,Z2146⟩,⟨Z3100,Z6885,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z450 65),Z4812,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z5598,Z1471,Z1471⟩,⟨(R Z2319 u47 47),(R Z6340 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3266 63),Z7047,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z707,(R (R Z4946 u76 76) u86 86),Z707,Z707⟩,⟨(R Z1733 u38 38),(R Z5761 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6612,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3527,Z7198,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7449,(R u1 Z39 1)⟩,⟨Z962,Z5135,Z962,Z962⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z6028 u68 68),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u113 Z2956 113),(R Z6809 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z4580,Z7697,Z275⟩,⟨(R u90 Z1271 90),(R (R Z5390 u86 86) u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨(R u127 Z3153 127),Z6919,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4856,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5631,Z1503,Z1503⟩,⟨(R u48 Z2360 48),(R Z6450 u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,Z7096,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z726 15),(R Z4986 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1796,Z5786,Z1796,Z1796⟩,⟨(R Z2645 u116 116),(R Z6680 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3575,(R Z7230 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,(R Z7568 u92 92),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R Z5165 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6068,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u90 Z2998 90),(R Z6830 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4743 u76 76),Z7754,(R u79 Z331 79)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5416 u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨(R u118 Z3208 118),(R Z6972 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z618,(R Z4884 u106 106),Z618,Z618⟩,⟨(R u90 Z1539 90),Z5670,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z7123,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),(R Z5010 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,(R Z5840 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2738 113),(R Z6723 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,Z7256,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,(R Z7638 u92 92),(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z5320 u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2122,Z6106,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4766,Z7811,(R u88 Z393 88)⟩,⟨(R Z1392 u92 92),(R Z5481 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u48 Z2260 48),Z6290,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3249 127),Z6997,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z678,(R Z4909 u76 76),Z678,Z678⟩,⟨Z1629,Z5714,Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6552,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,(R Z7160 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5040 u76 76) u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1838,(R Z5942 u116 116),Z1838,Z1838⟩,⟨(R u63 Z2826 63),(R Z6744 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,(R Z7332 u92 92),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R Z7339 u92 92),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5049 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5962 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2846 127),(R (R Z6752 u68 68) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z167 u20 20),Z4008,(R Z7644 u92 92),(R Z167 u20 20)⟩,⟨Z1167,(R Z5344 u86 86),Z1167,Z1167⟩,⟨(R Z2134 u106 106),(R Z6122 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3075,(R (R Z6860 u68 68) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),(R Z4789 u86 86),(R Z7837 u116 116),(R u1 Z414 1)⟩,⟨Z1413,(R Z5491 u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6308,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7023,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4916 u76 76),Z690,Z690⟩,⟨(R u88 Z1652 88),Z5730,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2537 113),Z6568,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7169,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7424 u92 92),(R u65 Z27 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z5095 u106 106),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1911,(R Z6000 u68 68),Z1911,Z1911⟩,⟨(R u49 Z2927 49),(R Z6778 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4343 u106 106),(R Z7678 u92 92),(R u65 Z237 65)⟩,⟨Z1248,(R Z5368 u86 86),Z1248,Z1248⟩,⟨Z2151,Z6168,Z2151,Z2151⟩,⟨(R (R Z3121 u92 92) u116 116),Z6897,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z480 u26 26),Z4835,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1482,Z5605,Z1482,Z1482⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z7057,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z713,(R Z4954 u76 76),Z713,Z713⟩,⟨(R u102 Z1750 102),Z5767,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2594,Z6654,Z2594,Z2594⟩,⟨Z3538,Z7217,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7464,(R u1 Z44 1)⟩,⟨Z1025,(R Z5141 u106 106),Z1025,Z1025⟩,⟨(R u40 Z1983 40),Z6040,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2976,(R Z6817 u68 68),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z288 102),(R Z4653 u106 106),Z7718,(R u102 Z288 102)⟩,⟨Z1287,(R (R Z5398 u86 86) u106 106),Z1287,Z1287⟩,⟨Z2217,Z6212,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6934 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4863,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1514,Z5650,Z1514,Z1514⟩,⟨(R u102 Z2383 102),(R Z6464 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3326,(R Z7108 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4995 u76 76) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1801,(R Z5820 u106 106),Z1801,Z1801⟩,⟨(R Z2672 u20 20),Z6698,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3582,Z7238,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R Z7594 u116 116),(R u1 Z103 1)⟩,⟨Z1082,(R Z5173 u106 106),Z1082,Z1082⟩,⟨(R u40 Z2049 40),Z6082,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3012 u106 106),(R Z6838 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4749 u76 76),(R Z7760 u116 116),(R u79 Z343 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5441,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u48 Z2247 48),Z6254,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u118 Z3218 118),(R Z6978 u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4892,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6514,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,Z7132,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z755 79),(R Z5016 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1826,(R Z5846 u106 106),Z1826,Z1826⟩,⟨(R u118 Z2781 118),(R Z6730 u68 68),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3632,Z7279,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,Z7349,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z5970 u68 68),Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z6756 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4096 u76 76) u106 106),(R (R Z7649 u92 92) u116 116),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2139,Z6130,Z2139,Z2139⟩,⟨Z3085,(R Z6873 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4796 u86 86),Z7845,(R u65 Z434 65)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨Z2300,Z6318,Z2300,Z2300⟩,⟨(R u127 Z3258 127),Z7030,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R (R Z4937 u76 76) u86 86),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6588,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7177,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R Z7433 u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z5120 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z6012 u68 68),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u113 Z2940 113),(R Z6784 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4476,(R Z7684 u92 92),Z247⟩,⟨(R Z1259 u26 26),(R Z5374 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2155,Z6182,Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6906,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4842 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1494,Z5614,Z1494,Z1494⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,⟨(R u127 Z3291 127),(R Z7065 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R Z4964 u76 76),Z717,Z717⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z6662 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7222,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,Z7475,(R u65 Z68 65)⟩,⟨Z1039,Z5147,Z1039,Z1039⟩,⟨Z2022,(R Z6054 u92 92),Z2022,Z2022⟩,⟨(R Z2987 u26 26),(R (R Z6821 u68 68) u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4733 u76 76),(R Z7724 u116 116),(R u15 Z305 15)⟩,⟨(R u90 Z1322 90),(R Z5405 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2224,Z6220,Z2224,Z2224⟩,⟨Z3183,Z6941,Z3183,Z3183⟩⟩,⟨⟨Z580,(R Z4876 u106 106),Z580,Z580⟩,⟨(R u90 Z1527 90),(R Z5656 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6476 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,(R Z7113 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),(R Z5001 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,Z5829,Z1812,Z1812⟩,⟨(R u49 Z2713 49),(R Z6713 u68 68),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3593,Z7244,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7622,(R u65 Z128 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5184,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2084,(R Z6090 u116 116),Z2084,Z2084⟩,⟨(R u127 Z3045 127),(R Z6844 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4757,(R Z7767 u116 116),Z353⟩,⟨Z1364,Z5454,Z1364,Z1364⟩,⟨Z2252,Z6264,Z2252,Z2252⟩,⟨Z3226,Z6986,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),Z4897,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5705,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6532,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7140,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R Z5030 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1831 40),Z5855,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6735 u68 68),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3641,Z7286,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7361,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5984 u68 68) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2876 40),(R (R Z6761 u68 68) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4126 u86 86),(R (R Z7657 u92 92) u116 116),(R u1 Z212 1)⟩,⟨(R u88 Z1217 88),(R (R Z5356 u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2143,Z6146,Z2143,Z2143⟩,⟨Z3091,(R Z6880 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),Z4801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,Z5595,Z1468,Z1468⟩,⟨Z2312,Z6334,Z2312,Z2312⟩,⟨(R u127 Z3263 127),Z7040,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z703,(R (R Z4942 u76 76) u86 86),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5750,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6606,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7194,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z7443,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5127,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R Z6018 u68 68) u116 116),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u113 Z2952 113),(R Z6792 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4564 u106 106),Z7693,(R Z269 u38 38)⟩,⟨(R u90 Z1265 90),(R Z5379 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6913,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4849,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5627,Z1499,Z1499⟩,⟨Z2354,Z6445,Z2354,Z2354⟩,⟨(R Z3316 u112 112),Z7074,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z721,(R Z4981 u76 76),Z721,Z721⟩,⟨Z1786,Z5778,Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z6674,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,(R Z7227 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3843,(R Z7483 u116 116),(R Z87 u68 68)⟩,⟨Z1064,Z5154,Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6062,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2991 u26 26),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4739 u76 76),(R Z7731 u116 116),(R u15 Z318 15)⟩,⟨(R u90 Z1332 90),(R Z5410 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,⟨Z3200,Z6961,Z3200,Z3200⟩⟩,⟨⟨Z587,Z4881,Z587,Z587⟩,⟨(R u90 Z1533 90),Z5664,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z6484 u92 92) u116 116),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3372,Z7118,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z5006 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z5836,Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6720 u68 68),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3613,Z7252,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z146,Z3880,(R Z7633 u92 92),Z146⟩,⟨(R Z1151 u24 24),Z5192,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z6100,Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z6850 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4762,Z7793,(R u40 Z368 40)⟩,⟨(R Z1388 u92 92),(R Z5466 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2257,Z6280,Z2257,Z2257⟩,⟨(R u63 Z3238 63),Z6991,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R (R Z4905 u76 76) u86 86),Z669,Z669⟩,⟨Z1619,(R Z5710 u106 106),Z1619,Z1619⟩,⟨(R u113 Z2529 113),Z6540,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3460,Z7151,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5036 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1835 40),Z5882,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2806,(R Z6739 u68 68),Z2806,Z2806⟩,⟨Z3647,Z7299,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7389 u116 116),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5085 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5992 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2912,(R Z6769 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R Z4274 u86 86),(R Z7666 u92 92),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5363 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2147,Z6156,Z2147,Z2147⟩,⟨Z3109,(R Z6889 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z452 65),Z4826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z5600,Z1478,Z1478⟩,⟨Z2327,(R Z6402 u92 92),Z2327,Z2327⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7048,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z708,(R (R Z4949 u76 76) u86 86),Z708,Z708⟩,⟨(R Z1734 u38 38),Z5762,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6616,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3528,(R Z7199 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,Z7452,(R u1 Z40 1)⟩,⟨Z969,Z5136,Z969,Z969⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6032,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u113 Z2958 113),(R Z6810 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4584,Z7701,(R u102 Z277 102)⟩,⟨Z1273,(R Z5394 u86 86),Z1273,Z1273⟩,⟨(R Z2210 u47 47),Z6200,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3154 127),(R Z6920 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4857,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R Z5632 u106 106),Z1504,Z1504⟩,⟨(R u48 Z2361 48),(R Z6452 u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z727 15),(R Z4988 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1797,Z5787,Z1797,Z1797⟩,⟨Z2664,Z6686,Z2664,Z2664⟩,⟨Z3577,(R Z7233 u92 92),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7577 u92 92),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),Z5166,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6070,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3002,(R Z6833 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4744 u76 76) u106 106),Z7755,(R u79 Z334 79)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5417 u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u48 Z2243 48),(R Z6246 u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3211 118),(R Z6973 u92 92),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4886 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,Z5671,Z1542,Z1542⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z7124,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),(R Z5011 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,(R Z5841 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2739 113),(R Z6725 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,Z7260,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3885,(R Z7639 u92 92),Z163⟩,⟨(R u88 Z1158 88),(R Z5324 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2125,Z6108,Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z6855 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4767,Z7814,(R (R Z401 u68 68) u104 104)⟩,⟨Z1393,Z5485,Z1393,Z1393⟩,⟨(R u48 Z2261 48),Z6292,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3250 127),(R Z6998 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R Z4910 u76 76),Z682,Z682⟩,⟨(R Z1630 u24 24),Z5715,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z6556,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5041 u76 76) u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1846,(R Z5954 u68 68),Z1846,Z1846⟩,⟨(R u127 Z2834 127),(R (R Z6745 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,(R Z7333 u92 92),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R (R Z7340 u92 92) u116 116),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5050 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5964 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6753 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z4012,(R Z7646 u92 92),Z194⟩,⟨Z1168,(R (R Z5345 u86 86) u106 106),Z1168,Z1168⟩,⟨Z2135,(R Z6124 u92 92),Z2135,Z2135⟩,⟨Z3080,(R Z6862 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),(R Z4791 u86 86),Z7839,(R u1 Z415 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5492 u106 106),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6310,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3255 127),Z7026,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R Z4918 u76 76),Z691,Z691⟩,⟨(R Z1655 u92 92),Z5731,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2538 113),Z6572,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7171 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R Z7426 u92 92),(R u65 Z28 65)⟩,⟨Z917,Z5100,Z917,Z917⟩,⟨Z1913,(R Z6006 u68 68),Z1913,Z1913⟩,⟨(R u49 Z2929 49),(R Z6780 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4423,(R (R Z7679 u92 92) u116 116),(R u65 Z238 65)⟩,⟨Z1254,(R Z5370 u86 86),Z1254,Z1254⟩,⟨Z2152,Z6172,Z2152,Z2152⟩,⟨(R (R Z3122 u92 92) u116 116),Z6900,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R Z483 u26 26),Z4836,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1483,Z5607,Z1483,Z1483⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7058,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z714,(R Z4955 u76 76),Z714,Z714⟩,⟨(R u102 Z1751 102),(R Z5768 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2595 49),Z6656,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3539,Z7218,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7465 u116 116),(R u1 Z45 1)⟩,⟨Z1026,Z5143,Z1026,Z1026⟩,⟨(R u40 Z1984 40),Z6042,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2977,(R (R Z6818 u68 68) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u102 Z291 102),(R Z4665 u106 106),Z7719,(R u102 Z291 102)⟩,⟨(R u90 Z1319 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2218,Z6214,Z2218,Z2218⟩,⟨(R u127 Z3166 127),Z6936,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4865,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1515,Z5652,Z1515,Z1515⟩,⟨Z2384,(R Z6470 u92 92),Z2384,Z2384⟩,⟨Z3327,(R Z7109 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z738 15),(R Z4997 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,(R Z5821 u106 106),Z1808,Z1808⟩,⟨(R Z2673 u20 20),Z6700,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3585,Z7239,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7596,(R u1 Z104 1)⟩,⟨Z1084,(R Z5175 u106 106),Z1084,Z1084⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6084,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3024 63),(R Z6839 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4750 u76 76),Z7762,(R u79 Z344 79)⟩,⟨Z1341,Z5442,Z1341,Z1341⟩,⟨(R u48 Z2248 48),Z6256,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3220 118),(R (R Z6979 u92 92) u116 116),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4893,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5691 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6520,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z7133,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R Z5018 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,(R Z5850 u106 106),Z1828,Z1828⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6731 u68 68),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3633,Z7282,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R Z7350 u116 116),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5076 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1886,(R Z5972 u68 68),Z1886,Z1886⟩,⟨Z2855,(R Z6758 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),(R Z4098 u76 76),(R Z7651 u92 92),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5351 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2140,Z6132,Z2140,Z2140⟩,⟨Z3086,(R Z6874 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R Z4797 u86 86),(R Z7847 u116 116),(R u65 Z437 65)⟩,⟨Z1452,Z5587,Z1452,Z1452⟩,⟨Z2301,Z6320,Z2301,Z2301⟩,⟨(R u127 Z3259 127),(R Z7031 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z696,(R (R Z4939 u76 76) u86 86),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5737 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6590 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,Z7189,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7439,(R u65 Z32 65)⟩,⟨(R u84 Z949 84),Z5122,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1957 102),(R Z6013 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2943 113),(R Z6785 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z255,Z4524,(R (R Z7686 u92 92) u116 116),Z255⟩,⟨(R Z1260 u26 26),(R (R Z5375 u86 86) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2156,Z6184,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6907,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4846,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1495,Z5615,Z1495,Z1495⟩,⟨(R u48 Z2349 48),Z6436,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3294 127),Z7067,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z718,(R Z4965 u76 76),Z718,Z718⟩,⟨Z1782,(R Z5773 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z6664 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,Z7223,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,Z7479,(R u65 Z69 65)⟩,⟨Z1046,Z5149,Z1046,Z1046⟩,⟨(R Z2024 u104 104),(R Z6056 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2988 u26 26),(R (R Z6823 u68 68) u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4735 u76 76) u86 86),Z7726,(R u15 Z308 15)⟩,⟨(R u90 Z1323 90),(R Z5406 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2229,(R Z6222 u116 116),Z2229,Z2229⟩,⟨Z3196,Z6942,Z3196,Z3196⟩⟩,⟨⟨Z581,Z4877,Z581,Z581⟩,⟨Z1529,Z5660,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6478 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z7114 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),(R Z5002 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5830,Z1813,Z1813⟩,⟨(R u49 Z2717 49),(R Z6714 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3594,(R Z7245 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7626,(R u65 Z129 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5186,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2095,(R Z6092 u116 116),Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4758,Z7782,(R u40 Z360 40)⟩,⟨Z1366,(R Z5457 u106 106),Z1366,Z1366⟩,⟨(R u48 Z2253 48),Z6272,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 Z3232 63),Z6987,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4901,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5706,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6534,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,Z7141,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z761 15),(R Z5033 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,Z5861,Z1832,Z1832⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z6736 u68 68) u92 92),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3642,(R Z7287 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7365,(R u65 Z20 65)⟩,⟨Z864,(R (R Z5081 u86 86) u106 106),Z864,Z864⟩,⟨(R Z1896 u38 38),(R Z5986 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6763 u68 68),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z4150,(R Z7659 u92 92),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),(R Z5360 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨Z3094,(R (R Z6882 u68 68) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4806 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z5596,Z1469,Z1469⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨Z3264,(R Z7041 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z704,(R (R Z4944 u76 76) u86 86),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5751,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6608,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7196,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z7445,(R u1 Z37 1)⟩,⟨(R u84 Z953 84),Z5128,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z6020 u68 68) u116 116),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u113 Z2953 113),(R Z6807 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4568,(R Z7694 u116 116),(R Z270 u38 38)⟩,⟨(R u90 Z1267 90),(R Z5380 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2191,Z6194,Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z6914 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4851,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,Z5629,Z1500,Z1500⟩,⟨Z2355,Z6446,Z2355,Z2355⟩,⟨Z3317,(R Z7079 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z722,(R Z4983 u76 76),Z722,Z722⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6676,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3561,(R Z7228 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z7485,Z88⟩,⟨Z1065,Z5155,Z1065,Z1065⟩,⟨Z2029,Z6064,Z2029,Z2029⟩,⟨Z2992,(R (R Z6828 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z320 15),(R Z4740 u76 76),Z7736,(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),(R Z5411 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2240,Z6234,Z2240,Z2240⟩,⟨(R Z3201 u54 54),Z6970,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z588,Z4882,Z588,Z588⟩,⟨Z1536,Z5667,Z1536,Z1536⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6490 u92 92),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3375,Z7119,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z5007 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6721 u68 68),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3614,Z7253,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3881,(R Z7634 u92 92),Z152⟩,⟨(R Z1153 u24 24),(R Z5314 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z6102,Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z6851 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u40 Z371 40),Z4763,(R Z7795 u116 116),(R u40 Z371 40)⟩,⟨(R Z1389 u92 92),Z5468,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2258,(R Z6282 u116 116),Z2258,Z2258⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6995,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z671,(R Z4906 u76 76),Z671,Z671⟩,⟨(R Z1627 u24 24),Z5711,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6546,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3462,Z7158,Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5037 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1836 40),Z5918,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2814 63),(R Z6740 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z7306,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,Z7415,(R u65 Z24 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5086 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1901 102),(R Z5994 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2917 49),(R Z6773 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4276 u86 86),(R Z7673 u92 92),(R u65 Z227 65)⟩,⟨(R u88 Z1228 88),(R Z5365 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2148,(R Z6158 u116 116),Z2148,Z2148⟩,⟨(R Z3118 u116 116),Z6890,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z455,Z4827,Z455,Z455⟩,⟨Z1479,(R Z5601 u106 106),Z1479,Z1479⟩,⟨Z2338,(R Z6404 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7049,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z709,(R (R Z4950 u76 76) u86 86),Z709,Z709⟩,⟨(R Z1735 u38 38),Z5763,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2575 113),(R Z6618 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,Z7201,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,Z7453,(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5137,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6034,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2961,(R Z6812 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z282 102),Z4586,(R Z7702 u116 116),(R u102 Z282 102)⟩,⟨Z1274,(R Z5395 u86 86),Z1274,Z1274⟩,⟨(R Z2211 u47 47),Z6202,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3162 127),Z6921,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4858,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R Z5633 u106 106),Z1508,Z1508⟩,⟨(R u48 Z2364 48),(R Z6454 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3321,(R Z7104 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z728 15),(R Z4990 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,Z5788,Z1798,Z1798⟩,⟨(R Z2669 u20 20),Z6688,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3578,(R Z7234 u92 92),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,Z7584,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),Z5167,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2040 40),Z6072,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u90 Z3004 90),(R Z6834 u68 68),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4745 u76 76),(R Z7756 u116 116),(R u79 Z335 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5431,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2244,(R Z6248 u92 92),Z2244,Z2244⟩,⟨(R u118 Z3212 118),(R Z6974 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4887 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),Z5685,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2511 49),Z6500,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R Z7125 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R Z5013 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1823 40),(R Z5842 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2743 113),(R Z6726 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7262 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R (R Z7640 u92 92) u116 116),(R Z164 u20 20)⟩,⟨(R u88 Z1159 88),(R Z5340 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),Z6110,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R Z6857 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4786 u86 86),Z7833,Z406⟩,⟨Z1400,Z5486,Z1400,Z1400⟩,⟨Z2276,(R Z6302 u92 92),Z2276,Z2276⟩,⟨(R u127 Z3251 127),Z7000,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z686,(R Z4911 u76 76),Z686,Z686⟩,⟨(R Z1631 u24 24),Z5716,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6558 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7163,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),(R Z5044 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5956 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6747 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,(R Z7334 u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R Z7342 u92 92),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5054 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5966 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z6754 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4059 u76 76) u86 86),(R Z7647 u92 92),(R u1 Z199 1)⟩,⟨Z1171,(R Z5346 u86 86),Z1171,Z1171⟩,⟨Z2137,Z6126,Z2137,Z2137⟩,⟨Z3082,(R Z6870 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4792 u86 86) u106 106),(R Z7841 u116 116),(R u1 Z423 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5493 u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6312,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3256 127),Z7027,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4919 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),Z6580,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,Z7175,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7429 u92 92),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z5115,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z6008 u68 68),Z1923,Z1923⟩,⟨(R u49 Z2930 49),(R (R Z6781 u68 68) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4432,(R Z7681 u92 92),(R u65 Z239 65)⟩,⟨(R Z1256 u26 26),(R Z5371 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,Z6174,Z2153,Z2153⟩,⟨(R (R Z3123 u92 92) u116 116),Z6904,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z484 u26 26),Z4837,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1491,Z5609,Z1491,Z1491⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z7060,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,(R Z4956 u76 76),Z715,Z715⟩,⟨(R u102 Z1757 102),(R Z5769 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2596 49),Z6658,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,Z7219,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7467,(R u65 Z66 65)⟩,⟨Z1027,Z5145,Z1027,Z1027⟩,⟨Z2015,Z6044,Z2015,Z2015⟩,⟨Z2982,(R (R Z6819 u68 68) u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z294 u86 86),(R Z4666 u106 106),Z7722,(R Z294 u86 86)⟩,⟨(R u90 Z1320 90),(R (R Z5401 u86 86) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2219,Z6216,Z2219,Z2219⟩,⟨Z3175,Z6938,Z3175,Z3175⟩⟩,⟨⟨Z573,Z4866,Z573,Z573⟩,⟨Z1516,Z5653,Z1516,Z1516⟩,⟨(R u102 Z2394 102),(R Z6472 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3351,(R Z7110 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4999 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1809,(R Z5822 u106 106),Z1809,Z1809⟩,⟨Z2700,(R Z6706 u116 116),Z2700,Z2700⟩,⟨Z3589,Z7240,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,Z7604,(R u65 Z126 65)⟩,⟨Z1093,(R Z5176 u106 106),Z1093,Z1093⟩,⟨(R u40 (R Z2053 u38 38) 40),Z6086,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u63 Z3025 63),(R Z6842 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4752 u86 86),(R Z7763 u116 116),(R u79 Z346 79)⟩,⟨Z1343,Z5443,Z1343,Z1343⟩,⟨(R u48 Z2249 48),Z6258,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3221 118),(R Z6981 u92 92),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4895,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5699,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2520 49),(R Z6522 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3437,(R Z7134 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z5019 u76 76),Z758,Z758⟩,⟨(R u40 Z1829 40),(R Z5851 u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6732 u68 68),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3637,Z7283,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,Z7356,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5077 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1891,(R Z5978 u68 68),Z1891,Z1891⟩,⟨Z2859,(R Z6759 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),(R Z4100 u76 76),(R Z7655 u92 92),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2141,Z6136,Z2141,Z2141⟩,⟨Z3087,(R (R Z6875 u68 68) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),(R Z4798 u86 86),(R Z7850 u116 116),(R u65 Z440 65)⟩,⟨Z1464,Z5588,Z1464,Z1464⟩,⟨Z2302,Z6326,Z2302,Z2302⟩,⟨(R u127 Z3260 127),Z7033,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z697,(R (R Z4940 u76 76) u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6592 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,(R Z7190 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7440,(R u65 Z34 65)⟩,⟨(R u84 Z950 84),Z5124,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z6014 u68 68),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u113 Z2946 113),(R Z6787 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z4544,Z7691,Z261⟩,⟨(R u90 Z1262 90),(R Z5376 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2157,(R Z6188 u92 92),Z2157,Z2157⟩,⟨(R u63 Z3138 63),Z6911,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z512,Z4847,Z512,Z512⟩,⟨Z1496,Z5616,Z1496,Z1496⟩,⟨(R u48 Z2351 48),(R Z6438 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3295 127),(R Z7070 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,(R Z4979 u76 76),Z719,Z719⟩,⟨Z1783,Z5776,Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6670,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,(R Z7224 u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R Z7480 u116 116),(R u65 Z70 65)⟩,⟨Z1048,(R Z5150 u106 106),Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z6058,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2989 u26 26),(R (R Z6824 u68 68) u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4736 u76 76),(R Z7727 u116 116),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R Z5407 u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2235,(R Z6224 u116 116),Z2235,Z2235⟩,⟨(R Z3198 u54 54),(R Z6943 u116 116),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z582,Z4878,Z582,Z582⟩,⟨Z1530,Z5661,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6480 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R (R Z7115 u92 92) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z5004 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5831,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R Z6716 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7247,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,Z7629,(R u65 Z130 65)⟩,⟨Z1129,Z5190,Z1129,Z1129⟩,⟨Z2096,Z6097,Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R Z6847 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z364,Z4760,(R Z7788 u116 116),Z364⟩,⟨Z1382,Z5462,Z1382,Z1382⟩,⟨(R u48 Z2254 48),Z6274,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3233 63),Z6988,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4902,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5707,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5034 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1833,Z5867,Z1833,Z1833⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6737 u68 68),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3644,Z7289,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7372,(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5082 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1897,(R Z5988 u68 68),Z1897,Z1897⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6767 u68 68) u92 92),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z4178,(R Z7662 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5361 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2145,Z6150,Z2145,Z2145⟩,⟨Z3096,Z6884,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z5597,Z1470,Z1470⟩,⟨(R Z2318 u47 47),(R Z6338 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3265 63),Z7042,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z705,(R (R (R Z4945 u76 76) u86 86) u106 106),Z705,Z705⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6610,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3521,Z7197,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7448,(R u1 Z38 1)⟩,⟨Z961,(R Z5131 u106 106),Z961,Z961⟩,⟨(R u102 Z1968 102),(R Z6026 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2955 113),(R Z6808 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u38 38),Z4572,Z7696,(R Z272 u38 38)⟩,⟨(R u90 Z1268 90),(R Z5381 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2203,Z6196,Z2203,Z2203⟩,⟨(R u127 Z3152 127),Z6916,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4852 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1502,Z5630,Z1502,Z1502⟩,⟨Z2358,Z6448,Z2358,Z2358⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩,⟨⟨Z723,(R (R Z4984 u76 76) u106 106),Z723,Z723⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R Z6678 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3572,(R Z7229 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R Z7487 u116 116),(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),Z5156,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6066,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u90 Z2995 90),(R Z6829 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4741 u76 76),(R Z7738 u116 116),(R u79 Z328 79)⟩,⟨(R u90 Z1334 90),(R Z5415 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨(R Z3203 u54 54),(R Z6971 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z590,(R Z4883 u106 106),Z590,Z590⟩,⟨(R u90 Z1538 90),Z5669,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6492 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3378,Z7120,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R Z5009 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1819 40),(R Z5838 u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6722 u68 68),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3615,(R Z7254 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7637 u92 92),Z159⟩,⟨(R Z1154 u24 24),(R Z5317 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,Z6104,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6852 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4765,(R Z7809 u116 116),(R u88 Z382 88)⟩,⟨(R Z1390 u92 92),Z5471,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u48 Z2259 48),(R Z6284 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3248 127),Z6996,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,(R Z4908 u76 76),Z676,Z676⟩,⟨(R Z1628 u24 24),Z5712,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z6548,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5039 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1837 40),Z5922,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2815 63),(R Z6742 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,Z7331,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7422,(R u65 Z25 65)⟩,⟨(R Z889 u26 26),(R Z5087 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1905 102),(R Z5996 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2920 49),(R Z6774 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4332,(R Z7674 u92 92),(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5366 u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2149,(R Z6160 u116 116),Z2149,Z2149⟩,⟨(R (R Z3119 u92 92) u116 116),Z6895,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1480,Z5602,Z1480,Z1480⟩,⟨Z2340,Z6410,Z2340,Z2340⟩,⟨(R u63 Z3269 63),Z7052,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R (R Z4951 u76 76) u86 86),Z710,Z710⟩,⟨Z1736,Z5765,Z1736,Z1736⟩,⟨(R u113 Z2576 113),(R Z6620 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3534,(R Z7215 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7460,(R u1 Z42 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5138,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z1977,Z6036,Z1977,Z1977⟩,⟨Z2965,(R Z6813 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z284,(R Z4621 u106 106),Z7708,Z284⟩,⟨Z1277,(R Z5396 u86 86),Z1277,Z1277⟩,⟨(R Z2212 u47 47),Z6204,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R Z5635 u106 106),Z1509,Z1509⟩,⟨Z2367,(R Z6456 u92 92),Z2367,Z2367⟩,⟨Z3324,Z7106,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4991 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R Z5817 u106 106),Z1799,Z1799⟩,⟨(R Z2670 u20 20),(R Z6690 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3579,(R (R Z7235 u92 92) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R Z7585 u116 116),(R u1 Z100 1)⟩,⟨Z1075,Z5169,Z1075,Z1075⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6078,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u90 Z3006 90),(R Z6835 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4746 u76 76),Z7758,(R u79 Z340 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5432,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2245,Z6250,Z2245,Z2245⟩,⟨(R u118 Z3214 118),(R Z6976 u92 92),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4888 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1550 u86 86),Z5686,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2512 49),Z6510,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3418,Z7127,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5014 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1824 40),(R Z5844 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2744 113),(R Z6727 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7267,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3973 u76 76),(R Z7642 u92 92),(R Z165 u20 20)⟩,⟨(R u88 Z1161 88),(R Z5341 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),Z6112,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6858 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R Z4787 u86 86),(R Z7834 u116 116),(R u1 Z408 1)⟩,⟨Z1401,(R Z5488 u106 106),Z1401,Z1401⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6304 u92 92),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),Z7008,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z4913 u76 76),Z688,Z688⟩,⟨(R u88 Z1646 88),(R Z5725 u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2535 113),(R Z6560 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7164 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z787 79),(R Z5045 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5958 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6749 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7335 u92 92),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33587 ok33587)
