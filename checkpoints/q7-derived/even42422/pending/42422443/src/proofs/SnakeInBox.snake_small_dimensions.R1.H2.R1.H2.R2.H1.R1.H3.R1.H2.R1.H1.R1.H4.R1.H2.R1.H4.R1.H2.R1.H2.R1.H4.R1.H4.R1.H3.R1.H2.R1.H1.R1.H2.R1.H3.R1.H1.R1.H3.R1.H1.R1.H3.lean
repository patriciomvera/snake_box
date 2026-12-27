import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s31449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 8707800028486463782924) (lf 57349)) (node (lf 15369314469) (lf 9298275985030361579536) (lf 15369314469) (lf 15369314469)) (node (lf 99740291233317385855918146) (lf 8855301948771138011194) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860044840) (lf 1004406082405629994) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624270987) (lf 3416479) (lf 846766893926121508) (lf 13624270987)) (node (lf 33538124898341) (lf 9150593950447406153752) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078755344) (lf 1080983764853276748) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 70926084186217) (lf 891820484734795844) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537312403) (lf 1008908582051905594) (lf 945863679390810168) (lf 10537312403)) (node (lf 12685041813) (lf 9150404808059149271080) (lf 12685041813) (lf 12685041813)) (node (lf 1549304248956272664) (lf 860277698176778252) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712122612) (lf 1044957723190165586) (lf 16712122612) (lf 16712122612))) (node (node (lf 121508719730829) (lf 8264898028930557345808) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 16107044908) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 882808885621522440) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3211601) (lf 6936741465019331723284) (lf 1335435)) (node (lf 8486285992611741450374) (lf 864774695634173976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688581) (lf 119859653066816) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742795) (lf 105015306289202) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720901) (lf 864780748316999696) (lf 8117450188125295378468) (lf 86321394720901)) (node (lf 1433647) (lf 1080949679992438812) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 9298167937122211463254) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1062957271447494724) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 14631329882) (lf 1062977062656868408) (lf 12282159239)) (node (lf 31339772796967) (lf 131952670539816) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 1062977062656868415) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 6715398548333900709904) (lf 1826977) (lf 1826977)) (node (lf 16980091037) (lf 1080987063388209196) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 1004406082002976804) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 738667308461096972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 8707709960891962720276) (lf 11074117765)) (node (lf 31338833158153) (lf 7084369463003828371480) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 14362001484) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 108864469516344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 8560136018197622521894) (lf 13892706439)) (node (lf 3154452497) (lf 117658213859356) (lf 3154452497) (lf 3154452497)) (node (lf 7852417045) (lf 122605478772744) (lf 7852417045) (lf 7852417045)) (node (lf 13724936103172250681444) (lf 1098987173548294214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946378251) (lf 1117015865977405536) (lf 8707809062073997606972) (lf 1946378251)) (node (lf 66524279136297) (lf 864786790262095916) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555702301) (lf 1098983321835044876) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180221) (lf 1044912086343319560) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214797329) (lf 9150404794865009737744) (lf 2214797329) (lf 2214797329)) (node (lf 106115624304800) (lf 7896071250339426730030) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906709733) (lf 1044925280483532836) (lf 15906709733) (lf 15906709733)) (node (lf 3309863) (lf 8117333081340843999244) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 9002956945263654748180) (lf 22541666230281)) (node (lf 58827831894059) (lf 963853888912982040) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 138552827412566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 882808887433527356) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 113260637044780) (lf 9002857878166480322602) (lf 5570207763)) (node (lf 11216124835161132302352) (lf 864783491727196200) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 135804116066455) (lf 114355585286152) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1098989372571549770) (lf 16577880279) (lf 16577880279))) (node (node (lf 85835946946058649289785356) (lf 9150269686876188377104) (lf 8707800062571324244042) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 1080966172666970156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 846758100181942292) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 765703198936973320) (lf 2056415) (lf 2056415))) (node (node (lf 8265006124671490523280) (lf 136349106503696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 7748479264659274694668) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3293511) (lf 8707908114877520871436) (lf 548869)) (node (lf 88859811084653856798556166) (lf 8264843990133075312664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 138550948364346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915945) (lf 891817740988891178) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1044925280483213348) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 6420223628153316507676) (lf 59927477723179) (lf 59927477723179)) (node (lf 132506252353681) (lf 1117015860944044108) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584161873) (lf 1004413780731969604) (lf 7584161873) (lf 7584161873))) (node (node (lf 10537312389) (lf 105564055633984) (lf 1098986069003108408) (lf 10537312389)) (node (lf 16443138197) (lf 8855274917277769089064) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825607806998102042) (lf 860280996711710732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615707) (lf 1098993770618060882) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939724) (lf 783705503087034384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658630518499585654812) (lf 123151745384492) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 942187) (lf 1062954525352886292) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1098992666072973320) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 8707628896098669903892) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 1116976278525018136) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688525) (lf 138551351017536) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 1004410480989077554) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571798154) (lf 1008895936393117712) (lf 8707773020082839044132) (lf 85771571798154)) (node (lf 131403384971431) (lf 8855220867485170778140) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 9150666047623862812768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 16107724912) (lf 7453367414664683094076) (lf 1253401)) (node (lf 100617327796375) (lf 1134999473396219944) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1004417075508805644) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 1099005865245966440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 783705505100316688) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 1135043453861691436) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 891817740586237988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7674584201973245181964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 8707745989688981749780) (lf 13221798021)) (node (lf 7046897705) (lf 7084387477402337886232) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 16643981388) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016824881924623630630988) (lf 115461539381304) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361882121) (lf 92369915838504) (lf 846770192461004842) (lf 44531361882121)) (node (lf 7583686673) (lf 136349911810076) (lf 7583686673) (lf 7583686673)) (node (lf 958533) (lf 105014500835336) (lf 958533) (lf 958533)) (node (lf 139104933028069) (lf 1004417079669555274) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 6198790635077291409424) (lf 9003056046445689634876) (lf 10537361555)) (node (lf 66524816023577) (lf 1116988373152940076) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369885) (lf 738671709124853780) (lf 8389369885) (lf 8389369885)) (node (lf 139104127525053) (lf 765693303332175880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830161) (lf 105562780467216) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 9150449847353957941294) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1098983323445657636) (lf 16443613413) (lf 16443613413)) (node (lf 3326251) (lf 846753699786588172) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 747687701855387684) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 1116976278525280280) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523155985) (lf 131956428636256) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194347) (lf 1004413780195098684) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 131948912074796) (lf 9003074050948594499626) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 1008898681950535720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553853078) (lf 120952655151112) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 990906273606893648) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 7084252365015470014480) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7010609527555859234970) (lf 927847081589604396) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 1004410478975811604) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 93462246801416) (lf 2023615) (lf 2023615))) (node (node (lf 417827) (lf 8265069165716397735952) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 7600923349557583544374) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 990896932522786854) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 9002857861673805905932) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 6936714443421567451156) (lf 1106053)) (node (lf 127005338443943) (lf 7084306412609045069848) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 9150566947541339553850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 990896932791222314) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42334217707533) (lf 3539327) (lf 7305757420083579682852) (lf 42334217707533)) (node (lf 7315234853) (lf 756690504405811228) (lf 7315234853) (lf 7315234853)) (node (lf 1080987069898670224) (lf 8855446074954330406990) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074449) (lf 945863680263340100) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838675991) (lf 1080969474624847936) (lf 990906273405468728) (lf 5838675991)) (node (lf 16443023509) (lf 7600923341861002149928) (lf 16443023509) (lf 16443023509)) (node (lf 138003542139083) (lf 122604942196748) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 1044956066809110620) (lf 16980599019) (lf 16980599019))) (node (node (lf 778273) (lf 9664036880) (lf 778273) (lf 778273)) (node (lf 106115557187741) (lf 963883575726948396) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 1099000914557960212) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 909808493555810324) (lf 2483101701)) (node (lf 3825541159) (lf 7084333434206809341976) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 9150512907644345892928) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1004423675128807474) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 13087473688) (lf 8707908128071660404772) (lf 5301985295)) (node (lf 1071961176664260750) (lf 9150422815860589019164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761939) (lf 105014501302310) (lf 761939) (lf 761939)) (node (lf 16577880243) (lf 945864779774967878) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410057) (lf 113260637044812) (lf 9002893916859104002108) (lf 3825410057)) (node (lf 1107989974220161190) (lf 8855446054063609479208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369947) (lf 990896930777956364) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419772) (lf 1099008059235991647) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564815) (lf 8264925050528321617936) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 8855256906177794457646) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 936838888822538276) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 6272640659568023879692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3228003) (lf 7748542319452104507412) (lf 4764803079)) (node (lf 11342758052) (lf 9150449835259330035736) (lf 11342758052) (lf 11342758052)) (node (lf 114912858267791) (lf 123159127523406) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 122610311200824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114909770817677) (lf 105564055535660) (lf 990885382684344362) (lf 114909770817677)) (node (lf 4362444817) (lf 1134992876326453276) (lf 4362444817) (lf 4362444817)) (node (lf 6241689621) (lf 105015977410568) (lf 6241689621) (lf 6241689621)) (node (lf 1135043461982863588) (lf 990902975072010314) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550627475) (lf 6862873421732043227152) (lf 7674755369545411149892) (lf 12550627475)) (node (lf 1531963) (lf 100060658843692) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 860280997248581652) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548160517701820) (lf 1098959680723648520) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12953329821) (lf 8855301925681393827856) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 860285396503117862) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 990868890009927692) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885787659) (lf 3506545) (lf 765702100364902436) (lf 2885787659)) (node (lf 1053944579064422562) (lf 9298086838244058185752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192781) (lf 138554572243056) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 1004423675799896124) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 13087653934) (lf 936852081955274808) (lf 14161240211)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 16308953267) (lf 16308953267)) (node (lf 712729) (lf 127558314950664) (lf 712729) (lf 712729)) (node (lf 70926621122617) (lf 1062972121565462608) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 121506572230797) (lf 756683905188560912) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 1080969471201902636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 990885382684229640) (lf 8658067577) (lf 8658067577))) (node (node (lf 1466531) (lf 8265105194513416765456) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 131953610063926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 8707745985290935238668) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 6272640663966070390804) (lf 1597573)) (node (lf 100617059360903) (lf 8855193843688383250456) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 9298276008120105762874) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425576) (lf 1062942977796333610) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017446539126980612) (lf 107212047745040) (lf 8117414159328276348964) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 783712100156801052) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 9298276019115222040654) (lf 6107619411) (lf 6107619411)) (node (lf 132507124990160) (lf 1044942878508122180) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12282175639) (lf 1597516) (lf 990907372917112888) (lf 12282175639)) (node (lf 134152365310100) (lf 9150449844055423057960) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003407790235) (lf 882782499154460684) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 1062972122370768988) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 1008885487811002384) (lf 1319067) (lf 1319067)) (node (lf 139100906021021) (lf 1008923970718318636) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 860285396368900132) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8707529812508821061644) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1044916484390191124) (lf 2483200005)) (node (lf 57727112241161) (lf 8264925054926368129048) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 9150593972437638709312) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 105015977410616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 1008913529116033048) (lf 846767993437749286) (lf 13892722831)) (node (lf 4362461229) (lf 8855301932278463594524) (lf 4362461229) (lf 4362461229)) (node (lf 6241804357) (lf 105012755791880) (lf 6241804357) (lf 6241804357)) (node (lf 9224480056519836713138) (lf 1004423676470984774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268885140) (lf 1008923977362178134) (lf 8117477222917199183932) (lf 10268885140)) (node (lf 35737953558569) (lf 9298239969427482083368) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 1044912086343999500) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792886373586534460) (lf 765688905285599240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 100065222246416) (lf 2214830105) (lf 2214830105)) (node (lf 4362575929) (lf 9297996778346138517550) (lf 4362575929) (lf 4362575929)) (node (lf 7315693605) (lf 990896932388569124) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 6936741460621285212172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 8707800032884510294036) (lf 11208417415)) (node (lf 15570641062) (lf 119856968712216) (lf 15570641062) (lf 15570641062)) (node (lf 8781650092566125297862) (lf 119861129461846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957302051044) (lf 134153237332024) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 114359947894926) (lf 1335340) (lf 7453331375972059414570) (lf 114359947894926)) (node (lf 7583834153) (lf 9150593952646429409308) (lf 7583834153) (lf 7583834153)) (node (lf 5839151175) (lf 108864469516296) (lf 5839151175) (lf 5839151175)) (node (lf 16712130803) (lf 1044957722653294666) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 7600743184681767469072) (lf 8707809066472044118084) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 864793387331960876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520860) (lf 105013293023252) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 846766893925957640) (lf 1007711) (lf 1007711))) (node (node (lf 15100813465) (lf 117657408552976) (lf 15100813465) (lf 15100813465)) (node (lf 15302435010) (lf 8265069182209072152622) (lf 15302435010) (lf 15302435010)) (node (lf 7986815079) (lf 882810541465698342) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 7231970430594467725324) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 7453250307880231714852) (lf 10403029131)) (node (lf 3020251173) (lf 8265123213309972791320) (lf 3020251173) (lf 3020251173)) (node (lf 12396716473473078771788) (lf 1135020364117164108) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040714415) (lf 1062972120223285308) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946361877) (lf 12483584058) (lf 1098981670956531768) (lf 1946361877)) (node (lf 133603213631667) (lf 8855220874082240544808) (lf 133603213631667) (lf 133603213631667)) (node (lf 991329) (lf 134148203995144) (lf 991329) (lf 991329)) (node (lf 8121032761) (lf 990907373118521426) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506840682637) (lf 7084306408210998558736) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 13825065004) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709958095056) (lf 945860935041040404) (lf 123709958095056) (lf 123709958095056)) (node (lf 8658034785) (lf 111055640920072) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274378863047984037892) (lf 9150593946049359642640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 8855446061760190873654) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 1099000915765919782) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195205) (lf 7748542315054057996300) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 9002947933666353479692) (lf 90117)) (node (lf 15369281669) (lf 6420169582758764707864) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 9150449853951027707962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028456) (lf 882810541734133802) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476885643) (lf 3506557) (lf 882795691481956388) (lf 11476885643)) (node (lf 24741897609229) (lf 9298167903037351002136) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 1117012562409111628) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 1004411581708681284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657349) (lf 1080966176089964602) (lf 990899676335603768) (lf 86321931657349)) (node (lf 16443220147) (lf 7084387486198430908456) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 738667311078342668) (lf 1794139) (lf 1794139)) (node (lf 16712122600) (lf 1062964973599031378) (lf 16712122600) (lf 16712122600))) (node (node (lf 6936696433977169445004) (lf 8855193839290336739344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 16643981356) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 1044940126843371540) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 1062952873400696840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3244369) (lf 7231889370199221420052) (lf 1597579)) (node (lf 8486322021408760414342) (lf 10200907800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710789) (lf 123158187999296) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 860290894866645042) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 878307490117713936) (lf 8560172045895129923620) (lf 702640716170477700)) (node (lf 3154468903) (lf 1116978477548273692) (lf 3154468903) (lf 3154468903)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 1062972120760156228) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 15033720928) (lf 1099005860212703288) (lf 14429642887)) (node (lf 65424767508531) (lf 136350717116456) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 1062977068226936936) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 6862972500923845558288) (lf 1269911) (lf 1269911)) (node (lf 1135012671898730652) (lf 1135030259721961516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 882810541331480612) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 6936714439023520940044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 9002857866071852417044) (lf 13221601413)) (node (lf 57728185999397) (lf 100065759117336) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523139655) (lf 14630469708) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 122608834625592) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892968591) (lf 10940022812) (lf 8707709970787567370278) (lf 13892968591)) (node (lf 7583686697) (lf 119857237147676) (lf 7583686697) (lf 7583686697)) (node (lf 761925) (lf 105014366601224) (lf 761925) (lf 761925)) (node (lf 139104933028083) (lf 1098987168514957382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3959660571) (lf 1117024659922944112) (lf 8560280145480326545468) (lf 3959660571)) (node (lf 66524279136281) (lf 11677319212) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 1098955282677751820) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 1062926485121237000) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346521) (lf 7084387473004291375120) (lf 4362346521) (lf 4362346521)) (node (lf 12953567392) (lf 8043645202929371578414) (lf 12953567392) (lf 12953567392)) (node (lf 16443580645) (lf 1062954526426628132) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 8560054939110678544396) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 8707908119275567382548) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 981868287690899480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 123159932829786) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1004410481660166204) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 119857706909740) (lf 8707746001783609655338) (lf 5570453523)) (node (lf 1466419) (lf 11274649640) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 115461539381256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1098989367538212938) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 9297843639466133225488) (lf 8707809069770579001418) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 1116994970222805036) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 1004406080929234964) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 91263223513096) (lf 2056383) (lf 2056383))) (node (node (lf 303139) (lf 927820693310636048) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 9150666020136072118318) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 945860936248999974) (lf 16577798375) (lf 16577798375)) (node (lf 3506491) (lf 8117414146134136815628) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 9003074034455920082956) (lf 90119)) (node (lf 88859811120682653817520134) (lf 9297861658262689251352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1116994970222952506) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 909820589593149482) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3408255) (lf 1062939679261130788) (lf 1155085)) (node (lf 59926403964941) (lf 6862945485923151052828) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430990) (lf 1135030259721961548) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991999184976) (lf 936856481008582724) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 702645114753925252) (lf 927847087293972544) (lf 1098987168514752568) (lf 702645114753925252)) (node (lf 12684927125) (lf 9297996775047603634216) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439179) (lf 765688908842614796) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1098993765584724050) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414155484147122316) (lf 819734300642869264) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11658900734477227884572) (lf 131948912148524) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 106994141370981130044981282) (lf 1062930883168428052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 1044956066809085960) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3195219) (lf 846758097833099284) (lf 1089541)) (node (lf 31338833174565) (lf 1134990677302935576) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 1080969471202000960) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771370446980) (lf 1008913528579162128) (lf 8707800041680603316260) (lf 85771370446980)) (node (lf 131403384971407) (lf 102265050841116) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 9298240000213807661152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 909835989198389318) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 16644595832) (lf 8117450201319434911804) (lf 31337759285257)) (node (lf 135801968418983) (lf 8855364989270316662824) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 945860934504169484) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 1099005860212703327) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 7600842263873569800208) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 909832139095752740) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560027917512914272268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882795696851353733) (lf 3539297) (lf 9002893894868871446548) (lf 882795696851353733)) (node (lf 7046766601) (lf 105563317338136) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967755) (lf 16912449612) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630956) (lf 115455096930360) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435957261) (lf 864783498371137576) (lf 882798990016839722) (lf 5435957261)) (node (lf 4362444841) (lf 138548935098396) (lf 4362444841) (lf 4362444841)) (node (lf 565269) (lf 105014769303560) (lf 565269) (lf 565269)) (node (lf 16980582645) (lf 945866978798223434) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361547) (lf 684626311150501904) (lf 9003074060844199149628) (lf 10537361547)) (node (lf 66524279021593) (lf 1135002771930857516) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718491165) (lf 1004392886789505044) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054703836) (lf 81367618715656) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6510092321) (lf 864770298393133072) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 11677564974) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1098968476817285156) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 882782497342423052) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421958) (lf 3441009) (lf 6936723459416915230756) (lf 9740061028098951421958)) (node (lf 129204361715851) (lf 1134990677303197720) (lf 129204361715851) (lf 129204361715851)) (node (lf 62128917192783) (lf 136354475212896) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 945860937725395004) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 882808885621522488) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 1080956277062205480) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 122610311200776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1004423677142073424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86322065875085) (lf 85771570872336) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 963875879145439276) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 891817739512496148) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 846770192460890120) (lf 1958111) (lf 1958111))) (node (node (lf 1351843) (lf 8855364976076177129488) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 8855301946572114755638) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 990883183862710310) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 7453367388276404027404) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 8117306064141126238228) (lf 1138821)) (node (lf 100616656707719) (lf 92369177608216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 9298140900131284402234) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1117024664621465828) (lf 1004423674591936554) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 7453331372673524531236) (lf 42334217805837)) (node (lf 4094009357) (lf 8264898035527627112476) (lf 4094009357) (lf 4094009357)) (node (lf 1080987069898670224) (lf 9150593980134220103758) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 1004418178778546244) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 1116998271643877440) (lf 1044949469739221048) (lf 5838921751)) (node (lf 103366039732372) (lf 8043645199630836695080) (lf 103366039732372) (lf 103366039732372)) (node (lf 121510733373595) (lf 860290892316508172) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 1044957723861254236) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 79169937834000) (lf 221199) (lf 221199)) (node (lf 139101174472891) (lf 981897974504865836) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 860278799299035172) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 666609714423037964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 936830091722686484) (lf 4630585349)) (node (lf 2751782921) (lf 95667712540696) (lf 2751782921) (lf 2751782921)) (node (lf 59929625501773) (lf 8265105220901695832128) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 963859940656201752) (lf 9003074047650059616292) (lf 9731956875)) (node (lf 1071961176664227982) (lf 9297996768450533867548) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 680005) (lf 107764958093380) (lf 680005) (lf 680005)) (node (lf 16846315731) (lf 1004418178912763974) (lf 16846315731) (lf 16846315731))) (node (node (lf 87971199107220) (lf 138546787221539) (lf 7453376421863937851452) (lf 87971199107220)) (node (lf 1107989974220161174) (lf 9150593959243499175976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725718605901) (lf 990868890211549196) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658288700) (lf 1099008066416705644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826959) (lf 8855220860888101011472) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 9297978763947629002798) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 6936723446222775697420) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 8707773011286746021908) (lf 4765048839)) (node (lf 127554691580068) (lf 10201169944) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405532717255) (lf 131955220676686) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091621) (lf 127556167467064) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87970662170764) (lf 105557613084716) (lf 1062942977796014122) (lf 87970662170764)) (node (lf 7583834157) (lf 9150512887853136592924) (lf 7583834157) (lf 7583834157)) (node (lf 7852498965) (lf 107764957872136) (lf 7852498965) (lf 7852498965)) (node (lf 8121147447) (lf 1004423676739420234) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 7084234350616960499728) (lf 7748542345840383574084) (lf 14698111123)) (node (lf 33539064487979) (lf 1080963973643681836) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1004396185324437524) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139544861982818492) (lf 747687700647411720) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15100813469) (lf 9150449830861283524624) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 105014500982822) (lf 15369543845) (lf 15369543845)) (node (lf 3326259) (lf 1044912086343680012) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3195253) (lf 6936741473815424745508) (lf 5033271307)) (node (lf 1053937981793255562) (lf 8265105198911463276568) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750395921) (lf 963883575726948428) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 1044940129527726140) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 945859281344233528) (lf 14161436819)) (node (lf 12550824083) (lf 95668786282536) (lf 12550824083) (lf 12550824083)) (node (lf 8120967255) (lf 129755190755336) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 1098992666073096272) (lf 8121131113) (lf 8121131113))) (node (node (lf 88521223348365) (lf 6420223621556246741008) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 1116998268757737516) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1044928579017981960) (lf 8658067553) (lf 8658067553))) (node (node (lf 1351717) (lf 8855401004873196158992) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1080963973643862070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1062940778773078054) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 9002893890470824935436) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 747678905762365460) (lf 1138823)) (node (lf 127005875364007) (lf 9150341748868272947224) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 12885524544) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117024664621465768) (lf 1098983323848310826) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017453136196747268) (lf 783715955024183312) (lf 8560136017098110894116) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 864776894657429532) (lf 59927477723173) (lf 59927477723173)) (node (lf 7718232147) (lf 8265123247394833252438) (lf 7718232147) (lf 7718232147)) (node (lf 132507124957392) (lf 1044942872669577284) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14429659287) (lf 13826023502) (lf 1098993765584617528) (lf 14429659287)) (node (lf 1098981675118133396) (lf 9298023796645367906344) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9224371956933029675210) (lf 1004410478438940684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 1098999268176199772) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 1080943082922672144) (lf 1319063) (lf 1319063)) (node (lf 12953559197) (lf 1080981565829988396) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 105014366765092) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 9002677717688710758412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 1062930883168108564) (lf 4630683653)) (node (lf 3825541157) (lf 8855220865286147522584) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 9150666030031676768320) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 107764957872184) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 1116982327987077144) (lf 990883183661088806) (lf 11745222795)) (node (lf 3154485265) (lf 9150449837458353291292) (lf 3154485265) (lf 3154485265)) (node (lf 7852499027) (lf 76972189384712) (lf 7852499027) (lf 7852499027)) (node (lf 2007157) (lf 1044943978019749958) (lf 2007157) (lf 2007157))) (node (node (lf 10738671766) (lf 1117010366271782998) (lf 8707773033276978577468) (lf 10738671766)) (node (lf 35737953558553) (lf 9298275998224501112872) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389402717) (lf 1044957718492545036) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 76969572139016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 819734302119346192) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 105564793733166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 990882084351082532) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 7231889365801174908940) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3228009) (lf 9002947938064399990804) (lf 13355901063)) (node (lf 15570641060) (lf 123155503644696) (lf 15570641060) (lf 15570641060)) (node (lf 8191291231262545068174) (lf 123159664394326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573168874) (lf 134148203995192) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 114359947894924) (lf 548908) (lf 7674692304856976687146) (lf 114359947894924)) (node (lf 7583637521) (lf 783718697226567720) (lf 7583637521) (lf 7583637521)) (node (lf 135804116164807) (lf 111063492804616) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 1062960575552520266) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 9002956971651933814852) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 12482723884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 81370236256276) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 936838887815544840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 119856431841296) (lf 12953329809) (lf 12953329809)) (node (lf 13222035588) (lf 8265105211006091182126) (lf 13222035588) (lf 13222035588)) (node (lf 7047274567) (lf 882796792805621798) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 7305757406889440149516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476770955) (lf 3219847) (lf 7674611236765148987428) (lf 11476770955)) (node (lf 4094009387) (lf 9150566928849641881624) (lf 4094009387) (lf 4094009387)) (node (lf 12396644407632502292496) (lf 1008923970718318668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8855513644349823500462) (lf 1098983325056270396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182728842672787832836) (lf 13087752250) (lf 891820483057057848) (lf 10182728842672787832836)) (node (lf 133603213598867) (lf 7084369471799921393704) (lf 133603213598867) (lf 133603213598867)) (node (lf 794649) (lf 860268902083624972) (lf 794649) (lf 794649)) (node (lf 136905775554793) (lf 1004423677276291154) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914386137229) (lf 92368640737296) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 14362001452) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958095008) (lf 945837291984273428) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034753) (lf 120952453529608) (lf 8658034753) (lf 8658034753))) (node (node (lf 10773348921001831055364) (lf 9298167898639304491024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829174317131) (lf 9150666024534118629430) (lf 58829174317131) (lf 58829174317131)) (node (lf 108807751488355205487820840) (lf 860285396771553322) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227973) (lf 8707773006888699510796) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8707809035685718540300) (lf 155653)) (node (lf 1026913085091496068) (lf 702645109854011416) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291179273090748661770) (lf 12482871354) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 882798991828877354) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3539325) (lf 909817289648832548) (lf 13624369291)) (node (lf 59926403964965) (lf 9150666008041444212760) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573265) (lf 1135026961187029068) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584194665) (lf 909834889686761540) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537345173) (lf 12886237248) (lf 1044942872669356088) (lf 10537345173)) (node (lf 12013838485) (lf 837761894768394280) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278219) (lf 860278797688422412) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712106216) (lf 1062964968028889170) (lf 16712106216) (lf 16712106216))) (node (node (lf 8117288054694580748428) (lf 9150341744470226436112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 16912449580) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1044916484390510612) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 936856480001851400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3293521) (lf 7453250299084138692628) (lf 1335443)) (node (lf 8486322024707295297670) (lf 927825091356885016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 10939924496) (lf 8707745998485074772004) (lf 702640716170477700)) (node (lf 3154436111) (lf 7084333436405832597532) (lf 3154436111) (lf 3154436111)) (node (lf 133605361344659) (lf 9298239996915272777818) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 1098986074036666436) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 15033983072) (lf 1099008059235991608) (lf 14429905047)) (node (lf 30239992635415) (lf 1008898681950797864) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1004413776973873164) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1062977062656868447) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269903) (lf 7084333429808762830864) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 1117024657037197356) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 882795693293994020) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7231862344203410636812) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 7748515297854340235284) (lf 11074183301)) (node (lf 57727112224777) (lf 8855256894083166552088) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 15033172044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 111063492804664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 13087506460) (lf 8707908129171172032550) (lf 1187857)) (node (lf 4362461201) (lf 123155772080156) (lf 4362461201) (lf 4362461201)) (node (lf 958557) (lf 90166329114632) (lf 958557) (lf 958557)) (node (lf 16712114419) (lf 1099000917913403462) (lf 16712114419) (lf 16712114419))) (node (node (lf 6107144219) (lf 1135043453861691459) (lf 8707854098070271393852) (lf 6107144219)) (node (lf 35737953443865) (lf 1008901980485435436) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369933) (lf 1099000914021089292) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527037) (lf 738671705165299720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830169) (lf 8264979093723850162192) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 8265006131814288850990) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1062939679261450276) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 8707628891700623392780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3244397) (lf 9003056024455457079316) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 1008889885857775640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412365) (lf 131956025983066) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 891817742196850748) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 123156241842220) (lf 8707755008982864412714) (lf 10134659219)) (node (lf 63225610002451) (lf 92364077367336) (lf 63225610002451) (lf 63225610002451)) (node (lf 999917328870719638) (lf 115455096930312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1099000918181838922) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 6198808649475800924176) (lf 9002956974950468698186) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 12885426220) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 882810540257738772) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 1044926379994693640) (lf 2023663) (lf 2023663))) (node (node (lf 319523) (lf 1080943082922934288) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 837769591349788726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 945847187588923430) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 8560136003903971360780) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 6272631656766815633428) (lf 155655)) (node (lf 100617059377319) (lf 756688303235072024) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 1135009369000869946) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 945849386612178986) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 24740957921293) (lf 3473791) (lf 1098968476816965668) (lf 24740957921293)) (node (lf 4094009381) (lf 7084306414808068325404) (lf 4094009381) (lf 4094009381)) (node (lf 123159329751184) (lf 1135039055815114828) (lf 123159329751184) (lf 123159329751184)) (node (lf 132507192107241) (lf 1004417079266902084) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 981890282822516800) (lf 936859778536783928) (lf 1237015)) (node (lf 16443220133) (lf 105564391079976) (lf 16443220133) (lf 16443220133)) (node (lf 138003542139091) (lf 105012756152332) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615890572) (lf 837748699420786704) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11658900736126696652828) (lf 136347495530540) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892581) (lf 1062972117538930708) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1062977062656868360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3227987) (lf 882786895388934164) (lf 872488965)) (node (lf 22542605918217) (lf 6715398552731947221016) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 1116998268757835840) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906726059) (lf 909824987639660594) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771571798148) (lf 1080953530431176720) (lf 8707809048879858073636) (lf 85771571798148)) (node (lf 855780147877691534) (lf 837755297698627612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970752647314) (lf 9298276029010826690656) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 1004413780866187334) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893641) (lf 16912769148) (lf 8560172059089269456956) (lf 1677893641)) (node (lf 135801968320663) (lf 8265105207707556298792) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 945832893937762316) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 1099005867393450088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 7895990169053459496976) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 819750794793762862) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 909817291058266148) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 8707601870102859120652) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3162467) (lf 8707754996888236507156) (lf 1105927)) (node (lf 57728185999369) (lf 7600923333064909127704) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 117661569302606) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016382146554406048989228) (lf 120959097602104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957257) (lf 100066497314860) (lf 909820588183715882) (lf 5435957257)) (node (lf 3020234769) (lf 981870486714155036) (lf 3020234769) (lf 3020234769)) (node (lf 958485) (lf 105015306240008) (lf 958485) (lf 958485)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 6420151563962208682000) (lf 7453376426261984362564) (lf 12550643867)) (node (lf 11511056563710617518104) (lf 864791188308672556) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 139103322218715) (lf 860278798225293332) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703804) (lf 846758097832804360) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805813401) (lf 7896071233846752313360) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 119858445107246) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1099000915631702052) (lf 15906676901) (lf 15906676901)) (node (lf 3326257) (lf 909804095509299212) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740061028098951421956) (lf 3457393) (lf 8560036937906308562980) (lf 9740061028098951421956)) (node (lf 129205167022219) (lf 8265069170114444247064) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 138553498501216) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 990896933999181884) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 878307492130979886) (lf 891816085010481208) (lf 12013723795)) (node (lf 12550856883) (lf 1116985074618040360) (lf 12550856883) (lf 12550856883)) (node (lf 794711) (lf 127556167467016) (lf 794711) (lf 794711)) (node (lf 2039929) (lf 1044949469739343952) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 981890277923356716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 882798990016725000) (lf 1958079) (lf 1958079))) (node (node (lf 1368227) (lf 9150512881256066826256) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 9150449851752004452406) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1004423674323501094) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 7674728317161321299980) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8707601874500905631764) (lf 1204357)) (node (lf 127005875314855) (lf 7895963151853741735960) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 8855446063959214129210) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9150666052579048063144) (lf 1044940128319766570) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 80999653353768227677749252) (lf 756694357259911184) (lf 7674692301558441803812) (lf 80999653353768227677749252)) (node (lf 7315365933) (lf 8855193845887406506012) (lf 7315365933) (lf 7315365933)) (node (lf 131956429430928) (lf 9150666037728258162766) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919587536) (lf 990899676537126980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268893331) (lf 1135012670153392192) (lf 1062963868517138488) (lf 10268893331)) (node (lf 134153036513444) (lf 8265006128515753967656) (lf 134153036513444) (lf 134153036513444)) (node (lf 138003407855819) (lf 1004406080392364044) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 1062970471157170268) (lf 16980598971) (lf 16980598971))) (node (node (lf 778267) (lf 927820693310373904) (lf 778267) (lf 778267)) (node (lf 12685107357) (lf 1080977167783411756) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 860280998322323492) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 6936642381429482881036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 945837291111645204) (lf 2483134469)) (node (lf 7046766631) (lf 783709903146827800) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 8855401031261475225664) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250155) (lf 1062954527366152242) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 963877532842246168) (lf 765703199876530214) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 105563585773596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 958547) (lf 120959097626716) (lf 958547) (lf 958547)) (node (lf 16846315699) (lf 990900782491205702) (lf 16846315699) (lf 16846315699))) (node (node (lf 87971199107220) (lf 138551552344140) (lf 8707755018878469062716) (lf 87971199107220)) (node (lf 1107989974220062870) (lf 9298167911833444024360) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398229021) (lf 1004423672578670604) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672121417788) (lf 666609712007053320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 9150368766067990708240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 7084387489496965791790) (lf 1564847) (lf 1564847)) (node (lf 7852630117) (lf 945846088077295652) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 8707610877302113878028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 9002920916466635718676) (lf 11208351879)) (node (lf 127554691580068) (lf 113259898847256) (lf 127554691580068) (lf 127554691580068)) (node (lf 113813078204559) (lf 136353267253326) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 129755190755384) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114358941237388) (lf 107215269134380) (lf 7231970447087142141994) (lf 114358941237388)) (node (lf 7583670289) (lf 8265105201110486532124) (lf 7583670289) (lf 7583670289)) (node (lf 7852302357) (lf 107758515421192) (lf 7852302357) (lf 7852302357)) (node (lf 7986798647) (lf 1044946177043005514) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 83572547584016) (lf 8707773037675025088580) (lf 12550627467)) (node (lf 32439015923739) (lf 1116992771199516716) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295962) (lf 860285395295158292) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056891) (lf 765702099425329160) (lf 1056891) (lf 1056891))) (node (node (lf 10805780625) (lf 9664299024) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 122606687027238) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359031) (lf 1062926485121597452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033517067) (lf 3252619) (lf 7231889378995314442276) (lf 5033517067)) (node (lf 1053944578863022218) (lf 8855401009271242670104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418129) (lf 1008919572671742028) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 1062954528037240892) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 1044938474622779448) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 783718699239850024) (lf 16308986035) (lf 16308986035)) (node (lf 6510272537) (lf 129749620613128) (lf 6510272537) (lf 6510272537)) (node (lf 66528306077753) (lf 1099000918584492112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682645) (lf 6715371526736136437776) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026797) (lf 1135012667535654956) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 936830092729516052) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067521) (lf 1062942977795899400) (lf 8658067521) (lf 8658067521))) (node (node (lf 10773096719422698307588) (lf 9150548910053085855760) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 9150512902146787754038) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 1098983323579875366) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 7453376395475658784780) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 6567806583544469602324) (lf 1204359)) (node (lf 6715398561535624495238) (lf 783709901133545496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162635) (lf 113262583201856) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621449384) (lf 1098971775352168490) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 81000834017453136398098436) (lf 878297594512916496) (lf 8707709969688055742500) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 10469343260) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718264915) (lf 8855446079352376918102) (lf 7718264915) (lf 7718264915)) (node (lf 132506990739664) (lf 1044957722250641476) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12282159251) (lf 14362894422) (lf 1062970465587003448) (lf 12282159251)) (node (lf 134153036398740) (lf 11274911784) (lf 134153036398740) (lf 134153036398740)) (node (lf 8191345281055680184474) (lf 891817738975625228) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1098999263142862940) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 1116971880478507024) (lf 1319055) (lf 1319055)) (node (lf 16980123837) (lf 1008926169741606956) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 860290893927120932) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 6125057699778824273932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1098959680723943444) (lf 4630814725)) (node (lf 2751766537) (lf 9297942723055982067736) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 9298276011418640646208) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 107758515421240) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 89620667007004) (lf 1062940778772758566) (lf 13892706443)) (node (lf 7583686701) (lf 10469605404) (lf 7583686701) (lf 7583686701)) (node (lf 7852417093) (lf 105013292728328) (lf 7852417093) (lf 7852417093)) (node (lf 8121131123) (lf 1044957722384859206) (lf 8121131123) (lf 8121131123))) (node (node (lf 10738671764) (lf 1080987066810892384) (lf 8707800054874742849596) (lf 10738671764)) (node (lf 66524816023607) (lf 819750793317302316) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 1062926485121916940) (lf 6510321693) (lf 6510321693)) (node (lf 139105067245789) (lf 846753699786227720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 8264961079325340647440) (lf 4362346525) (lf 4362346525)) (node (lf 12953567420) (lf 864786791067549742) (lf 12953567420) (lf 12953567420)) (node (lf 7852564517) (lf 1004423674189283364) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 7453250294686092181516) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3260777) (lf 8117513229723985657876) (lf 13356032135)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 131955757547606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554371817700) (lf 134155384815672) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1204243) (lf 1597484) (lf 8560136020396645777450) (lf 1204243)) (node (lf 7583834129) (lf 819747494782402600) (lf 7583834129) (lf 7583834129)) (node (lf 118211661586583) (lf 111057050353672) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1062960569982378058) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 8264825971336519286800) (lf 8707908145663846449220) (lf 33537050976269)) (node (lf 103916399648939) (lf 102259682132012) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944732) (lf 122605479067668) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 1044925280483049480) (lf 2056439) (lf 2056439))) (node (node (lf 15100813457) (lf 123154966773776) (lf 15100813457) (lf 15100813457)) (node (lf 125357547602052) (lf 8855401021365870575662) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3309881) (lf 7453331359479384997900) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13624254603) (lf 3375485) (lf 8707628904894762926116) (lf 13624254603)) (node (lf 3020251149) (lf 9298140881439586730008) (lf 3020251149) (lf 3020251149)) (node (lf 12396716465226540220432) (lf 1117010363385823308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974385) (lf 1099000917242314812) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 102265520750650) (lf 909834881834975288) (lf 86321931657363)) (node (lf 8929061901273685835922) (lf 100066832859176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 991257) (lf 666609717040283660) (lf 991257) (lf 991257)) (node (lf 136905708437736) (lf 1044950575089516626) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 121506572181645) (lf 756683907336044560) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 14630469676) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714698912) (lf 1004418175557320724) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657969249) (lf 127550328602632) (lf 8657969249) (lf 8657969249))) (node (node (lf 10773348923200854310916) (lf 9150666003643397701648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 43435877294091) (lf 105565599039546) (lf 43435877294091) (lf 43435877294091)) (node (lf 13282160193960349040680) (lf 105014769418282) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293509) (lf 9002920912068589207564) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 9002956940865608237068) (lf 286725)) (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 99740291233316286277107722) (lf 117660227125306) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132506789404841) (lf 1004410480452206634) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3359103) (lf 936838887815708708) (lf 13624500363)) (node (lf 33538124898317) (lf 756690502258327580) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178595473) (lf 1080987063388209228) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194641) (lf 909834883244310596) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876933) (lf 13087801408) (lf 1062957271447273528) (lf 10268876933)) (node (lf 16443138213) (lf 8264979106917989695528) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357895706) (lf 1004393985764278284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939732) (lf 9297915697060171284496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 119852807847980) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 1044957719029415956) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 1062963868517138440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3342673) (lf 8117333085738890510356) (lf 1597587)) (node (lf 1384489) (lf 1080947480969183256) (lf 1384489) (lf 1384489)) (node (lf 59929625469003) (lf 136352327729216) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 882803389875388466) (lf 16040960235) (lf 16040960235))) (node (node (lf 79174300680324) (lf 13087408144) (lf 8707755005684329529380) (lf 79174300680324)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 9298276025712291807322) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 16107462768) (lf 7305793462074738245692) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 1080956277062467624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321755) (lf 936825694683004940) (lf 6510321755) (lf 6510321755)) (node (lf 70926889558077) (lf 1062977070374420584) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564827) (lf 95667175669776) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1135039055815114796) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1004410480049553444) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7305649320498383061004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 8117450179329202356244) (lf 13221666949)) (node (lf 3825541129) (lf 9150404799263056248856) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929432590) (lf 16107044940) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 122609103093816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957193) (lf 963877533110681628) (lf 6936777505910978658346) (lf 1140957193)) (node (lf 7583834159) (lf 131951865233436) (lf 7583834159) (lf 7583834159)) (node (lf 761877) (lf 122606552645640) (lf 761877) (lf 761877)) (node (lf 16980549875) (lf 936859779543466058) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107389979) (lf 5756068777307456864272) (lf 8707908141265799938108) (lf 6107389979)) (node (lf 66524816023593) (lf 1080959575597105196) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241755165) (lf 860277698713649172) (lf 6241755165) (lf 6241755165)) (node (lf 139104664395965) (lf 747678904554258440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346513) (lf 9150422809263519252496) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 8855301942174068244526) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1062972118612672548) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 9002776796880513089548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 9003074038853966594068) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1080947480969445400) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 138553095848026) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 909830485197799484) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 131952334995500) (lf 8707908131370195288106) (lf 10403094675)) (node (lf 63225878437907) (lf 927833887449907240) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 120959097602056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 945870277333106768) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 702640709660016656) (lf 9003074085033454960744) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 105558217064492) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 882786897200971796) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 1062940778772611080) (lf 2023647) (lf 2023647))) (node (node (lf 352291) (lf 1116971880478769168) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 105565330604086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 3277117) (lf 8707709956493916209164) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 738671706507608084) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 6715371531134182948888) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 8265105217603160948794) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835899561) (lf 1004418177033715754) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 3506559) (lf 7231970443788607258660) (lf 42333143965709)) (node (lf 3020201997) (lf 92369446043676) (lf 3020201997) (lf 3020201997)) (node (lf 131955422773392) (lf 1135043453861691468) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107217) (lf 945863686705791044) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 1008911880586788928) (lf 990902974870536248) (lf 3691192343)) (node (lf 16443220117) (lf 864783492532666408) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439131) (lf 76972189745164) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1044956072647655516) (lf 16980599027) (lf 16980599027))) (node (node (lf 270351) (lf 864770297587662864) (lf 270351) (lf 270351)) (node (lf 12953559227) (lf 138546787221548) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 1098959680724262932) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 891794094777892884) (lf 1409359877)) (node (lf 57727112241189) (lf 6862972505321892069400) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 1135012667535753280) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 990896933328093234) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 864780748853870616) (lf 8707854084876131860516) (lf 5301739535)) (node (lf 1071961176664260774) (lf 8855274910680699322396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9298276037806919712880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 945864786217418822) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825410069) (lf 16913031292) (lf 8707746011679214305340) (lf 3825410069)) (node (lf 855784546461073558) (lf 9150548923247225389096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241869901) (lf 1004418175020449804) (lf 6241869901) (lf 6241869901)) (node (lf 68726792364093) (lf 1099008064269221996) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826967) (lf 8043564121643404345360) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 8264961095818015064110) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1004413778584485924) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 9002749775282748817420) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 9002902902068126203924) (lf 2617319431)) (node (lf 128104447402149) (lf 8855301930079440338968) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967751) (lf 119860592590926) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824868412175078228012) (lf 120952655151160) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697059469) (lf 102265520603180) (lf 936842186350592042) (lf 114908697059469)) (node (lf 7583670313) (lf 1116978477548535836) (lf 7583670313) (lf 7583670313)) (node (lf 7852499013) (lf 12818251784) (lf 7852499013) (lf 7852499013)) (node (lf 16980549861) (lf 990902981514461258) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698127515) (lf 6715299469142098378768) (lf 8707755023276515573828) (lf 14698127515)) (node (lf 11511308769138242289688) (lf 12214255660) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890977949) (lf 1004393986301149204) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054572732) (lf 1062930883167813640) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805813393) (lf 8265006115321614434320) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 860280998456541222) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 936825693676175372) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3482023) (lf 8707610890496253411364) (lf 1138699)) (node (lf 837765199679471754) (lf 9150512885654113337368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62127843434513) (lf 136355548954736) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 990895278490615868) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 11678277678) (lf 909830483788398648) (lf 14161207443)) (node (lf 12282388627) (lf 1134999473395957800) (lf 12282388627) (lf 12282388627)) (node (lf 991319) (lf 127550328922120) (lf 991319) (lf 991319)) (node (lf 66528440393785) (lf 1062963868517261392) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386186381) (lf 9150287701274697891856) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 1008911876090232876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 1126035162746568894) (lf 909820588183601160) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1400995) (lf 9298086833846011674640) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 9298023804341949300790) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 1044940128051331110) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 7748515293456293724172) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 9002749779680795328532) (lf 1335429)) (node (lf 127004935774343) (lf 8264898033328603856920) (lf 127004935774343) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 9298167921729048674362) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 1062954526829281322) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000833945388945089052676) (lf 89619861700624) (lf 7748479277853414228004) (lf 81000833945388945089052676)) (node (lf 7315234829) (lf 9297915703657241051164) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 9298239990318203011150) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 1004423676336767044) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893319) (lf 1335372) (lf 1098992666072973368) (lf 10268893319)) (node (lf 134153036513428) (lf 8855301938875533361192) (lf 134153036513428) (lf 134153036513428)) (node (lf 120410684874907) (lf 882810539720867852) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 1062970465587028060) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 981863889644126224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980091067) (lf 1117005965339246636) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 1004396186398179364) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7231790286609372577804) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 990873288056438804) (lf 4630618117)) (node (lf 31338833174537) (lf 7600842268271616311320) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 8855446067257749012544) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1099000916571226162) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 1008895936929988632) (lf 6936741474914936373286) (lf 11745239183)) (node (lf 3154485289) (lf 864776895462899740) (lf 3154485289) (lf 3154485289)) (node (lf 679957) (lf 129755190755423) (lf 679957) (lf 679957)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 87971199107220) (lf 1008923975214694486) (lf 7748542341442337062972) (lf 87971199107220)) (node (lf 9076653868811560468630) (lf 9150666016837537234984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1044940126306500620) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 738667307118723080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 7084369458605781860368) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 8264979110216524578862) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1004418176631062564) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 765688906225369100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 8117504222524730900500) (lf 13355835527)) (node (lf 127554691580068) (lf 117657945423896) (lf 127554691580068) (lf 127554691580068)) (node (lf 131405532684431) (lf 138552290541646) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416036) (lf 129757338239032) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936836693155233932) (lf 360483) (lf 7305757423382114566186) (lf 936836693155233932)) (node (lf 4362412049) (lf 8855446047466539712540) (lf 4362412049) (lf 4362412049)) (node (lf 1761367) (lf 122608700391432) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1044946171204460618) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 684626313297985552) (lf 8707800059272789360708) (lf 14698111115)) (node (lf 67623924949035) (lf 1135007169977434156) (lf 67623924949035) (lf 67623924949035)) (node (lf 123160135155868) (lf 1004400583371014164) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056863) (lf 90163711868936) (lf 1056863) (lf 1056863))) (node (node (lf 12953329817) (lf 113259361976336) (lf 12953329817) (lf 12953329817)) (node (lf 11953940561512599404548) (lf 1080959575597350958) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 860290894061338662) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1098955282677432332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 7305676355290286866468) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 9150548914451132366872) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192721) (lf 1117005965339246668) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 1062952873400983612) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 864793393975787578) (lf 1062952873400696888) (lf 1220629)) (node (lf 102816619585683) (lf 8264925063722461151272) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885273) (lf 134153237331976) (lf 8120885273) (lf 8120885273)) (node (lf 8121131065) (lf 990907379560972370) (lf 8121131065) (lf 8121131065))) (node (node (lf 103914654638221) (lf 6862945479326081286160) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 622636) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890896033) (lf 1004417076045676564) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034801) (lf 107756703383560) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348923201055662114) (lf 8855446040869469945872) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1098969576328912934) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 7674755338759085572108) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3178833) (lf 765693304271880212) (lf 1204363)) (node (lf 8486322024707362447522) (lf 819738698689380376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535388921869) (lf 117660629778496) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 9002857874867945439268) (lf 86321394720907)) (node (lf 59927477723149) (lf 85767007600668) (lf 59927477723149) (lf 59927477723149)) (node (lf 63228026183699) (lf 9150593984532266614870) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 1062957277017636932) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 14631067738) (lf 1098999263142838328) (lf 14429642899)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 891789698409218060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1099000919389798492) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 1134986279256424464) (lf 1564833) (lf 1564833)) (node (lf 139101174472861) (lf 1080983764853276716) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 846766896274964516) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 7231970434992514236436) (lf 10000375941)) (node (lf 7046766629) (lf 6863008534118911098904) (lf 7046766629) (lf 7046766629)) (node (lf 59929625468941) (lf 13825065036) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722712141) (lf 122608700391480) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 837759151358033948) (lf 7674692302657953431590) (lf 11745222791)) (node (lf 4362461225) (lf 113260167282716) (lf 4362461225) (lf 4362461225)) (node (lf 5570600981) (lf 81370235961352) (lf 5570600981) (lf 5570600981)) (node (lf 8389599349) (lf 1062958376529264710) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269787) (lf 1117015863829921888) (lf 8560235109484052758588) (lf 1269787)) (node (lf 31339772715033) (lf 837765192095219756) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057741) (lf 1062972117002059788) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 882782497342062600) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6509830173) (lf 8855256889685120040976) (lf 6509830173) (lf 6509830173)) (node (lf 106115624304800) (lf 7600923345159537033262) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 1044940127917113380) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 7674611223571009454092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 891803995751956615) (lf 3309929) (lf 8707809040083765051412) (lf 891803995751956615)) (node (lf 32438747504683) (lf 136349643374616) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125265038) (lf 136353804124246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573168868) (lf 882810542942093372) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 3422724115) (lf 10939367468) (lf 8707709972986590625834) (lf 3422724115)) (node (lf 11215908652483279650832) (lf 837761893560320040) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 135804116164759) (lf 122609103093768) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 1062972121162809418) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 8855121781696298680336) (lf 8707773038774536716358) (lf 51129237020685)) (node (lf 138001394393267) (lf 981886979388424236) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553499295900) (lf 860290892853379092) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 1062939679260966920) (lf 2056431) (lf 2056431))) (node (node (lf 15101075617) (lf 131951059927056) (lf 15101075617) (lf 15101075617)) (node (lf 125357547602052) (lf 8855446057362144362542) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 909832139229970470) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7674692288364302270476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476787339) (lf 3391869) (lf 9002776810074652622884) (lf 11476787339)) (node (lf 7315234859) (lf 8855446045267516456984) (lf 7315234859) (lf 7315234859)) (node (lf 12396716473473078771728) (lf 1008926169741606988) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 891820491177246788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268876947) (lf 927843788759089210) (lf 936856480001851448) (lf 10268876947)) (node (lf 12685041829) (lf 8855256902879259574312) (lf 12685041829) (lf 12685041829)) (node (lf 8120967193) (lf 1004384090159480844) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437736) (lf 1044950569250971730) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 121508719730837) (lf 7600815242275805528080) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 15033172012) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709957996704) (lf 990873288258060308) (lf 123709957996704) (lf 123709957996704)) (node (lf 8657969217) (lf 129749620293640) (lf 8657969217) (lf 8657969217))) (node (node (lf 11342749829) (lf 9298239956233342550032) (lf 11342749829) (lf 11342749829)) (node (lf 58829979623499) (lf 864793388137316410) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282196222757368004648) (lf 860290894329774122) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342661) (lf 8560226075896518934540) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p31449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a02947c5cd243d49a61e99268a4af07bc92b523b83a248ea8e4c56f239147461d991d0902b010c40a528d808e0f7a43bc66f0d350ac610e82230bd60ac23ebc8770fad4a2e02a81b4a51319bc34b528783aa0362942c1d707814a0e32886530b51055e0ab91bca50301742f883f4a4ff07c438a870f05f949f605f80bb005149ee1d986df02320cca57ec2cd059e2742521c4b5099a1324822433f867e290c509833b15f9290e1a28a42a4f31c4c2a8874e867f292c5f3833f161912ae1e984aaa4ef0ed405b91bea4eb1634056527383d6179c9128011044549c62e086188f571fd43d5515b83aa04ca825c71506d52fb62f3861895b313f427c84ef14e52aee33586690b5129061d98119065d283e5208abb14220cf45074abb86920d0c57d4a4186960d041a38a409563179c30a4a51a09612dc8ad44ab8d6e12aa523ca51148d2a8e5f68abb15620dd455144ab81e612aa29cd27115b214e456752718a7a151c6444c0387a218dc2d44bed98062dcc1bb8b6286db0ec41b64b0183b215ea3e4c7e90f912946528834506762c02528cb19067e2fb2523ca4714360ce4528526f81d612b2936cdbd096236da935c2fd0052099c0aa836ea4d315b42b784a6a4cf17bc2f5876e85d307a41744c0386f60e04601526587a603ac25552638e2a0db2616cc2d159e0ddc605526187a612aa521ca430672292a92fc5db00a217fc034925d90be1e5e41e8796a2f71da43b3917aa4b707b42f3821e877f0ebc0eb839d077d0dbe1d8836ea4b30ec438a836ea4af18dc0438274a4ab154c24a42b3876a0aca8c4c3af2311494e9298fb904fe3f9a929c29504f63f128bfc29322fd49462d885fea49f0abc926c6770ce616a2925c1e700e20992924c9d5157a02345bb5247826204b47c94f698196033479d4c8d9ed204b480f4c878eba1c0a640cc81191a14ac6434f8d9ece08d47c6524587621aa43568370a48706640d18134a483079c03a82648ffb20f43fe523f8332068c09d47a3907a1e8a22ec56b090a02e422e523d83be0f0291dc39f078148e63ba83baa46f158c3be84770ae948d60ed83c0a4670f1421785b707ad48c62da872b0c9d48be2dc862303ce01c48e982630f8a1ec2916c5c70b8242927c2c6871f0948ae8b0876e8f9f0f3c2b8856f07e908160ee82048aff01d413140db90f21f3a06ac0db033a035209ec56b03be15fa09cc139033604f2914c0f3095d019601983d700ca489e3c887f8a44b171c056522380660f5a910c5c7243f0104056521d80fa104290dc14f0296104290cc56f0cbe00a40a481b4a42f21043d3c8810f4d485608d813aa2c31c4438785a8a2af076c102c0b701b102b60f58204815302a400980ac844307b4110515180fa104a7fbcff722ae48548a84ff79fee109421190009fef458421e8ff687870ebc1e152158856108c7f651af8ae2030c8d7521380fa1052908c5c1241f18ac32c520d8fe2211e4248846a41700fc8d38028a41304640eb813aa40f1c340a38358a40b19a43b752038ada0ec438f876e87bb011c1ee520183be0f0a0c6c0b703b6034a0c5c18b033206328f0c58b23c2193a0fdc5b303f547fe2ef805307d147f60ea813aa3f708b48fcc1f923ef019c8fac7b30f2321ec3c851f38cde1a628f8c1e30f6207ea8f7c7150edd47b60f181fa88fb10dc23e51eb90ca1ed223ec0c90d0611f28f4c24503f1479e0168437019202628f2c7850fed478e11f827903f1478643188791099474e0f1803523a5477e0bf855ca3bb078c14081fca3b7073409b51d9814605ac0b981b4a3af0f5c32791d58ff6219643a8864a3a70a740fe51d18dd20494199480d901a21e43fb51cf901a21e43d851cd8046004c1ee51cb8d1a1dba8e4c6e9024a139a8e3c6fb0edd47163368698a38706740cd82b30eca0cd28e0c62d0b52008c13a51bf8cde0aca8dec7130a3d3d0e8de8291051e3d0a8decf37052e3d7a8ddc07b014546e62b5857ea33710748cd51b787a218dc0438412a36b40ac186903ca3671c741b551a781ce03940da47bda34e1ef28d8c3cd0b960f728d7c67908b946b61da82b0a35715c433c8460a3370024001919aa33f046409947c38ae211723c6c78d0f85202641e8808900321e440647858f0a2002002c007000a467a8d4c801234f21e442b43df879a0f7a3e2c8790f894696401880ea347046c0da51a18012000442cc5db07cd1e263c48858a33f0d4c35182ea90071e24401519d879a174c1ee519b8c4210128ccc6f30bfd20b640888751059465e2e385d30b9a45721efc5cf07bd20561e685c507b90ab61da82ac8f8f0f341ee478b8f1620523dfc7bf10f61f1a8cac8790f79197e08f81230051196e32f858f0cb5464e090811d0051464608b811500510f061d783c0a31f1c4c0a7851ea31b1a642e0869aa3170e448c4c1d10781461e3ef888910f94616148828f04f23f128c1c1ed054e09ba8c0d0b3052e3eba8bfc29704fa437a887c4fb09f229de2768a76a1fb1a24343912098fb31f48818425221d31f6214843b21f929a65348c8909ea31f28bec14b029e10528bdc16d02ea06d28bcc4cf0972446a0fcc1e303f145de0f6859905f208928b9d17322de45d6622847713a945ce623917198d211cc4ef516f88e2119c628516d80aa01640da516b80860f7a82ec4b3098641728b4c1cb0775) (ReplayFast.packedGroup 6 0x4afc08c8301026d4c9e0ed83c2a64b0e7491a53238022006c0554c93992627e423289ec992711cc2348c92a6430ec40a681b4a63f153c2be531d829a0dba98dc6790186117a98cc07b262f18b413952598732496230ec46508e6275a30dc61b0b1a1872105c04f04154c1633c9304a62b18d413a53138e121cd2988c7e302c54c3e32092baa61b0494274530b85b60b5457652b18ee64ac2984d27d05654c1e1e983d10a394c1606182b2a60705340c35301a35e495c90052ff834a1f0a608c70b0e12304297ed2b902c91f8e3d487e2a577050c38592bb02c94bee95c8732a5f31e2442752f5841a0abc156876525e91e2e3c58406a5ef083415992f583560cd2979c407088948060619200a5e302643d087fea5df1e243fc52ed808646c296ec3b125b94bae0d280d8a5d317b41f952e7829e153c0c452e58f521fc2358c6b10dd54866050921886b7050c1ad52e38292052c0144839823613a21adc37f06b5206e41c881aa4b3053492c52e18136193c3d08866a5bf1b843b7466787f2199c22252dd8e320db496dc6b10edd4b663c487b28f171e2c3d652d78e3a0dba96ac1cd02754b4e389854d0ea14b460dd92cf06fe16d2967c5430ee615d2966c75f06dd4b2e0a1835b8e160d6a964c62d04e13efe1478fbea34715bc8d147ed90d21fb291bc10301fa00a28f1c77d23c648da963c04307b54b1615682b30ce609d2961c7bb0ffd141e38683f90a0d1b5638f85228b6b1c2c0a183a90a861dcc0df8563107e21043ef87a710d20d6c1ac816302ca1cd439985b500e2188c35180df011e193443187c501b6213413182e90daa199442852c183aa034a95fc11906654af601f80a485f71c640a882fb06e14aee39a92b98f56221295bc19d035604d295ac11906694ace3b9853f0c8e4ac68f18574a55f179c11052ad8b960f62955c1d30aa615f2954c1d323714a9e0a78520a54b17c41f952a38e12141a8f5d1eb0c9d4a660df9298a543056438f8520a53f03e40b1529d816e46b294dc55324454a6691b921702c94a5e05b9204a41b48342ba529582860592949c07d015549ae0b292170ae9493e3898520a47307742bd522f83ba46e2911c1d30af5481633791aca40319e48d651fb8b8a0f628f8c1ab0275478e39a8869108147761d79200a3b307441e151d78b8218528e1c1d70785214e0cb8852a38319b434a5169a376028c05d82ac95fb19bc15747e58fca212a2dac7330b6a1cd2528c1f124d5291e2dd91f0912300fc8ec488f878a475a158c1ed056122361da924e80cb0f14032488b806247ea444ca4314a122060f791c090ff0b2c57e47118e22481243dca0f148d21e61d3923890eb0a74917486f878a488a2bfc6250afd21660cf91c290930f1c42c483d8b7a47720fdc1e303f520ee2d991e283eb078c0fa426583ce0992131c1e704c510261e484088aeb158c2ba43e3878e0f8a1f4c3c707d10c9e1d5832684170794105420983ca0822202c3c9080907de0f181f683fb078c0fe42eb83d20baa3fac3a722d10eee1d383ba87af0f141eb43e5878e0f921f3c3c707cd12861e584a08a0f159428344458ad211123f9c7f50fe51f963fa87e4832f21240cb47a990921ea240ec84910391fa6424883a8f9b1fa43e647bb8fd21eea3d0c7e90f411e663f487988fa71fa43e94833907a20ca412c83d10491e7e41e879e90db21bc4364869910221fa41cc88110711f8644087e090a32224428478791121e1a41bc889106d206644488188fbf22243ef47d591121f52418c86910611f9e43487e68fb721a43ed482390ea208a408c87510211f2e43a87ca8f3b21d43ce482190f62082426c87910991e0e43c8782905321e4414475b911a1d6a443c8910eb52156445875a90a7223c3ad4851910e1d6a2c5c8510b15213e427858a909b21342c547af90aa162a3d6c8530b15065e3d781968f0f1eb40cb400f8f0e003a3c1c783001d0d661d4835886b70ea41ad45098aca1422223c569088d100e1e48402880f0f2420344018792100282ec4cb20b9055e2b68156a4e7093c939504b8762412a8dec56d23792c062b58b00980707bc60152638762498a937c3d324dd48b62e2922ca46f072491b52418c4a490290dc3d1243548761e8921ca4531adc914521387a2484a8e9c5b923a5481e1d49206a2a30f448a851ff878e47fa1eec3cd07b945ae1e6916aa37f0ed48df51b3876246ca8c7c551231d0abe1da82ae856b0ed415a44618ae21182137c1ef04dd09ce0f7827284e307bc138529187a245aa28dc56d0a350f6e1e683da87b30f341ec441787a2105a208c3d10821103e1e8840e88b715c422d44598ae2116222fc57108bd0cc61d98330866b0ecc19a433787660cda253c3d3094d0dc61d8837086d70ec41b5436987620da2111c1ed0445087e0f6821e844b07b4112427583de09d28c1c07f230512be1e984ae89530f4c254421d83da08721f9c3cf07e513ae2b784ea89d315bc27444e78ade139a197c3b3065d0cce1d98332a3170ec48c542fd83e20bf213bc1ef04ed0fd61e783f487e30f3c1f843ed879e0fb21f7c3cf07dd104e1e88412882b0f4420a44ad87a612b2271c56f09c513962b784e4877b0ebc1de457b8ad615ea291c56d0a45147e2b6851e8a3b15b428e45218ada14828bec3d122f915e62b585788afb15ac2be5281879e)) (q (ReplayFast.packedGroup 6 0x4ea62ed805100624ea40fd53b780624e3a9d7c5db275d4ed601887b103f54ece1d883b50c6e021c13b53b183f24ebe3d98789275b1a142fe538fa71e1ffa9d4c7b10f721ecc3c28797273f1e241f4806909ee17fa9ced2611e114e6607d83d9076a0ecc2c6822500220f6a530d2d90bf903c69c58c7b01e229829cac4ff18f54e3e3dd81faa717135c53484f309ee29929c4c59708254e162828acca6ef110c4f1537580221f1a9a4c24503f547d62cc82fca3d700c40fd4df589ee13fc4f849f593ea258427a89f89be347d40fc494f929e0cf44a94def84de37ea6f4c7971bc704b4034461d8c3a314423489dc9bbf0ecc1da8dd98be201741124dd79bae1be437b8f289baf394c3798e589b270ecc1da840f082235362cb801b0449234e31592128ccb172c1ee40fb8cca353407d88d286af006c05240fb86ae37a43328d4d01f6133c6c94dd3807e37460be92929b9f04c4034435786ae37bc3328d4d1a0a376407d84c91b2737d418793a91ba534162e283dc99931ee43cf809a996311248db435786ae378c3328d4d0966234e3d18dd886af4e646c985b30be60d5c3328d4d0ed2234c1ee8dd9007a07f43dc87fd07ae13246fa86ab0e0649bc368850b0e86377c2118df087c7176c1f148d38cca35349cc8d930b660d5c2c8926f0a16377c3d18dd9007a07f43dc87fd2732364c01e85b307ae13242118df50b9237c23d1c04707b51996332939c8de3142c909466589963764325c5cf07b10e96342864a86af4e646c983b1075e4e541ab8dd71b9e0a141418df11a0a1d240c083a2871b0ecc1da83af17560d0c51840fb9ba64e646c980fb1bde090c1c683af15c203ec9cc8252871b4e641c68d9281f74e646c980fb071b4e3c1abd3991b264e0c9c9937682cf010c9d740fb81f64e646c985bf1bb216ac1ec40fba732364c0b38039075e07f43db87e706ae37d42e183a501f619941c68dd707422a6a332d3991b2600e40fe87b510ca19946eb815d1a0a45ac2658dd88ccb1d143a38df11bd24e142a3864e874b1c8c07dc3571bea4e646c98167007207f43db87db0f721e8c1d286650de203ea428c6ab0da11bc62e181672732364c07c8dd3096e378c35586d10dda0d3c1208cc88ccb04bc6e943a581c2037c6f183551ba10d5e35d939902ce03dc18c83550982378a1aac3b1076603cc35b82fc864718ac32a41679a9a4e246f893991b264dd41878df50b7a0c8c0b38d05053a47aa191c30f1bea0ec41d787230e520e8c0bf8de882cf35349c48df1270a4dd41808dd1061e37d435193991b26374c1b98cb10ec60ec41d283b30ed20ed41d7808b02f64e0c1d18dcf0e960a142928b4111a62d645a68a9b06ae0d5419181670f4a4e2c2de81e30de20d0442881f70cca4d229c4d3991b264e249c9938f84f2373a9c4d38926ea0c3c3b483af27171c045b95389a6ea0c3c6fa86f71ba54dd69ba8dd107620ecc07482fd0d6e378c18484b51be947ae9c293991b26474c9c791eaa70b188c9c58dcea6eb4e646c993751be216e46eb93951ba608ec0fb87b10f8a4e7c9ba8df11bae4e549cc8d9307620ed41d78d05006a4e245a08b591b9e4eb49c582c927094dd69ba8dd6a75f17043e35375a72a0ec41d78b5927264dd29cad3991b260a6c1409394a75b4e646c985b923a64e2c3dc87b50f3e21949c7809d06fe193a9c7c43d1bb217149c75385a732364c8e987b510ca16e4325864d0e5610f49c28df497d730ec1a18beaa74b121c06c539f87620ebc5ac938326e94e661d883af27324e0c6e7939f274a3534182830b1ba2375c9d5c35304f62d629cfcdd307724e7c6eb53a98772375a9d3c9d305762f229d1c3b1076a0ebc9d153a581ee4e649c18dcf1ba606b41d8819f076a0ebc664813302564e8e5248a3104be28829c1c3b1076a4e0a9d0c04923394e669cc939f86163534186939d899a37d29cccdd71a0a4e646e981b1033e0ebc66480d30772031c4c7539b87620ebc5519397020a28a29ccc29f050e4e529cbc3b3075e2d565b9833b16a94e566f88dcf27270ec41da92c8a7231a14326538f887a0f746ec538d80e2026a9c5c3b1076a187c3108277010e377a9c4c3530c46492a9c3c79d0f694e169468dd8a70701ec13753818bb601441f4537f8ed21c0a9bec5db24a14dee2f283f2a6f31da438053779be20a74682537586a6373a9b9c6ab24dd4dc61d4870b10a14dbe3ea87eaa6db4b0c0fc536b83de07b415753698c221a5a96dc6b525b51cd63858734a6cf00e40fa5365811e06ec0b253638b9e45aa2bec1dd091215f29b0c1dd091246e29afc62d0ca94d760d18522a6b7046c09a53598eca1a5a9abc031048216f49aac06923ea47b29a9c1590e3e147a9a8c0b3016a00a2089c6d702260c9a965c38704be4b2a9a7c38706fe2d829a6c54302c94d2e84e823d1f054d263dd87aea68f150c95dc37f25754d169a2824b047a42229a2cf7d047e3d5a987c37f261d4d0e1c792c4a41701ec0f7920aa68301ec055533f8b1e184a99ecf7f025a40ea99dc343021e1b4c1935339852e0a447d55337852e0a447d053359faa0a3c8455333a1620a3c8045331a662448437b9166a6631bcc37c9124a65f13e452f532da4ae07bc291808302a609d42d08028941714ac50547098e124ac2078c4ff14d103be07880ef03694cae38592b2a653) (ReplayFast.packedGroup 6 0x9ec173c12b144109de9cc827705ce16cc2d88da285cf3a642df8dbe84ef4e6407d82e726fe09dc41e8e9890f72b6c1628ae0907b394c41e824119d920f6729803d1bbe3aec3b491ed0f621ee43e2879719da01440348cf30252360c41e86ff0b921b2c184830f1c6639cc9c9865d1c2a18ac1a9828124823b5241ece5307660ebc12d887a84ef03ec9cc937f05ce1da413b86ed0dfe1b2c8fa93b123ea0ecc1da883d0bae3c0a65cc5970ca920f601e91ed0f660e2e3c4925084ef03ec9cc937f05ce0e2c8cc803d04ee47b43d98789107a135426784bd0d76377c1d983b51972175c2ed82251c8235ac75a8eaf0022013400e935706aa04a418a817f021532e635d8a479bae494241ec2e726fe09dc41e48498bfa19f432c483d9bbe33643798da884ef00f41e281e307620ecc1da8227048a087410f8a472776004400d858d0b2e333413b86a3199620f43d88785109a1894424483d87620ed413b8ccb107a07f466882830cba32e41d080aaa3334e649de9399233207dc9c982791c0546663d9878901f6377c9cc8e7f0bb646629dec24519a54ec607d8ddf273239fc2ed93b10f661e242fe867d0cb54ec68f6803119a50e2e07d939926fe0b9c8fa838b10c21eec8f681f7007a00e47528d6527260c3c9d4ce030502397a8fac243048a333a1c5c0fb2732377c1c58e7f0bb617f407d939926fe0b9c75285c90cfa38d436387430e8a397c32c8ddf1cfe0f1c0f187630762069c1d983b50b2e18ac31682251d0a1484701804d003a01d414084ad05fa334c0fb8e8f1c4a00c43d880e30f0538d62e486d10b3e19521c5c0fb27324dfc1738ddf007a47b43dc87b70ffa1f9c1eb93a91d824e4c7048e351ad60c2418791f51c56399475a83530502151c2a2838a9c6b172425f84d11d5e3ad43558e34a75303ec9cc82e726fe176c01e91ed0f721ff41eb87970f621e149d493b0a77316349dbc5970cb14ed61d883b3276703a417e53b199ee47d4673842104b621229d4c05127714dfe1738da326fe13246e491f5098636e29c7c62b22a14d560198cc2a3eb17241d983b50e861b442cc8f0384b6087a76dc5c91c6b1d0c3684def8996351a6d4c03d1bde47b26c9c05100d1362667b86f5199d33ce01c812b04824d5266dc0c700cd18fe355926485cf377c1738e7f1d32368c74f85db19a6091401893b085cf0b9c6ef8d890d464f0c31f8da91d7e336c122938e99b7377c75f93a9277a336c31193b31c1118fe9e1863f1b86364c6794def8f661e249be4d93807a176c35181e9078a014412293b5276e1e1442683d707ce133c25e844107f63c547818edb0a16364a31fd3c30c7e1aec3b687690d2e366c37f86850dea31ba31fc6a307620ecc1da863f044e091410e821f277a006c2cb862304ee332a6c4c2e71b1238cc1aa84bd1df936266ef8d891c560d5425e8eae9b1337bc1aa8d89097a3c0a6c4ca47044e0d5431f84bd1b65291e1d883b3076a087410f801d23e918fe01e81e30bb60f148f68a470f721ecc3fe878907ae4df42fe86bd0c7e2132173cddf07620ecc1da82e7279237bc6c4801d05fa1664356821f1d4a3b0467b8dc91e5e089c0198e349b1337bc1d983b5043a089411385d71b12368c74f93cb27814ebe028812b00d136261d883b3076a08942cc82fd01d20d546ef8d89275e3abc25f8d6a9b133c0c25f8d88a75f0ec41d983b5044a166417e80e9043a089c1aa93af1b6612fc6a353af807a38d69d781fa9bdf377c1d983b51c4a38ac6cc8e35007a37bc10e822703f6089c9d74def9bde165c01e83b1076a006c13b8ccd1bf609149d7828503f137be01e83b107660ed410f8225044e006c9d781f9050a37ba9e5cea51b463a7c712829b0606397a9e4ce991e5238cc1aa83091dfa12fc6c142e785ce3a649e1d3c319d94f1e1d883b50b2e175c1728e15278b01ec13b53c39bbe3aec0288dbf007a3c8c1d983b5047a0a440fc87b10f721e143cb87fd00ce21bc06280c7084634dc76a807d277e089400880a6a77f165c2eb915108820f9a5f2c07101310b9e1738be5277e334a9e0c68514c207da9dfccf32752336c9d993bf0c46332a9dfd3a919b64ef4352803d07660ed49df8227043a087c424801b0b2e338c3c284150fee142c1eb843919cd4efe01e93bb27630a449d853bda75200f41e293bb03d2213c3d788030f76212411381fa9093377c1d983b5043a087c026801b0b2e336466d8413088221229d4c29127514eee6ef85db19b14ea6211803d03fa4e7e3dc87fd07ad2f9666182e783d2377c1d883b3076a4e7c1138245043a087c6d18da91b86013400d85970b32175c1e2803304ee365431182e51b56104c22088490f0a200c3fb884f10de1a949de8db285cb188c1e281e907620ecc211807507ae1fdc426878305ce0b945f2539f9bbe4e7c73f8da91d7e4e3e01e93a91d56108c9c783d6a75300f46ef93b31c120a140fc87b90f661e5c3c4868507660ed42fe86030bae089402684fd00d14e7e9d48da31b864e7c9dd8daaa73f00cc2ed805108460f5c3fb87ff0ff21e143cc939ea77700cc2ed8051078e07a49d98d950c464eec42f87ad0bfe1a7c3528db3277a0f5c3fb87ff0f0a1e641f484f700d14ef61d983b5087210f46dc8d010a1601f42568415003a165c11253bb8066176c02888090f2e4ee61f484f100d1))) (q (q (ReplayFast.packedGroup 6 0x33dc187838987660ed41848ccd0bce089400e801119a20ee4668810b02b60e241a987d119950ff65f38343184d07d613083b3076a496c113824f1bbe39fc6d18cd3006216ec1fe81f484ef09841d983b50bce0894026925b044e093c13b8da319a63594018812b00d21e443d981f50b7709e43e88e0284ef0ecc1da925b044e377c13b85bf007a132c65e8d6b23da0ff63dc87970262364a13bc3b3076a496c1278dee80c709841d983b50bce089400d804d0022496c113824f04ee018c1fe84d51a8d0ff61fe8131025e32f21fec5bb007a47b43dc879700d2135465e40639b46334c6b285bd006204ac8f687b90f2e018c06280c7014e345a13bc26107660ed42f3822524b6089c127827707fa368a24dc17d01490ff62de8cd3006247b43dc87970036013400883fd0262018c06280a687fb16f4669803123da1ee43cb804d1a2e031c098806284ef1aec1d983b50bce089400e804d0022496c113824f0b7609dc26784bd1b72339c77b803d06aa47b49ab87b902521e5c0858067062a031c0bd8d30871b031c68043398c560b9e2e082e58d26196213bc3b3076a179c112801d009a004492d8227049e16ec35d84bd04ee0b940bf8339007a47b43dc8797071a0b9c671438d862a0d5466d8d2a867336cc173c35506290b960d6819f04c909de0d6819f02fa099609d810a84c30ecc1da85e7044a006c026801124b6089c1278ddf1b3638ec66785bf007a09940fc87b90f2e019c41e80c5014a0ecc1da925b199e093c6cd803d044e377c2df826503f21ee43cb883d04c205f42618e4c84cb09e43e88dfc84c30ecc1da925b199e093c6cd803d0b7e179c112804d044e35646f487b923d900169cc80fb04ee0ff419c8ddf0fa20b9c11382611cfe334c132885710be036c3cb8e031c760e340178d6506223a94182830b1c4a001472f42659bbe39fc2ed8e3b044e0ce42ff85fd0dea1a14679426185ce089c3e88ddf07620ecc1da82610d7a00cc524849b1c8237f441e85db00a2019c06280a7015201bc00d801f00fa0894722858d0b2e166431282fd1c420b9472a865d0cb20e8433e8e390bfa09ec1a988570f8a099224dcddf04c20b9c35e8a4900660f1411387d107620ecc1da838d1c12079c3d7806900da013406280c7044a34742cc85d7014e126c00f807d1d820bf475586f51c56189492886a325f11ebe3b4812b1ad60c4437f8ec10dea0c2c9cb827b1cc90e361d88769075e01446c9806702560e3437f8307062235546a8830d0f5e357a1c6c12907660ebc1c6939719b30d0c1a48b4c871b0ed41d782d105760e345e44a4983fe0b9a41ece411a1a014466d42e787660ed410e801105cd1af63e88ccb07620ebc66786bd060e33341868cd10f5f0ee49d546bd999e1da437f8cf71b121f4466584d5197a0c2c668827b27350b9e1d983b524ea087a130c79910c20984019803b277632f466783111b12092492842618f3221843ff87d11bbe0f5c69b8a49044e09841738e4119da176c2fe867d0cb619643a1862b1c9a108472242e79492089c3cc88610fa206b40cf86bd0bb64df42fe830d062204cc33e83af0d0a20f41dc87af071a332c6a882bd05cd20f673a865b0e86357c2688e6c8f5f0ecc1d783b904f62d341a193a28d7b1f446ef8e09093733640d6819f075e0c341888e65107a35aa130c7990ffe0f5c1d88769075e1bfc13086bd09363b0437a84cf09aa3ad46b5830b02fa2a8c732449b8f321af4430878f0f0a0f142ed937d0bfa1bd46c4867d1c3601440f3868507d2353426b8da90cb2189403a859f109a1e0c24d80dd27391af643083c51cb239046fe8ced0bb64df40f385fd0d7a19f43d7861f0cb1098643083c5076206c40cf83b501a6360c72c8ccf1c8237f468685db26fa079c13e80c70d7a26344c482610f5d360e0d8819f01a6360c21e84251a9a36a47608cd91c121bd413e80c7133936a62ed937d0bfa1bd433e920f1dc134de1d983b51a6d35367978d4d1d7d360e68e8d411a9b1bd49be4ced9caa39042ed93ac87fb0ce474c83fd07660ed46768d378b1a080410f4ced9b523c8c3e88e151bbe3aec676805100660ecc1da8a49044e394c03380691a9a0314063812b1a6e360c0538305003601f47198225278e3b526d4c7d11c2a33b401985cd14920ff411385cd1ca635346d48ddf1d7633b4028876307660ed40338069018a04ac05480a71b0636fc00d817b062208943a78dd78b2e19721fec7d11c2a394c6a68da903ce377c75d8ced00a200cc1e283b3076a1e3c3cc87ff07ae0ff4112801b015636fc78784cf09a23ca41888d829b7f33b40d6819f02fa06046c181331ce604ac1dc93a287fb1e142cc85d7277e0f9c1f48ed507f60ff426b884d0f06126c06e92611df936a667681ad0362067c1d983af1a6e034c13e80c7131e262c1dc833b1ce6252c18581329a9b33b40d681b1033e01140208d83026634dc069812b04fa031c4a54a4987660ed410e8a3f802202b23e8c3b107660ed42c2c2711a9a09ba19ccda91d3216dc79183392726385219ccda91d3216ec7948ddf1d7633b401985851ca633b40d683b1033e0ecc1d78307061a0c447198e731b0604cc1a9812b01be292451f82eb06721f443cb8d929b5316b42d885af19e73a7c6698ea5035a067c1d78e3b2726380c18683111cbe359441ec1330772) (ReplayFast.packedGroup 6 0x15b42aa4a07940e28146f787610ad615b42ab855514ca298c24c8f0124d21aac1d0874c94cb15ac2b685550aae3c9c3b08a651d3a29ac76c842b1a7606049b1874c94d715b42b88411081e004c2c787c694cb37a42118ed8940f15b42b88d991db2281c53e8a7107f229aa503cd991db228143a18def0ad61d9c2b88a650dfa281c1fc8a6d09e629ba503c56b0ada29e46f787670dfa281a532cdef0ad61d9c37e938a941715bc2b68d20941315bc2b6857107da0fbc2cb801b082d281e2798a7a940b3c4c5058a830ec21d3c1d08a090ada2814503854114c528162968529140928262b5856d141229e429a8a6495073c4c2b58e331e2615ac2b68e4494173c4c2b5856d1c8239245058a8314f2150c53e4a838a5a14dc5414e498d8e49a47244e419e2606840d48e41030e36ac724c4b11e0139062b5856d07423904722ca790a7629f2720c56b1c67149c2988a829c570e843a74e158ec20f740bf928d0b961d326f7cdef0ade3102704cdf50d2d37be6f785710ade31326f7cdef1db215bc2b683f918b137d60d981a10b9645ac0694def8ada15c420784111bd2163c00987c71d3937a62b68571243a366469d843d1e4d377e26a84bf1e5a36a47804dc98fda1cca6dfc59f0cb936e615182089b6703ac2574dab8ade15b46cd4da98d5649a26cec1830aad366e07584a89a430f4c9144d079a424a046834d998ada15c46c4c62b081d360e2b5856d0e9215526bccb8f171214ac5c34d6b80ba4a926afc39724c5282e5038a0b1411356697785fc9aab092c9d649f59bea27d26a8c053041135362f283f0999316f414c8cc903f9003600683d89a8f1c4c28d4d418c5a197269bc62d0cb1347631584129a1b18dc20a47af8b5a1ebc96c81f880931eec8e9400d80860124023802b002600442e785cb0b8a12dc0064cf7886e1a0c326447d80e610ac04c400d99ee003425a8f50801b163c2d5858d1a1a347400684b5202e4154122829d082607e422087b10f721e144128d09209e112423e905a9a6315540a7855e905315542af84d7829e148a006d067202a414c35082451a56105420987b10f72140c220878510521e5c684904d07e6112426b90590942032400680669a3b347425a90669a5709148f54d1d9a3a12d480b4d1d885618840398245053a07e43d887b90f6a20043cf886519f6101c8f380990136193432784410a0614c4062815b0cfa1c8c247855d20ad343625a8f9a99f701cc3108cfa9a13176c02883e69a03188c145924a99f710ac2024cf7896e12d48324cf3887a0f5a676c6cf0e99339e042808706dd338e2c7858d08920fc400d841299b700d40188f3e99a3007c0554cbd845207e260bc50b24dd2ace5598e02982716fc01e81fc95f74e0c7014ab3854600121aacc13182e14b4559430381f6368c6cd83031b3200141908d9d000a081c1d983af04620ee41288afa86070c0c1878dee860713246e440fb81f632f468083551b920c0c6cd8d9d2706291c6ca435581f60d5465e8db3097a368a65ec30519a2336c65e8e3a99b7334417f830519b6345c72f9383148e380a66dc4d519f6357c9c18a471aa1334617f83071a8239ec72c9383148e386a666d1950411332e37f86f5154532f626a8d58949338ec523c005076a0ebc13d8a4681f70d5407d85bf0b7a3a3c7528309096e35924f5c01f002a029a3dbc01b014d095e00a801f014903ee12b80fb0f6e0d544f547b78996095e68b8005076a4e0c701827905462d0a07dc257276a167c18080fb1a2e38ec72f87b71c060a043db8e031cbe00141da83af148f0a8c1dc8b4081f70c241aa80fb1a5612f46a047b787620ed49e24339899212cc78440fb807e00f418080e906120d5411591ed06721edc3ed80fb149212f42678e6b148e3bda524c03d045647b43db87db007e3c2473d84b91e36291e0be810b02520ee41a7422b800a08ac1168cce86731bb49da85910b320c241aa83391dfa12f47944339800a081c0f982510c3103ee1aa82e301f612f47244257800a08bc12b803d06720c240fd87b30f1200142ee85f3148d0ce612b8355067227ae2598d788673132c12bcd17000a08bc12b81fb03ee00e46b2938306024ea212bccd30f62465468b80050bba08bc027820904ae3a7c19c82a31c050ce61d883b50c5a4f1212bc005045e17743d98789067217cc0f98005040e06b40cf83b3075e27ac752830904ae04cc5078e3a93d71bd471d483d853a07e23f3c01f05f91ebe2ed86830bf91af6033925d0bf9175e34485fc871b110c8cd91a523410e2615d82d1178d0ce634285fa84ef176c2fe42658d36035c34480cb13d5098616482dd146107d6355926081f739641848e2080c74e7c8f6400581f60ecc1da9399000a496c127826100c609dc0fa8265007a4d52132c3b3076a496c12783891b920c3c6ce83b9071a0ecc1da925b049e179c1128011061e36741848d9900360ec41d780a704ca2ffc1a987d11b2909960cf83b3076a496c0d880d9049e179c112801d002206b4132817d1b7210e42108dc3067236aa1c6c3b9198606c40cf83af01a60e344e443898b7e0ecc1da925b044e47b42f38225003600441c4828f051a09e43e88d091bfe16ee0bd80aa87131edc3f387b90f2e0ecc1da85e7044a013492d82270b7601a43db87e7035a067c67b830f02760e222ddc1290262)) (q (ReplayFast.packedGroup 6 0x15ac2b68d4e87ff04d42d98035051e02743d98789047e1a141ff8de118e6101c77243ff88561884039855887f704d404e87b90ffa199401a85b31b5615ac2b68e531b06155c0ad83fb03ca3b3425e8ee487f702743d8828f006a16cc0f1856d0ae23a247498df91d52398c1e480730d42213466483ff07f62e4a203c6f30bf5027601a85b3051e08fc0fc400989163a32003cacd012e027401b80070cca36bc3328dcd1bbd001e09a8037005636ac32480071b6e4674749400790ce16b401b80090006001c7448df90c4210ac14b939110c62004426849d080d219e01693a1198d19266d08dc6813b025c6d58867013a192425a8f069b4346747514881861639e2324c09d0d762b3404b8dab0ad615b43248881052636840bf87490ab522063b081a90ece011418585cd015a0c141b686b911020a4c13e8e0091031dac0d9862d04e2220410882b29b5f369c18582931cc536762458ec88c93027435d8097026a06843b386491b9a10946d7830b078239a472386ff1b39373633281a11b4e0c2c1e0830b1cc61aec09a87670dfe38fc6cec3b90dea2dca324c135013a1aec3b386f30dfa2e3204ec097159a1dac0d0809d0d2e19947298ee51b9a3aa4719830b0c9210941e08b670772397204ecacd012e219c6ce8649013a394c7724649852638cc32483111b4138ce6e68e15861639f204ece15084a027270ac6651bbf394c754409d80e604d42d88e53013a3bd41eb80cb25e1027609a85b103ca1ffc3d0809c9b3b371c6b7c3111e65219e04b81350ed618ec34b88671b5636743428d6e9b3b36dc1888f0c9adf15bc2b68297173612645cf4867959a025c6d5829710ce3b346d78045233a12f47444867826a16b4310842b1ade1e8443393909adf10ac039856b0ada026c0ad85569a9f05fc2ab464f900233ea2acc56b0ada1ee43da879f10ca026c327815b0e461562639c6491b563b342598a051d1129ee2ee804f0472082204ec56b0ada15c42ab849102b6031404e4a65884a3a8a504c5b323d11e2e2d981f88c9305fc2b5856d14f50996316827483cb10941eb4097959a35cc0f280971aee110c6bb808b026a1dac0d981a10ae2099204bc78b1ad200dc09a85b1084a0f5c3fd88650ffe1e84039808b0ad615b42b885570aaa38cc0ad87231b1a025c3108ddf0c911e2e3c5876b0ad615c4532478b9aee107c221856b0ade15c463984ed18e907966b98acd026a35bc3c58d9d1ad207946c685cb093f15bc2b8937507dd07962b8856f2502353c660804f047200b45048d7d03ca01cc1e48c830b5a188424f87b1107a4e846a5449f8f06127c4264d9d959a35cc3c585710ade35bc9408d4f03ca0f2409a8c830b6200dc21283d70ffa39046c686210f5a1a7c934849d1af9322634286488f1735bc0d081a901162b3c0c185710ade4a046a781e500e60f2409a8c830ad615b45048d7d0aaa360c3a38d8d1b2216b4310842b0d421e2a567c56b0ada155a566c08b034206a45668d9d1b0235cc0c28ace990715bc2b885dd0bb6353c9408d6e959f10a46c881350ad61d9c37e86f319062b3c2968c889b3b2b346ce8dab096213147864c838ada320a6f0c56f0ae217742ed8de125023ab2704c5b1048a17fa6fcc56f0ae217742ed8ddd25023a0a6f7c5dd0bb6133c6f4c56f0ae237e49408ec49b6715bc2b68db29b3b2b346ce4ddf818a19f42484d9d9b563bec25a8f1e9b0f078c0f48dbd060a38c269dc56f0ae217742ed8cf19bda4a0475c4acd99e24a345668e97170f36a42598efa959b34ec26184291b52022c2b581a1035215b4749850518fe14ec29e8c85159a06243a28ea3170e0c4414e8da69a7736a47668ed309723a22678cda91b0212c46be41fb848607ea534c7451a81281e2b68571243928169b1856b034206a42b6928d1b3904d65028a071d3a04d49468d86826b29a409a4a07940a36a42598f00940b3cb45028a071d392816502856d0ae233c469d921d1db2377c79384271c8a3c4a6efca0519e24bb469d4cf1826a29ac76c842b1e4e19946c38a69825a33c2532c48d1c12122a504c56f0ada12a4934801d0b321f3a502ca09026a15ac2b78a04941304d4094856b0ade1d9c37e8a68940b13dc9ca4135940a3a745048f13026a3992503c4d5097a281c6c34a09940a3a742b5856d0aae282469d817d1bbe361a504c56d0ad6155c2aa8def140a3a742db8a091db2188431d8073006e0a5c5324a058ad615b450285550aae38546f44e458ec215ac2b685550aae06043a64a05826a3c047228f2d09763c4a09aca05035e06846d581349c8b28140d781a1251a04d26ebc58d1bad37be7938e451e0236ac6d48d871bde3cb2722ce491a763c9c72a8f2d25da391272acf271ca612c47894e499e4e39247298f131caa3a746d48e6589723c0272ace530b92282476c8f130852022c2b781a1035215b43e3928d002a361c0c284a902be4e147804e538e86298a724cf271e5a37a46d58f010cca391625e8e9c9c83022c719c56b034206a42b685571b06060a6f7c56f0ada13542608e9d1e0246c400a84a89bd328140d781a1026d28265048f01095f15bc2b685710822103c00f859f095d2a0e185875094cb1c8c793815b14ca4b8253ec56d0ae2021c31b841694f71d1c2ac4a099bde13645048ebc940f36ac7804a05940e1c8c5028a638ad6) (q (ReplayFast.packedGroup 6 0x108425e8d811afa360c1e9922906350f2e2b688d31ae60f242d981e319061fdc3fc884d0f1218940f48d52874b001c67f809725da36321aac5b3047e175a0f4c5b3190618b411f8848812f001c67f856d0ae20d5404a8d4b03c60f2c04b8d91071604d464185b30792213c3c483a4812f04d404a8d4b0b66001c67f81e90b1e173c6b4803d07d2025c6b943e98ada15c403e8416879718843118d7314fa354a1d2cc831aaa33020f4c0951a96001c67f813503d245ac6b441e98ada15c40f48355a43a35ca0f4c5b3007a025e21183d70ffe1eec11f829103f102560c48135012a025c1aa83a51b1a4d8c6b485b11b5235f4641856d0ae248746b9862108460f2c1838d5703d21a943d687fd10de33021d2d3631ad216c46d48d7d07961744641928f0e860c1c113865b0cba355c33e861f03d21a9497c85fc871715bc2b686a10d4635f46908d5686ab04d40c48097012a1d9c37f8d911aba1bd4020856d0ae248746b983551b1a46746b4842318910d566c88d5d0dea01042b5856d251e089c1aa8181062e282c6be86a10aaa16bc64187230d824bb4439838b1ad10d563b0856b034206a42b6855b01561d2403d8d6307820dbc5514189812a025c0be8ace812f001c67f83a51b5612d469740958ec2025404b8a83012e02541aa8188874b0c446a2435586220d547998f1f0e5e38521aac3550e521cb444043559e321cac1858e708313025c04a876b0d2e04d43b383110dfe06841e181890d0a3ccc72b86f517520b4c61e418986aa15ac2b68ca5031232aa1aacf191e3e394434286f5195d06262948c80812f025400381350ec215bc2b6857119fe320c6c68d810b5a025c6c8874b0e5248746b983c90c42109c4998935190a14146be92291aae1a8c2c588651911025e04a800719fe36046c685710ada48746b984270ec215ac0d081a9061a061c6b1875107821cbc6bc8c2f07022b4204ac0070ec206840d4856d012a33fc6c0804111a635cc04b8307061a355c1b681871ac602ac6d4807b1afa354c282835304f62d7a04bc007012a15b467f88d31ae60f2494782271b0204d464185cd0ece36442d7809705fe355c6ae86ff03d21a8c37a81890742196c1fd865c83131bd42b58538812f001c04a8d9119fe01046c08761034206a40c38d63015601ec6a9836f06aa025c6ab409586220e9418581350ec206840d48767060a0db41e086ff012a34540c48d451a221bd4616409586161d843a783e9074a17340f9856b0ada025432e8d790c5a133c719827b1c3d0fa61d2830b026a1d840d487671ce20c44182874f1e3e0db437f8e510dea302c5c6837d191d0e9618585cd026a1d841d283c907d234d469d8d87251e0c4418282270e9e3c7c7188e510cb619742d786a30dea0fee33e861f25f217ea1f4c31106161d843a783a5084204d43b3856d0dfe025468a8d451a2236ac39686f51a5e141465340958b9a197431692ed01290e966cc830b026a1d842b587670ada3b4c73483110e9e3b9437f8e470e5a1bd46568529194d0d566c881350ec206840d4876705fe061c6b1836f1aba0f0466540978ec215ac0d081a90ada0dcc3968353030e1d3c1aa4095861606a43b0836f026a1d9c7038e971cc60c441828ea90dfe1d3c7148e3f0e5a0d4c37a8c18800f001c6cc8095000e025c6c88a6b099235a204bc007012a36a46be8a6b096635a204ac3a5012a001c09a809707d236ac93643e994fa365c311828b0b5a29ac6d38037087a101a04bc135074a16b40038a7d0ada15c453583fb1b56025c1ff8e071bf23a4c0f386230796213c4018411081e006c2cb87cf1d0613641f4805119ad0ffe0038dab14fa0ffc2598e0e87ff04d41d285ad006e10f40038a6b07f60f5c3fd88650ffe1e843fb87c5078a025c29285610ece15b40f380710516188c18883ff1a020264447938d0c9a213437e83a906a230440a1837f037619fc34085d902c61eac44340979b56162404b849d0d421a9418883051c6d12762d68037087a29f4707828b080f223c3918a62812f36ac04b8e9287f729ac53e83fb1c0e130c70943fb94d604d453e84070d3e36cc24e831107f63c7a203c40714d604d42d687610ece0c443a586fd0ab212bc6f78d3a895f12bc2648f1e8ab3188c14581e70b5a37e474b8ea9087e1ca44a291e0895f10f401b83c50c460a2c0f3858b23c21e742a4938c893b127426784bd1df51276311828b03ce16b47498df9093a3a5a203ca6b080d12761e5843f0e521a848f04407826a1bcc20383111e3d101e09a8a7d06220fea1ffc62303ce16b41e283d70fee1fec42688650bea19321fdc43f0b5a3aa470f803707ae0a2c31187fb10ca4e421d2c0071b1a02546e384af1e0e0e9475184bd1add0e962b68571081e163c1ee409b809e222a04bc6a50d4238a41848ea8812b001c6cc8135013a1ed4432828f0b66001c53e876b0ad615c434b80951aa636343118cf7091635da04ac135012a36ac04e87b510ca0a3c2d9856d0ae229ac207861f012e3c6478384b91d45025e9c8843d087e3a5a04ac76b0d2e04d404e87b510ca1ee43cf828f006a16cc2b5856d0ae210442ab8555081e01bc0ad87230c3e025406280cb09220e947784007826a15ac2b68acd012e001c01a83fb051e02743dc879f07fe3b7c20385570ec201cc531874d02b6026c5028a64880f) (ReplayFast.packedGroup 6 0x1c9e57782db133d1bbe3208b668557283c2c78c8119ee0ef437790b121160ee4155860f0e4e09ec617907d00f609cc15488648e4f422c85986f716e50aae5078c8119ee1bbc84583b9077a1d7c3a685930b1e1c9c13d8c2f20fa01ec2c58ad904e641bc33c82ab04622c4c58b4727a1160ee41de8ae10e4b091c7af46ef8b8e080489083b90eca1bfc8b38f211e4a0ef43af874d0b1e198467f829304f64024873807b15b209cc862867904622c4458d8b19162e1c9c39286ef161e1d6c2338ce699ff44841dc87650dfe4cc45b94cf78b8617448584c2d816e0ab2589c27b20fa30bc03d876d0ebe1dac16982d5059e30b48c4814d161e46dc4bc8b1106da42a405081cf07f206d4589865f0956148a673c86d0d1532068a385c72139283e2c785f3141e1a14581829504fe32042e88c2f210241cc03d824904e60aa41298c9e9903283c581827f052a1a142f9858f0ebe1d943a686ff190230bc84f908120e601ec37a824904e62cdc1548252990308042f987650dfe09fc14a8685077a32041248b17166e0cf41a486f515fe2864870811915b20cd2640c27f052a1a148648ad9217208d46404c73933630461628b4696071a145c04a0f877a17cc2c78c11141e173c2e890a5213a30bc845827b04920ee483e807b04e60a84154906f04a62c5c16a8ca51ebd283e60883bd0be61d9437f8a0f213a422c859827b04920ee437a907d163230ec12982a919b5283e1008cf704f61d7c3a683bd141e31cc1248ce715b2434a507c5d30be61d9437f875f0e9a0ef42c9876d0ed60b4c16a82bd059e2c0c616897915e22c640a6931d039e02dc154836d04ce06d410182ed2322283c85e9107194a3dfa67bc5f30eca1bfc1de914b21ee1bd412482011995336e16982bd1791332e59b82d3163130461de85f30eca304484e908b07721c0c37c8b72982308042f987650ba21bfc3af874d077a332c66d8c1119ce4cc45764ce7846a092485e4c118ba217cc3b286ff19961d7c3a68ad906de3044124824b1efd336e5678cdb0bee0b645b94cdb95c22bbc1bc8ade9997452c87b86f504922bb2664cfdd08463f62663c0b71983073c06c4caf884a3f9a656c07b014d329e0cc81a501a5327e2c7875f19062bac593874d185e0a5413f85cf211e41cc211842f0b16424c64f9094994b00cc0278a7b07d2019a64fc75f0896339c2094c8f839e060a644cb8b05960b34615923513c9320e5758c81964e191c59c4b0385a630b48c48b1b06fa2c0a608caef19022b7c0cc814d07823042640c37906fe2b848c48a8698e72ce41c18b16987b35641eb4c2f985e0a541498fac985f3e8c14b909c95b3163c2c68ad8985b0b4c16a8c2d0782076c4c3838712c930b658d8387151930660e780d298232bbc543838515c1302e16b8b70959f2e9c5b08acf06f246245b84b5f8e562e9a56cc2a90442006c1394ad1855209c2567caa1269e2e9a0f2c03703c92b362d68d548e1314ac3844aa3a6724cca464c1bf2699225646488948f5b17843d6464995b21922282c52d0a0920f601a883c950700e48f64667876247ba058c0b10ccd141e0a38506927f16fc49f488f8516223a504c03114112a0601e8cda94ef074c98f4a6583a64b9a531c1bf259d28160ec92148aff079c2bf47f58f021fd20c4c0f7031125162b6918e927f00f41eb493b851a09e486e4935851a09e486d48c985820aec46448cb91960ae415f88c89197232c15b88d0912b225415b88969267005c00c8aba916b16c443748b3a68a08ec1248f5c911f01c431182629117142c20a4887a58a09ba203c5b1007a101a440c6e9261921ce2f085e30edd219e2a191e290cb09442e38258909f01ec03b91ac909b007c00a80d102f20292424c14f0a3d1ae63b2875f0d722aea3e7c1a3033606123d6c6270b8216a23d5c5e907e11e8602b81b48f3b073c05a81b48e5f0b5416e8b648e53499c111811725151c8e2b880b903691b060f683cf0be24582356c8b3116a16a234fc93b09ea24fa340c6810872108c89c4681a256109c894467f8ac6159c64f41c5838207144fc4649a21e2a0488784f1193d17ee31b80870aa210522fac6710b5117663af87c283bf077c2bd45d78d5a1b422c5c07b04e916261b681a3065d14160a284af837e059224ec8090f710fee01793ae812f14142f9800707f6025c2b5856f0ada15c46d5849d0b124a042c58e83097212bc75c458b8be6025c6d5849d251a162a2c4c5f3012e36ac24e85890b1712d46f445898be6025c6d5849d000e0fec2b5856d26c6377425c84af1bd9141626684b70a0915660bd92bc8a734b648f645059bd236a424e44af82fa155a1ffc5db0bba17cc1ff800707f612bc24e84b3096a37e49b18de8895f17cc1ff8dab012d0ffe0d781a101ee04dc2ed85dd07fe04bc3b385f30e061be42b58a810ade29da24ec56f0ae2379c9408eb2880f090c8f643ff8ade15c472192811ba90fee2b785711a0d0fa68ca878e8797167c2c8865c874b01ec139438b8f32202a0f4c23f0269025e04a8007026a33fc6a580971b1a0e2c2d983a51ad200f41e587f90f121ffc3dd85c903d220ec6a943cb8ada234c6b983d70842394c6c043a58b9245aa1c5cd91000e33fc04b8d8d026a02541d28d690716164425e92691af90e2e6a5803d1b220e2c2b688d31ae616cc2b783cb07ae))))) (q (q (q (ReplayFast.packedGroup 6 0x391617f83329b9b37344328e430b8e36bc1548bd09bab37547ea827d21a538067eb8297224937366e6887f19fe07747004e33a66e422a700cd9115f1375614b827f1f6d373606a887f0712219415482011b5d34be6e683c3264e34ba6e6c2031c6621947218bd10b8e17142e182a91baa38042648dcc9c87080412d438987120b4c16a82bd1349390687e91150d0a444a71fc6cd0dfd385602c82228b1344847bf91070b12329485e4ddf848e08c47a94daf9b5e377a6eace15214936866ea8da09c6f01f40534cf7a0de0a5c7ce49b393660b5415e82cf12e521fe67b887f05a60b544bc4e3398e2080a70fd0ab052e3ea270ac27f20e92f465e882d3057a2eea322c6430c8a312a707c4f3186938062e1922d099242ca57ccaf905a60af41678af09bf34c9c6384de7a2ae31c66f38df897a32f4415c8c24978f05641b84b1798e2191c6234af9978e2c5c15c8af8846b3d4c11a8f5c9bf32c841658c249bdf489c0364de9994a42926f3c2cf05a62c326f0cc6f09fe31a26efd07d04fa3eb26eec2cf05aa25ea6eac2d505a627226e6c27f20fd371e0538d538176354a6dbc39b01511ef62ee8a7b0f7a17f26d9c27f1ea936be14b827f1f3d34463bd81c31a211ca60d28729055926ce6d78983056e26ca6d7c2bb059a2be26d5c95f057628ea6d4cb21059a277a6d0c9df05a230926cbc4fb265d274661b82b917bd0e261c489d1057226ca5e3c2cb056e2f1a67bccf710fe260a6c8c6790915363633c848f0279361e2428b029b07122c06c4d7d83ba122a6bcc7650e0535de08c91fc9ae71b4c087885286af00441ab420384062e026b7c99905b62ba20efc0a90302077a6aecd5d05860b6c4c44d69884621ba3dfc7bf0411358e6a78679091d35764b882c915b5355e227805d07e11cbe03c816f0155186e24781d923710d0639789908407080c155837306820e3c1ce839b23ba0f0c99381d70c361a1c6ab8a230d0e12540988f5a9aaf421c2498d558cf2353e4c882c91685186e5c2899116b62a7430d8b7e90cf2b8c16d89908c371c2c433434184060d0430d825b1a9e0944680cb8316ca0b1c19e8d011685353e2e290830b8613248464d4597060d245b24d11a6764dbc1dd4d01841a2d3a50fc33d143d186e3b285f78d9a183c37f434195c60aac1018d0115da17dc4cf8d111ad207543b2861b21120d049948d589a232bb46b1908b0d0a186c8444d018eca1b343804b0383ba163c2c682051a212b865b282d915c5283e6a78b1290131f0440491fe8e530d8404192c4868f0d8413a420384062c0c15585c70ba2174c3b2820106162bac37f8ba5068e1ca2101cb030556080c1e181d703364c9c2e385d10eca1bfc2e9820106160bfc6a283330e52283c56ec94b05b62832507c34306962b72394d123220a135481c4203941e2c0c1558d570b8e17443b286ff0ba60804101830b05fe2bb43948d011ac635a495f8d5906820cf45704d01a20a34047e947299a421d9437f8aed0b2635746b481d5257e1db43af876b0266490c3948d549ad3283416c8a209abb358c6ae8f7c9ac70d241a58ae09abb04b481c4d59969a0b6456e4d578402267a6aac1ab2322354e03d82ac9a9f19045ba4d4b94420b744a54d45a6162672690cd21058e0b6456d4d2195c20b0c5a04b039606283e1558a0f1a410d1e1a3834b16e2470c5134d218b8e17448b38d21232d34ee1e18d2f83a202a2690c30b09aa418a507ca0f0ba2171c3b286ff26622e9267fccff1a2b06ac0694d1181b202e433d4ccba4ba019a507c5c70ba21d9437f8a0f264e332a683cb65058e2d0a665c5c70ba208049988aed96e60b645764a0f8b8e17441008a0e993f01443ad4c819efe031c7ea4b5f96e62d5e16e899c941f1d9437f8a0f15da267c8ee83c315d2075c27f8a0c969726741648b48963740040638f8695df2bbc16482c7131d2bbe5a082dd131128ae0c080a8941f0b6c2fb899c8ddf1d9437e458984963e32155c58f0ebe283c15586ef052a09fc2c48c2f2136420483985c300f61d3413982a91456219414a827f20e6163c617807b04e60aa48358231193d162613f8295052e0ef42c7875f0eca17442e3874d0dfe43d47f290dd0b1601ec13982a9218208c45158aef0402332c19e8aff05da1622577c201162d28ae4328b1a8ddf283c15583bd0ebe341c3778b7114560ee484485c30e9a2d7c8464a2b8ebe426c2e1874d213e2e9c5158aeb0c1e1afc5d24a2ba1020ef45b88765068e1c045d246ef877a163c3af8a2b0dde170c2e2874d15de2dd416383b91696420c33c8b8f087a108c7d0915121092bbe2e186410e56344484646ef94560ef43af908907721bbc6768b748ddf42241dc83bd0ddd28ae1de875f0eca426c84085c30e9a32045778b750c1e0b1c5d48b4b067a0d245ab8a2b041a4ad2683c3bd0ebe1d942e885c70e9a1bfc6838b71174e2e9468a83b90e56448a68ac5c721ea0d1c1008aea9a230ee45b34d07877a341c1008aee9a0f19041008b1288fb1e7c23e496785b6259a680c43d162533fe2c7858d0eda329c0698723016e19ea3adc0330eb533de16882cd162d2c6e16982d50c860b3c4c392351635339e5c08b85190319045bb4aef95de1c9c16c923516e92c663208b12933f267c4c782d912e12c4e5b382d915c9267e16d82dd15c11d6e033922710dd) (ReplayFast.packedGroup 6 0x1c9e242922e8c7b4c9c062822703e616ac12882070cf619e410782a9107e1eac39390e50c7a47b233dc58f0b1a19ec6c38bc490872e04421859505be03140a08227040607cc2c785ab0b1a4c9c12d82510b8617143078d5716ca34041638b430cf221147bb8f7f043210f42118f3b22a23de2422c03103f21ee43cb806700a243ec264910a9087165416f8141040607cc06a8b0310864c9c12d82510b8a183c113858f0b562d9468082c7222a43fc5a182190cf2108c8a8910c90872dfc2358b790cf202e45a180d9058e076c5b246cf8062282431ec05123ed14e629c827685bf080c0a088430b1e1b3c33c82df230a0e2431e8b088d9f080c42186cf05220a3c422848f200121168b991dd1b411df609283348d9f080c0a0884305bf2e0416f8b09230a21142c786cf0cf218f2367c2df051e0a4442291dd22e6124c80042df908a21ac2d582270d9e171454081f90f6a1f2c3be88451aaa1a1c2e285c3076e089c2c7858d0cf60a8416f886d018e3e142648f8890db17142e1900309923fb2435d1dd09291b3e42283b7044e07cc2d582550efa1a1c34286cf0f621ed43e287cb10d6353c15082a905be223c0638f7290d7358c7ff477d90d635543be486b9ac62c6c4c8484b807a47b2423cccd0f6121166d083408d9f07e441e80311e81175636785d4908734ec16d483f9eea0aa47b3477d96f211bc4c84219807a0862393c031007a3db216dcda105b51a2e2ef8d5085b70d045c0414185b605042da81db19fd18f61c782708b6b31c429ecae1170114160de838510f112be0698d7d01a90f8657c8d2115d508669b6893e83fb00d45f2818fa70e07e20a0c2db264e05020a2c14525fa4c4a0a0cc7102824c9c16d4141840616d411e823b03e6163c0a08b71057e2d1c33c8b8b22a23dfc9a28f790b8a108c7bb41418282080c2da823d047e08ec2c782d91a4219e45b4818f25362c4c8a88a9b109615345b683f91ef1063e10185b5047608f416c8a0f1efd050610185b504760b6c0a08b7117420afc0e58781168e19e45ca81fd10e20dcc0c7853c83fb2dc415f8b470cf22e54114823b174e1c9c1b987f50fe2211c42180b70b2616343b6876b039e027c050816f030206d410c8b8b1c2a14fc85d4141845208fc11d808b05b234845b786790efa2da423583e106e60504257818f816e164c2c6876d0ed6073c04f80a102de0e640da821911d105061b98d210cf22da4235877d0116164c2d5866116ea063c54d81bf14c605a441f8841108a00e440c87a710da07f428288c90d161ec40c981410c8218f440092f287c30b64690867916d211ac3be8229047e08ec2c9866110d62dd40c783e11535212e3af874b0b86151c7c5453d87762a843f888470a7a212a438c75f0e9a1b2427c8ba4895f2a6c0df8b130a8215d442087a7095e050c1cb8b5890d71d7c3a686c909f22bb2421caa11086298a393c2bf168e19e45ca878103962e9c2c9872715420e142a183bb0fe2211c425c575108711945c54727857e2d1c33c8b95016e1e040e58ba70ed6073c04f80a1043232245a984650a7e15d4421884b0fae1fcc08987f517362b3c32f932087c3298c422886d0e4d063e690867916d211ac3be80b70cc21d940e7809f014208645898d590c8214fc345886b10e21f5c423881d022615d45b5818f0cbe0f822dac2db264e16d2474ce15258921d601c81f88e4f2c6434545b595c22baa10cc76d0ed6464c99081b5258a052410c8028888f1d7c67642db84062cdc4c1822905b60a448c2828f15b23ed216dc2db15fe19e44cf81e313362e541de91dd07862e840e8846d15420dcc4cd88e9071e0e745b08ba70b6a298a1f0c3e1088d0b6e4c18aff0cf20a844cf82cf05b6265456f8967077a47741e18999036e11ac1b9838f073a263439381430e16150c53192b1107e21043ef87a706b621d44644adfa3b2267a4c1caff0cf2267c1de91dd078606dc0e8837315fe0a844cf838f073a260c4b38adf05220a3c16a89771302261c3be934695bf25c45738ae915be1c9c2a18a6302861c2c41f929923c61f7c43a835a87c30f842744b09851a0a441478fe682d3150c531921702d12b9e4b8846f15cd260e5758b2b13062ce45848a9516620a442368c0b8e16150c9584b37933e36dc4cf8a87a31202a24b3ca87059e259a543c96505aa2a1a57fc9b31aba2bac4cd82c1168d267e43f899f15d6302c4cd4ad187e202fc1564aa380020f5a4ffcca9150a13d46514809984e08261698c6e80a7177c0298809041126161ae831892eb30945f8833b14b9219616982d513a50d2e13f90708557380499886f3052e3f4a101c2030556163c2c687651a5e37341e1819b0696219472185c71b5e0aa4568827306ba006c19982248b132f8c15d89fc869737341e181d7264e0d2c2e38f431c66091c2c481311431162612382d5026225221a5cdcd264e26cc15085ab06963d0c6d78aa31c66091c56c8cf714f617748ca88570b1225d437a91810b9e17f416a86851bd125d64c282d5166d16263b28e3e86974c9c4d986790786075c0cd91dd0eca174c2e886ff0696375456c84910eca4c9c1e1819b03ae1bfc1a58e4113660a841ce897513fe162432389e492eb0b346418c80869725d41a582cd14322cdc1a18e4515fd0d2e4c189fd0696257a4bac2d5059e26144a4834312ea)) (q (ReplayFast.packedGroup 6 0xa3c7cc4643a64e211442c877705820b541a086790cc247741de89e9137a0dcc1ce838f0ad21b4c4fd89c526e2190c385887d0d7e1cc2422c2c1059e0d048ee8b2a868321143378a5d06822114101c20305810d0699388450cde0b041a08a8505aa25821a0c66f108a0d0452e48458cde15cc6f082c105a6211456c8d9122ad2b6627f8ad89b2315cc3378d909c6701048dd4c0b98160a5413d90d29817432413f90f697e309fc8394ae9a2fe494a506d337266925661488279205120e617f825a86830b0416a82d30cf213fc4a9895907860ef423581b703a2251c1b9838f073a25444b1864318150b067198839058218446bc42c186820b048e18bf085832834160883906824c9c57448d991ba23642d44a0d85820d0427d8a0d264e2882160c34105822d0a720c5e10c2d38fe08c92bf02660c1412d42c193220b045714e339bba0d0441c936123ba1c32715c107015537a63a1865c907320e45c04ddd970613e45bf4d8381fe04ca4c5c1ed03d609424bccb3d058a262a386c97916c91ae634785788a130e5c334875f05ea360a24bc19b09cd051e1fc81470e1a481c284849705c61ae26ead21f01a904861998331024208826c1cd8306d605541394dcd835603626d7cb4916e5361e1c78d8303320f026c1c6690ebe0db41b781f105ea09cc0118aba82c715240b14d078d961c0241cc8390682341a41cd327107135f631386569ae705341ca82ed06d935be0f681f10661358e31883a49ab317843094d4f8c4e19622fac6750be920e61a08d4e8c370bd41b643418cde2e0430d814110720d02657d13b195e44ba44cd05f0966412241ccbd50eca237441c924c86830d0430d91dd0ce619dc0a08765113220e636287008c370d0430d8b5f1072352e5bd84ef17052d7e5c184fd1445186e1a0866f0cf235645af861b1a952d7e6ac84fd16bd35760a68d5e9ab347741a04d578cf2355a178c20d05e10d061a08b7e95bb00fc085434195ba19bc33c84fb068202dc5118d5783aa360a6aac20d04b10bc6178833091ab1d9436286fe9133226416e88d111aa16a26a8c4e709c6048c1f84d2f96ca0cec5a74cd987a60f3c2714b5599b22d5256ecadd16fe470c5118d2189ea2dea429c70b0286214a42cc3c3041a216256ec67915ba19dc3b283c3033606741de84e907e2006c10793429a03066c1e14cf7873a0ef241cc1d5016e19dc33c876d0eca468c41c857b07e2034c008801b185b05c40554ae185e20cca56ec66f15ba2e0217cc2f906d92b76570932715b92f560f781ed18592b768e191dd15b9226644c88970b512b763378bd50cde13ec56e4ced8282196256ecadd144d2f566b78ba0916722cc1239344968b33fc15c8bd495d34d845a28ae8969326741628b4892f333b45a1497396b20aec5e24141828225cc0a0866f19ee25e45fd4cff97aa0aec4e44cf799ee05043378979173533de0a0897315c533b6162899097ab2eec16889a6931b13a44c684e2903701fc139450797aa0ae461440b18a0e206c0584ca38a46068c27541638e664ae40b142b794660adc5094c9388ca3072644c5c90df9320e27f8b2299030ae45254c11857221125fdcbfb05960adc5dd4bfb95e60ae45864b45968a0afc5b74bf197362b8a4bcd32712f12f9611f82291ec92e9e5bf8b7908ca2dda5cdcb65172b0afc5a14a0d941a0afc50e4b75828635ca5b6c24b046608f48364b6b84f23dd25b4d1851b5d2d664e782b913612d1e4a682b912a52cbe2a892a695e3324c4f34989a312462c91d8373145e4cac51e497982822cbc4b9c60d1c8525c60478a9c90f721ec4b8897305960adc4d24973931e0afc4c4497190f625c44b982b912f121ee43d82cd05ae0b045a0487b90f60b4415d8af0965f05043378b2f168e2d2e4d382b712f52d1e0a08b2f0cde0aec19bc2cd15e504960928336965f050457189910cde0b045a14b13965e2cc256ecadd059e0b544a4488f9aa64b120a0c88f1626050259cc58917492bfe57f8ba0966f41fc13e8fae965f27dc1668ba09657260416a8ae8963713d45974b1980a24e041c5c38b00cd2c4e1de8b09873a196a581cb031f4209e47db4b03851e09f48384aff93ee0aec5ef48679bba219a576cb4b15d70af416a89b493430af416a89a095cf2b9c16a82c916892b9e4d882bd13312b7e16a89dc95b3278416a8b82959f257c1688a4e953713f46374a8186920cec5fd4723839e1c8a507d29b0cb526561c48aee931b047c25648e9841a094a447c88f11d231c45c0498385da357a4b3c1bf06f64a520a9c5210a36054c93048e9911e31c457047f58f0248343fa48c987f23082447c14110e317342e0825a90db2dfc51184ff1705210e2a98e2a907f0e24577899b18222dc21f0c3e115f234845b882bf168d18f65e88d0717010b7e52e820385a6292a0a0c2df0b2a080c42182790522050431e867903e6096c12885c3040e083c15490e9107e1eac869935700a24392435c0510bef332c13b42df8b2a0b7c2fb8203108609e414881410c7a07cc993825b04a2183c154820d21a62fc4612833d18dd18f62ca82df264e18f233dd1a7024d18f65e888428bef16540a087650bee165416f932710860b4c15e820304f20a440f98141108a18f4129867b055208341fe90d28c7b4c9c42285c50c79211627f8c268cf74c9c16982bd0cf5) (ReplayFast.packedGroup 6 0x296a3f2ca630fca0d6a007c789001d25be317844b081d07260e4896e92e7153c911496f811e1504935496d8a924a7a4b4c6c70635259e2a792a692c70a8c80f40f381e612b24abc61d13a9254607b8318929f25444a78349068626da4a8c9d312c20cec4e047a58d1a1e924a3c95112ae26b249ac947126925464b182c9058a30d24a3c95105ba251a4b1cbc105ba2f7249ac93513ed255e4e682c713e5254661b82c517bd250e6f8806884c3250c1308953058e25324a3c2c91789250e527895f058a28ea49ac9b1058e273a234c4fd08d124ce09489f491eb005c01080a491db1d7c3b28ca291d71d0c71a48ab8b92195206bc1dd0172121406b48a99286244c16388f4914703ac085489d86f22aaa44dc9ff113a226c53f489d89fe13dc64e489b89e629d2434c4190eb5017e05a805e90cf176c5664855806247e2421ca45067a293a420ca8117d520de52b84ef14bd2066440864887db17a41f647e1833634523d3c19b1b9906fe60f84ef184d05a60df81688f4b17046ac47878a9614dc63f47778b6e1d6a369c76d0ebe1dac36946618c5e104a1a0c07900ee06d2046c6610682023416087770cde470c43f477b90ce36a23bbc661068202348e1887a8ee7015c1f84337866e0aec5a5473580f230b235ccb6b1ebd19861a086611bf20b02330c341264e19bc5fd82c08aeb020c0da4341811a15d416091c31b4215d404682c10d720d041698a050cc213bc637466185a631721a0c1410aea02346ac91c305821d7c1a086730cb2096c330813906160c443a68c270c8a4cc2330d1c318490d063b28141011a07542ba8d591c7e198412c825b044a07fc00d8117016a04cc9608341250d1b4e93382248d7302342ba86d305821ae4169808d0aea470c4e882c105a60ae42ba84f917c51ae635c808d0aea470c39a86d317891cd604686b90e6a02dc94386790aea122a3b8d1911b0600a239ac08d238613e45e446d3816e355a35cc08d238615d416082bd18760a844e88e0f03aa4852330c5e10bd609622bac08d058215d43378647a3862d122bac08d1aee0754335866f028e1a4412d825903fe089400d811702660d0405a92c086831db43b580cf036a080e0b580aa828f4a1c0d591fc811b0b041018147011a3204519408da64e02320a3c08d0aea0b040a382b906824c9c27e8c3a8c87066497545758582051c15c808d264e13f4608936118711426334865c88d313ec63543f79846324c60d43a9807e02ac0e2c01f0215070649a909504f641ea0dcc5530af9051e10184fd17a5023610182c1028e058467b808d028e0b0415d820302c2258c8ec89470eee051c160808d0576258415e895f0282080c0b089570a861dc432383a91b0e2542046c203028e0b040b0808d23ba28e2046c94d058205840a082d5147633dc0e4866d146e11b451e808d1406262451a408d8cda28dc236808d0a86298c42087a712ce361c5174161968e0aec1688a30828f080c0b091dd0282051c101816103720b040e082bb06822ce40e28a0087530e1c96591870e6907164fc8773038a19b44f38af10a7e191c2ba884110d20ea44b7918b2312271c1b987348753279c32389f90a7e1dcc0e280932576361c4e341c1840605840dc820317a5058616084fd0da5051e10182c1028233dc1c486d30c861ae4168814709fe25ca0a3c8eb11da2aec3368bbf015e07043af86c7177a11a4048814710862a920a3c8eb11da2aec2848bb507521b1c5de866d177e15a43af866106f6050c07c81610f4a1f7c40c88370f0e051c222811117860fdc5e0854d0946146a35cc6430582080c67b86d3071205044d286b909fe2d6235cc3490ef6070c44d889d157619b44d5875f0d8e14244d189a906ea0eec3f887eb0fd21f7c0a389af0a9a1ae43a546438582080c67b86d3071205043af82bb057222844518abb09fe273c36385091386190c12f87e1108625a23f0c9cb0582056c1bd80a901263ee404980f90a8e3e447e0830b0e922da2369c6d3136a0b445e446d385760ae44e941b9a3ba06e219bc337134d06e667b81b9040613fc49993270cda0b0415d83ad028219843b289fb115622a44f48771157615a48ec8d8712da0f0c4e2819b25961c2c57087e1137a1b4c42a493389fe0d04101932715fd06e667b81b891e7403413f901483734c9c1a0820303720d0c1e1819b02822b9c47984ff175d23ce3b28d6f15c22aec27f88f283730d0410181b909fe476455341b99266050433081b915ce19b46c384ff13622f845ec8baf176e1dc43858569015e0eac5ba493395da2b648ec893295db056c5738933858205043b28d870c860f0c1de8d6f03360ccc57082ff12662aec01180a316052b9e27f8bde95b34764554499584fe3f0a1a0c20306820b0427e932719b5190e3188270868319f44ca8aed09fe477457342038c86080c3378a5c8407190c1a0820295af006c05f92c490b330dc16889f68c87190c3378a9a90a719bc6a748458282353a321c2c105a60d0427e8c2686834c9c32183410cde21148ee8a7e908b190c1a082c105aa1dde8ee895c8c8719bc1a086430eee47746544777a64e0b0416a8643068247744fc4643a3b24c9c321866f1b19190e3218341264e33dc33786790cc22c4c56b8c91195627dc42c81b90ad21dc40578bf9077a0eac369810f071e214c60a47318522))) (q (q (ReplayFast.packedGroup 6 0x1ed62e68da50b823a6c2d58c150ad2158c344823f051a1ed423f4c158b9a36942e08e9b0b5611d411f828d03ef07dc5f0c7b30f12209e3798602903f304c5fc87fb103e209c73085cd1b4a17042d5828d1d3615a42b18689047e11e43dac7b503ed209e3a485cd1b4a170474d85690ac62f84743865b0cfa11e441387bb182a027468c4c158b1e30d25f0c5cd1b4a17041aa8e9a903f304c5fc87fb0ad2158c7508c151872207c5f04c398b1e20045f18c379d0e30d63788c2d896a3a4260acbf91a322fe475087fb0ac615a4065847b103e20045f18e871826164426684b51ace305c7484bdf807e2f7a609cbf90ff630462628e94880312741f143558ad215942b1868908f2207c412880110be10042c3835497ff10b478b44038ad2158c217868308f1000e402878510221fdc201800307ad2f762b4856517b92fe626487fa97cb05f495e4be18d0e11e23fdcbe10ff6363c5f28ea7086210b421784191a863c747988ee30c561bc45f5c4bf1e152f963fd8d8f096e3c2c5f5916b17ca350a5f5cbe10b1e172c7988437086610746a18f1d0de23b8a5f2cbe1086e107c21a8f311dc63c7431591cd11152f8667c85690ac62f8472d87fb1b1e04ac4138799019a091c0004be38ad21594310840097c3033423d43e38ad2159c1f1424384862a0a5eec073080522d662391c1187d216e02883e48ff71fec3d18ea69047208c42d47fb916a372c67c8bdd019a1fea5efc17b25252f76218842d0832350c78e8dd31dc51fee2b48563127e1fec23d4b4788fe1ed641187b492af15a42b18b46916b33e44ab8f2b049622d24abc045244a089c67c88b5808a00cc2b48563019a2f74033804f1bee255c6a1843108f620843fc88b51e56093c9124957806603345ee8067009e37dc2b4856312ae11ec41087f9246622d47988f2b049e4a3a4abc045085a10644ab4bdd808a15a42b18793104611ec218842d0832350c4abcf1d1ba23b8a3fac5bf197918760e587f488db255c30e8c4508da30fa5ecc3b30dbe1dba5ebc66f15112f1624482049787021c6864bc1890e02dc8df8ba580ba2e923a9c3a10ea52efe30586050b512ede0a0918c966f2cdc14782791f8d2ed68b6822492e302444b84ba58be20fc25bac6e509d12dce1b19314969719bc8df8b4b055d1f8e2cb858f0c310d6e0a1835b0fc64d925b8c14326220d6a5b6c01b0176088c8df46af8d661abc3b74b6b8dc21dbc35984ea96c3133c26a901296b334748db8b55817646b25a5c0bb04e92d1e49f87fb08f12ce66a685e50ee601748df4b338bce088a3fdc8230ff52cc635486a70edd2cbe080810924f92cae2e0861296371b6c36c85a8962b4a0c36c86c30dfd2c4e24a930095ff0c243804af78dba1bf257ac4830cda1a6a206c40d08c10e7e1cf923495e3008420a44a5890e02e4660406d894a2512035c6dd09d10006036800100d52bb6315841687db17b43b7414b90e6184a081cd6b056619e41f640fd820603f41da927d036a052c91b4ae78b32184a4fec9fd05a22e92570cb7310ca30ea56cc5990ee52b362c68cb8953f18cc2074a958ebe1a5c546c6070c1a4582544c6110d3517de11e883c888b014434285ad049617da0c9c193088927fe5448a95058e2a3245dc3cf117527e64ff89f883cb16c40f24a378b7e28da50fc17d143d26d638a89b485e31b8c178483d8b7220f24fbc713165d1df6374877c85130a2463584ed18bd1eae22787aa8bc31a342f049b185b20b1c57a48bb8bd216a2145cff7051610bc21b841d1fd522de21d842d1f9d1a7e45b869f117522de4d888b709ee24da4d8c4ff09e61ab24d7c28513610a2627c89f6850b0a24142462f8c5e103a14dcb67135e2a7a145c28b083e10c48aa428b9fe210647fd4289853e0a2414d8f9e850b0a2c7d182851f710a2e14e828a94872ccc59684f7142d22264448a43099612cc8304aaf8b821962555c2bf17ad018e2df803d00c52a9e2e680ac95431a3c06a4a81816e034a2f5c5eb043d27fe4ff82bf05b22f7a4fcc9f91629286e5408a1b09e62852540c4ff163529fe212821893a701444e9428b85160a7c8394a758fc247f2235c46b188d298e4c48b70948b423c212909282af055c68e4a3da322456a11acb6d17ca08d251dd02d207a12f481a4a3998264b0c49f40e9863a03a418a4a378b6e16c48584a318b6616e42df915c945f08e46524a299452135425f911a945344242609100943f00fc4514a03802a33422f0c5e11403170430b49ff986e0b0c5e249f996620b1c57b49f789de316a223c75f0e9a111c3638aba935326a462249f588ca314a4f9cb23163e13fc50949e98d961bf24f3c5b7193d274e01891f723d91ade43780331bdd03ce35b80f293a33e0c8a3909d225e00cc45a92c32691273670f829120020a3c70f49c7840217524e0c9c1156a2d941bd8bfc93871d7c3a68447138527165aa8a2093871b1c2fa49c193820e041bb8b5a93832a741ba8aaa937b07ac0ff8028936f2d5450f8a28936b0e5c1b749b19fce437c141909c935f0ddc1c08b5c935b0dec5ff498993122a841ba8aae9357005c01080aa906f20dc27e84f118bd26a68b78c68934f351451149a58b7e0862235c46b187d268e6cb8c4492271d94683808c81d303a408548af922613fc457498987020ddc5b041fd850607f2234cd9708d2) (ReplayFast.packedGroup 6 0x32841c18b9889d7159c2b186bb0eb206540c887570d9632842e983871731115615a845508c629dc0fb86bb0eb206540c887570ace46e409e857903b2153460f8ac114ae318424bc3850ba5115663b82b588aa15942b182b518c5115e2e485c30d290ad663582b488ab0ad40ce846323720ad40d8856103ee115c598856308c61154275845907a2248c24b8ca289d71d7426d8c9288ab06c40d5856108c61dbc27583cf07d611542b189230e2e107462244eb89d6145422c4457856a06ac3b2845709d1128e25186248dc3158425185d90ede1444312ce95085e3c5a2ecccb3085e32da2e9c54925f625b2251c42d08663a8223cc1f70ac22cc4368876f0ba2170c2888f111d2a3c5c6dd8683085e255a201c5c30da10ad60fb85650ac6118c15a84a30eca100c35584e7033646e463144038eca336433881f7131a114c20185cf0f8e005c45d44038cda07dc2b286250bea17442e485c3083a174c201847918c9128e15a81f70ac2118c3e1845f09460fac0fb864b0bb218ec2b2846318ba48bc8e28c5e8c4b159448f45d987a207dc2e985c90c562bc22e9cea1099612cc6c5926f1e090d561e885c90ba50ad60fb856108c60d543e1845f07a2102c1f58497094616a460181ed056a158c2318923027a48bc4778905058a2292251cb310d561a9c0d684e6892f07dc2b184630b9e17242e1869508b6128c74d868318d215e48dc81d90a16297424b8a9a894707dc2e785c908b6170c2b18463085e209462286830af2142c2598efe88b73a8425984c31e0a142c78b435583ee158c231866d0946116c2e785c90b860d54285857918d231142ec8bff1d41176621784798d063a6a22dc1f708c6128c355876519b219c433a845b0b510d560fb85cf0ba2170c20e835508063a1c74d868308f1100e2018be31dae36b43418956880720043fb880f1042100c49f8dc086ab10740fb85c30b92174476e8f2506aa371220ec1f70b92173c20e8edd08323a82251c7651922139c22985d888b719b43b28463002e245c3e38c9f0af248bc95491b90a9a23d40cd8d7d09d2114c14541f788c61fec0fb8bcd0dc2251c2bc91b90a9a066c0ce885d0c4a0f643e1845b0eca19d4338866d1afa0f3c27388270946245c2d4485d8dc2118c8dc81d903362f342bc854d0a4a4aa49178947027a1fec2b48931110201ac4f6885d13de326427e8a7093df15a40ca81910eae1afc6188ad314de2fd41c2833b18f124c64f787fb03ee2f3437084630af215344a38569079e24c461a86e108c646e40cf8bcd0af2251c0fb85610dba125c57b850d07b2472c4134931a372067c2bc854d0ad2158442e89310dba125c28684a315761dba4f7c6e108c646e40cf8bcd0af21534917894703ee1fec2b4856113de1b7424b850d0ede35f41ec8c3f104f1fec0fb8bcd0dc2118c2bc88272372076461b49ef93da217423a89ee904f142c4138ca493df325c35f8c94883b10742178e8693db27bc35f89ec928f15a42b38c4d0dc2118c8dc819d179a48bc09e81f70ff6159c1ec8ca5235e1f0c3368946986f30dc61c8e868c4b18946524cab899a3612312c7c7008e1314312850b099a12d46bd4ca9898a1892652c4c9098a12d474a850b1d211b862b4856318a22f340fb85610ac6118c37083d317f2128c49185f51946136c1f587170b52102c3e181b10edd328e2fa845908be102c0d58b750b511b862b385630dc2316a2ecc1a30356176429146e1979a118c64886e10eca1d7c229935d09cd1b862318c9107d60f3c5e681f70ac61b8449187168dc3118c64886e109c215840d6876e993f158c49146e188c632441f583cf179a07dc2b184e70eba1b8464987c30816248c2d44c93834a11542914c9189ca138c0d5876508bd125e8dc86dd092d31e69b292e507752bc657885a898ef15942b38c58979b31746358463027a15949178c5f0ad215946278c2113b619b43e18bc3058a48045e64c5f98ca317c6214c6b88c606748dc4c5f88ea276a62ec5650ac6318a62ac1ab09d5314e28d851d0ebe4bfa36ac1590da930e620e8ea0986f10b425e8431083213547688d231ae2287c7654c3598aa1afc62b47178e2e1c6c2d44c158c823c5a609c0b908bd2fe62b3856318b52f860428414968f005c012810a838b004c0e248b58bc61b842d4485d98f21afc63b4835886610dc3e380431a65209e26684b507ba35ea411c0410145000e2b485650005207e3dd88348f6b133465f4625899a35fa2e9c62b0b51171621a8d3c88ff00dc5ee880d07ad11ee2b4856500ea189420444798ad2158c20e8be308f2208440741f78ff616ac3da85d308f61714341847f052208fc0fb447f8d061bcc66285690ac60334125847f1046180a2e2c5c50b96174c2d58dc50d1208fc379881f0c0620c442e481f8de6159c2b18501098a12d426681291e2e3c1450f8d8a8b8b172c2e985c508c6207c6e28d030d0610dc412c5691169207e2e585ab104e34f43418cbb048a2f84695447b8f6a171440f8d390b8a172c2e98dc11e4a474c2e285cb1e4a10dc2b485630f72209423d80c919dd207e96387b58b1e1fec5fc8c13103e1ed47508437083a30dc68c47b58b823a6c2e68da50f6a3464413c5690ac61a2404e80cb168d1ed62e68da50b823a6c2d585690ac61ed473087491456196c062867d08fe209442f823f104d)) (q (ReplayFast.packedGroup 6 0x6ce71d80050462059c3b68ae503c607f49b481b283c7059c71d81e903c600140d883b3076a2cf4190833b1c4a287407d808b258107f60b38e3b03d2078c0d883b315660b1c9c18b5325820cec51341e38eda0ed41d78aef03c64da463941e9800a0ec41d983b5075e2d045a68ab3064209c41378e250b3e1f9a0f1c3b3076a2d2419e897883670ecc1d78b5116ce0cf45c6416782ce4e4c5248e0282cf334c72f93931566380c00281ad033e0ecc1da816704fa09e407d8da31c4a0c2c6b281331c7604ac1908a2c82cf0ecc1da8e5f27262acc59e83af16820014669823315b6081c0d6819f1c76094419d830b02662872070c3b7136d036e44c84cb096e4562038c0452449001e00380711d2d026e349865a800f001c9d08dbc8073031c22240078ad615c40b381fd01c204d401c800719d6025c2d981e90ad615c40d9809b08ee11bc22b400781c207a409a8167000e036c74b8a071da600e42b5857125da3c640f181fd89163baa0f1c38d0f5d06ce01c83ff0bfa21843dd8a0919d5059e00380db1d2e010c22f80e181b63a5c40a800681b7001c01c85bf19d6059c0d980e10ada15c406d921d1dd63b4c34984231e3106ce0b3867d19d616fc01c813503d20ffc5308a0882cf33ac0b385bf007a001c01c856b0ae206cc06d8eeb0922031411e91f8836733ac2df803901c308f410c40db8ada15c420c921d1da5001e0038cea80e313245c38f1e800f34d401a803903c615bc2b6816701b63c7c2de80071da629f47098071047a07e43d88a6b1d2e0f143c184bd01ba12a477d400781b63c7c2de8d35047a01cc1e48167006a00e40f181f903fa1ec474b878301c23604682800681b734d401a803903c606cc2b581a10ae2034c11e80c704c63ae41e386cf026a170c06d8ed300e607f474b82eb0132107c2468eea85d7059c3cd878301c20f746c041fd807211e206dc56d0ae229f406d8e1303fa16e46c48f1884c708f40b38035007215bc2b892811bda0bac7698a7d1c260a8c13142eb847a00e41758e9708f316fc53f42eb8b9e127a0b3c56f0ae2013c0288cf081b715b42b88d99081e104478c858f002610f43e38e968073128c06d80390b920a345348e70807300e406dc2791c2500e601c828f1a6900e678f84ab01c211e424b807b0a2e151c718803901b60bac1a88544807300e42de87b123da08fc148813502ce3c622a3c07b0a8d145e28b8e968a8f0d742a2c2650945145e25584d51e3d12ae23c8d81051e34d403d803f0b75128e1488f1888f30a3473840e181c2037c23c44978d461a8423cce3114163bea22fc76b23621a5a131c07108be160c2c087bf04c5117e0fc845f0f62161c3e2826288bf211c0fc4455829e074c2a7818683ef1b74271415382a615a42b28c4f08c6115453b81530ad246e40ec8abf08c6115422f813d02a607dc35d87590ad206540c8875718ae307424b8a5488bf15342bc445788ea31d222ac5630ad2054c6284307860e0db21dfd1d101e64722171c5c30c250ad638b85a9081614820a9c45505c61bb415a81f70aca159c2b184631936054c1df845715aa116c36885cf0b92128c63d445b8d521aac42444578ace158c65085610a9232d422d866d1662115c368445b8ace158c6508c9d18f638d460a43bf82a60b8c37681f7077e3b6c2cf841d8b9219721dfc2b50ace158c0a98ca10aca326c0fb846308b6173c2e191c1193a31ec1df841c88b70ad42b3856318f607dc0a982e30dda1b44292855f07b215942b18567056a326c0fb86ab0d52135c353815319420b8c37685d908f219b464e83bf8c82116a0a9c5650ac6159c15a8c9b05c61bb40fb856108c61c4c2a281530aa21d0c63d83bf083a117c3e18459036202e46498b3124c2005412b87c70515117e2b3856303ee1d0c2a289371272270a1dfc2b508c607dc17186ed0a8a054c3a183bf0b9e17442e185d4877f15942b18567056a326c205846303ee0b8c376854502a631ec3a18713126e24e436389c30b52192c2b285630ace326c2b084630bb21b8443985ed0d2a117c64e80b908ea27c20a9c5650ac6159c64d8713126e24e42b08153081631ec2e28ad50a8e39bc2559353181e0ddc61983bf0c9112ae73785650ac6159c64d87130c7e12ac28b8d7f06da03e46078a7306ee0efc61945c58e261d442e4814f128a1aac31f85a90bea061c0ce819f07da117a2a2c5650ac6159c64d871303ee118c3a3874502a631ec25185cf252220d42e28f1682a7054c3558c5289d7056438f836c85c711542b382b50ac613ac56a82e314e619fc0fb86cb194215242a285d3070a4a1461945d3856a115433f85630ace0b8c53984eb15aa07dc3658ca10a9215142af8e6e8a8b159c2b181f70d96328435d8759032a06443ab83730e66220c3d481650116159c2b180cb13e202e496044eb88aa158c15a856705c629cc33f81f708c61b2c08291d91866174c275839517324c0415c8bda89d707342b285630ace326c0a781831ac24d8c2658e6086b33c1425f8ea085c70ad422a867f03ee159c2b184eb15aa24dc49c856519361aec3ac8561032a06443ab86cd0d961b148ec8ca10bea30cc2e986252406303c2a2887d110a1f7c3f9835910f20b8c1a2833b165a2fdc5ec8331042a1c5a2a2c7330a8a31ea312c6df17ee31ec19d85451b920eea2e9c5670ac6) (q (ReplayFast.packedGroup 6 0xa3c7dc46ad8e261d3a340cd01065d190632084b3096e40b2320d035099644022ffc7390eaa1cda2d2c019147916861b683690c6a0e922cdc0b92749164e0be807d257915763478b308aab31b43c38ac48a6f134425f9118845f17742d9822f0bfd11de23b84711325140e95e935a89df006438c871d177d13b6644865c89cb170432a44b18d96155224dc3bd05fe28c224cc75f0e9d116636f833487a710c425e8ffc87a331f47e843cf8eba1d3a1e6d189246a02921e2c681227644bc210914483271194538416592260f6a0adc1ab08c1042e05b8536804f20743f4846707f2064c9514023872a4c0a00cc3c5079e0f4c00c84e50336008c2bd8a6114d222e427e89408033220c01180191602249200cc0230c8222c449c92231162231c2d0859b0b2616943568023004e0f3400c83d3021603e482e904709624112011cad3123a13b4492816502b64d8422c8ad3123a008c00c849b014a290c490891907a2246a0adcad3123a056c277892a82b72b4c48e815b118a22c40b280230032246405291c3120e06f4393808b0a4a246c494877f0932248436a88fb261e24ba24ccad3123a140c1fc855d0d962b520adcad3123a13c448c816502b605f452189210f520f461e883d309320fe453784cb20a1229e4bc84c90966446a441c4ed123919062b985a50b2616842cd8af709f61ab20b2c3c502ca24921e2c4ed15c9059648c8ae502ca220c1e288f114de24a44538641125d0f16572816511060f4c57088a7078a2374212896c914f23ec49083f9114e1c9c48d4ae195ca059444185930b422bbc32a874311f6248456aca6f07a20f4c24c84c922c929be1e683cf07a20f4c56a48f1887a108c58748dd879a0f3c1e9915909b2453a441d361114d1ea6462891b25361164578892e82cb059448d8a6f08b223c4164892882cb2b9429288dd0a0623ec52188c50376023c58786d5125e0dfc385816515c22bec3d486bb0846220c39b48dd95ca24841fc8b0f01222372458c4f111612c3e1e783d107a63fd426c8ff895f70f341e98ae11fb23fbc18784b71f2d2bde27684f111712bc61e283cd07a622c44948641020a036a577c3cf07a20f4c8b184d922bd2b96569891c95c30f341e98adb88de3fbc25a8ff295ab454c26c914c95a729844588a6909fa24aa559c1a90edd212e2df884a95571b7c1984a9f829a0da2250c5670aca128224dc0230032126a54dc913253917161768331065e1d742e242eb8dbe0baa542c5b71ad129fe3ae870094fb0c34188818a94ef1d743a64a718a5202c222cc3cf07a219b4241845891f7153453846d587a20f4c47d86d5124129ce0ce83c294e30f441e98d4682cb023c0b244b9a27e450c25c912c9487153c5214a6f8cf20f3c1e880c308c129ae0d1819b030d29a636e8cd894c30f3c1e98a4982361392521c14f260d1c260e583790e1128ee06191aa946f0734082818694631b7c6808332945b16342cc860503c505260a48101030d28a64bd82d11619289e0e69320943b1cfc3b74a1b8b922712505d23d09291de62248d1c83931de40e44a078d5e12b24fec4870d3927c639d865493df189c314876e93db27b41f0491f923e0f024f6c99f011a0f6a4e2d24d0b5218b48d649c38c4e18b494e435b8a960d6a330d3050cc246dc15749b78d5612b22d6ca31146e42942d690a28d931b0c36485a8826f06748d640fd839a03f409b486595c227f44328b56936326c481f84c9208526c626584cd2261263650d8a4292f3440425a910892db12cc80249578c660db24a3c431006e0f5a4a2c30d0e0924de1ca91ba926305046be48858c5a221204cc0730131247e0ce82b2922f213c05340b3817202cc20948f5811a1a6a45dcae516ce0b5c4c948a5909e02aa44cc6ab06a92216132827100fe0aca43ec7431155217636e870287b702dc159400d801a0f6a424c0b90cda121c3e14847a3ca24fa41ac62d0b15209e08c8e14904b0dcc1468c2e8dd30b0434b406195c626440308a22824b1ba40924237809e08dc6e7480f92e226423fdc5db14c118ce319851108291fce2248ba48fcf182c58d47df9786480420847bf8102113420847af8a222a7a3cdc22324b601548d6473399c611243e3801100264e241f846e188920fc2367c4411a111b1e35586a38a1612b229bc20d056505960a1837f02c9051629b81448d43091436746958b821a4c32a467f854629ea33dc50b26e518962b792de8c2b0e3c1de42fda5b60bf22f5c5910ca917662e486588bab0e842e9c1cf030d0fa64208a848417014411985df00ce0fa410545cf800a08cc66145c583460db22ddc7190c35072623981c88b0717ac92d869a8aeb09bc03f85748ac3004c13745478d961c122a2c6df0e05145e5148a3a895718ac20a44a38c12183c2d4449f8cf606d224bc5a30b2a1972248cfad05023f1223ec47d161e2ef41618c2a88fb26c45558b2688f311e45c7837916b911e61c183751819038607089c488df12cc264900688bf170432a85970b1e185222bc5a30b2a19521e2c5a10b2619521c6c597267d0bbe1da866f0edd0bae308870284c71b7c199421985de0cba0fec75f06d907a6971818283c72aec34b41b388fa1ee20b3c1671d3e06cc14b827f15f6345a0d9c0051c7608c40b38e9f076a06cc0f48ab303c62b6a0f4c3b124ae4e0c742842b1a2d) (ReplayFast.packedGroup 6 0x230446281e3118e3b7c2108ea2918f10e42138e888867231c21984271d91231e76f841b1de1078e2c785a30b3e20540f148c5918a34fc2148ede918b10fc2138d249183163c2b68571243a10448e688c11d4610fc68d48c1887210ec69f48bf8c2219d6382825b062204e2338c7650cea19c445ec6c50e01227644e8ab485e323a410682f103fe080408e865f112d0c1e18683068d9b14fc30e46c58d9a1b1429a48b99512184446a85fe82ef05dc8dd48b58c22151a449c98b112522c636e87008f43016c3d04273810e18dc13945d3829a0e642e948af818200a21dbc3b717f60b4405b897a88a718ac2e585e50f8e004400983f107e6105422988950e2e1dba0d9c28f018e00c40d985f68cc700fc101c0790405009e2998663004d180e2f381ed0b86471c59886018c6a14d22f4c6030b0218021f6c02f1bc503f62f483ec8033006407e48a980322712450c01914351b2600c86c8913f0064516489780324c223f3c0190fcd128e00c84a2856b006415a471780321c5a44ac0191169078e00c81e283d300640f4488d80322a52441c01924311fd600c92e28fdb006454647df80322c523d6c01916351ea600c8b2e888f00642234787803226f23b8c0190ee117d600c85f48f0300643d6477f80324d4239cc019246d1a7e00c920a8cbf0064926462f80324a0a2ffc0191575173e00c8a508b53006444645a7803248aa2cec01922c1165600c91928b1300648c8457d8032197a014c019005114d600c85a88a5f0e1428287ed0bfd1296575858888ff11fc13c8fbe88ff41ec13e8fa888cb11948c04467a36e1f7c3178b5488cb0a3c148900a80cb16dc03243f9834e2aca1e9c42508fd0eb601e87f4845708ac2e742438b66090a177c11723f908662b582ee823b047410c439f80f62dca0a9c1531ae90df60a98e8a865f054c67042c582a63bb2152c1531dd109860a98db084bf054c69341cb82a63bba0dcc1531d8d04360a98ee681af054c77940b180320a84192927c804b0cec6884021864a04340e580d7004a0df401085a305760ae491d88a10162243c25289090826242c4fb81931219035e06b82a511cd035e06b81ef064a043412f81eb20e616542d18659118904360f881ef06fa412c46c40d7804a07c40f7837d2096035c0dc846325560b14086837504c212941cf410d865e035c012837d0372118c955810d121e2424252846512150e7e48088ff08ca23f2197d23501ad0b1646f802506fa06e423192ab11ca035c238846511ce129447042a5804a0df419282c7247623420dcc59d112a035c0f881ef06fa412c15281b9246a1dfa0dcc0d7004a07c40f7837d209600842d181b9094a0e7c20989f711f20c941ba8909121e242c538890c854b035c01281f103de0df482583250042168c46788e70372129447288e10826237c4fb8a7111c502e605c87c284c3240c47e847112010436488890908e2243a06bc32f058a1a7c15282610162243c06b810d115d02c61be8025064a00842d192ab090624242318413121627dc486852f01610cbe34f82a511420dd444b42a583e207bc1be904b113e1a7c16288f684c300941be923b004a0df419282a1253624d406b810d04c213fc454410d86fa07c40f586cb0629035e01281f103d60414189402581ae009415288bc81af07c40f7837d209600941978787118100961d681f103de0df48258021002e0cbc01288970f52220a012c32f021a07c40f7837d20960c942d380250b2a00842d1801713561ce446788d111be1e1c06b88e10826119c2be84890f8e14942a6828b11c612b43a183f9016244a41e9913688cf237c0f881ef06fa412c46783250b2a168c32c88e725a6119c471853501611ce61be89ab065e07c40f7904b117e23dc3c38738875b043491e83ac858b0b1419243ad864a0b1406281f103de0df482588f70042005c05188bf11a10a964d58738821b04340e5827b04f222c20e5c32503d607b40e58897246a094446541cb86fa0c941628cf711a104361be8cf7021904964658324821b22e447288b9118e158c0f881ef06fa412c19283ad03da234445e878703961e040a190b7218e0a9408681970fe20eec19081251199231e45c81f103de0df482588ce917307c40f7837d2096231c0f781eb11720dec83989ab0da922e645c8325246a0ae446048b98042005c05188b9117e1a7c46048bf86f61ce245cc2b906490df6192859d1172097c1be81ef092e22fc86f48b9917223662ce88c7877a0c9415c88f6917f07bc0f5859d06fa0c9412f829120e522e645f88b8918b0a4486f48bf83e207bc1b4814d135522e61be87390b390df6496859d077a07c40f78383070e0df454f88c08b3b169c2ca85a30b3a2362458c32503d607b40f79073054641aa456c1f103da2aaa44ac2bd0649224e44a83249107028c39c469fa3b20cbe0f881eb250a2d1c189412583e207b409285a70b2a168c2ce8a4115561a7a192c8ef064a07b40f78bd515fa0ab4456819d078622841698896864b23bc192890503de07b453982ac864b23bc16e8882821b07c40f6810d064a0cbc4664883924e20760f681ef15f91fa61d08a368f53228444f837711251e1e3c388bd06ee233a3c3c375070222fa1bec8d1122a0df447b477f91ce24441ba89028eab2fc484e473983d607bc36a87379f4609f483946d584f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c3d684330a4e19ac3ef42ed8cba170420e4253869a0e2491a80010c5a09c498b8083051a0a4c98c939311c60ee4010808d17f60bdc12982ed0cba15ac38a85310c5d0bb61768c2687130d3491a80010c5a09c498b801b15f20e2432d87150cb21634307814104a617541124389869a48d400093190c5a0a4c47183b9051a0e24176865887132f2415e8c3a869b00043168271262e020c9c9802111de0e242d0808d069a0bdc38a865304a615ac369c5310a6916860108611083b1c0c38285c90f590be6010875f028217fc17c86d2869b23bc1c483bd000218b4138931701064c6414988e307720a3404693a705ee3eac37a841d1f5d0bde01086070b8215ac29a42ed8b8217247d586f51f5d0006000816191d223ba000c82500f609bc1d285971ac6238c14682950e4a09cc1dc88f702c2031491a82511ebe0bb4008803f044a405418f812b069a1f743cb800085db0a5414690a9104a0ee40cc80b50426017402c8461214e0bb42b780aa85db03440ea90ab088630c45f48343149906660108029044a054417b85a082c323e4412807b04de0e942cb8295051a370c471802104a23d7c0cc82ed02c204ac80a92bd007e05ac2d0876f10861872176c2ed014616240a691db0ede1ce2176c011007e467c1124199904a01ec13783a50b2e0a541468dc30332066c0ce85a10a7640540958161039a46ec00882ec91f3209403d826f074a165c8c483c12376066400882510b420bb6176822491ef4da447b8389877a0e2247bd36911e348d45e848ef877a21ea471c8e3051a09ec14a829320e2422c98c8fa091d348d45fd48e591c608ec1238f5891c7420413c8291051e432487b93191f9123864dc89e1067a2722421c2f704da00a2420c7410b4d03b6076812687d3210442183e888b3116419a85e30c25063e2de8a8281330a3c0658035031e00d404c48df8dba354246ec913074513d627a8a1291b30ee45f748d18e2e1482277c3b109de10ca279cb8316f613cc5bf452b8a8614ac56148cf82a200a2466c12b048e1ada465d325136a2702270c4e125d1231e2e99322918b080432e48c1a5da035244ec4872389109e0e780b7084e034a448c3b3023206d2439c11b003120ee07f810701611fa60ea80b703691eae1338155259a46b23d0c5cb11511e7626d850d0a1e10cc00387aa8f2307649ad47838622452c9d084c9225d1dbe02c80550369090e8208f83226a1dbc3c887b30486427426593a1225d1dbe028824d025600bc03445f98b62176c9be82cf0bf11dae26a914a8ecf1b7c37f476199ce19163228b168e2303442b64601875e28c42ea85710c011b6e36d8131025a403a36dcf57025e3d12354c6d10db61a9c354869108651b6e57386d0800f001c3d04603800e180a07ec00701f9114e00384528abb001c2ae46bd800e27ba357c007140d1a860038a1c8033001c00c449f800e127a2bac0070ae90bf600382fc8d3f001c5b5414b800e052a1a0c007068119fe00386ae8ccf001c598461d800e2ed22eac00717b1174e003879c8b4f001c43945a3800e199a2b8c00725b515be00393208adb001c34f40ef800e03ba2b5c00725b914ee00388908a67001c3884531800e499a296c0070b4d14a600391c68a4f001c8e544b1800e469a219c0070edd06d600381b4884f001c050809f0b1207341da80b7036a289c3fa820f111d0ffe30886cb13d21d7436d87df0e9906be3d687008343001c3d083f080130e1430e40078ece0024003870107fd00260d781a10275001e0048007035e15ac2b781a10ada04ec2588648883716ec29a43ff8ad615bc32441e3853a10f44d241a98062013c1168068831325744ad84f312c104d62f3861681e327ec59a82cd1745037e44e8aca8013037c004856b1889037e0c480df01e204d206fc0090a4a06a42b681890fd2037a0c4c18900122af20c4c0090ada14b46214135801215ac2b680df18fe14c464540f1801214943b0856b0ade0e843a786cb01e1037e29d8527190902562cf85910cb1002609a80950ad615c406f841b084200240c4813501be02542b58571091610a420d8528831304d404a856b0ae2122c21941358ada15c46cc88c1081d037e04a856b0ae2037c744842d1b39037e04a856b0ae2122c2198ec925da10d469240978b96196204ac76b01be1a5c06f876b0d3602542b8856d03c6103c2b5809711963a2204bc0950ae215b40f1840f01be04d41ff867d0ad616c424680c519be00cc12585fd10be1e5c033804f00a2025a06fc0950ae215b40f1840f01be20544638e891dbe10b43498ec881bf23146928693086a3b2204ac5710ada078c207841b0852109c210809501be1a4c46288151d45037e3b585330d31025621084290836078c292876b0d2e04d42b585710b46346c746848d19ae19fc6d3809503121734020824b018a0f240d4865d19ee174c70389b503ce01d42ea802f0ade15c499183ef1d06014403389c10f1e398c3c182ff01be38a22e9c83500f6174c055467f99ae092c06283ff0cfa16cc018867f1c0e4c645e08e8300a21af233fc03104f220ec35087b10cfe025a2d1c56b0ae24bb44658d288a673a34294d2ed1a51078e0f185970b3e168c31785330ada14fc2948c668f6f00443db453383c6165c2d1859f0c5e15ac2b68c630a6631b2465cdf5091919fe8ca867e83c7) (ReplayFast.packedGroup 6 0x44ba031c06300f6106421680a9227645140fd863724ae45f431985fb06520db430185c30bad08be148828d031e0004150914706ca430c29d80b70566023437687df232a215c11747df94f63e0a29dc18f05220a341b290c30002451c13c90df051e3f9c1508905225e3e0c221c34d05aa28ba1b2c44305220a3413c818f21be00041478fe706ca4b1c8974365854e0ed41b2853a8f7b00fc3de436581a201ec3b580a106ca1ef638882030edd1dae055803f06c914ee153807b227a03640e7853b083210b4055913b228a00fc31b86f1208212fc8a0453b87aa2742221c291051a063c1478fe704f2437c482912f00020a9c1da80a903f60d96265904086531dac82041fb80f614ec0b980590ad9063e0008021088618b4194866f031e20d40fd85c106ca46fc29cc1a512110ede26083b71619130616582cd13910d9634985c1106a19bc31680210bce14d42b58643029a02a20fdc443031e0ca400092ed03f649dc0548cad007e18b48df81a5033a061c49282f78b9237a211fc5c90da619720fdc443031e24b41948835000219bc31683b5004207ec32e86d30b461c543a785ef0a6a15c42b58d5d02b202a45e2855683f707ec2e48443031e01ec41a823f06ca053449080aa847f063c49680d10002172422182a7051a0ed43b78711136107ee2e48443051a063c656803f136107360e691a2831f0004194866f088618b4147828d0042063c93b8b4b237e4c147d98267034a067411483c103f6170434982f70ad614d42f185e524062bb43ef897f05a22c420fdc28d051e063c7d9822900020ca41508fe50b6619f43de8f3c831f0004194866f088618b4147828d076a00840c785c10bce14d4333867f1fd23f8425e84c11fb234147ca418f865219f4221862d051e0a3400083b500423f9411f81fb125a2f047ed85390ca61b4c7f485b304ee21843dd818f1f2a0f7442145398b6608fc33e86d51fb200f429c492d865224ae43b800083f70a341478fe500020ca433784430c5a0ed401081fb0ca621dc3698fe912560844317867f1fc224b425e8fd8925b0f742608f9492570a34147802100020ed4221862d0652194c11f866f12f62c741688b0d23ba46249428b1f151e284c2a08fe30d421eb464146d38ca6157439d86d283f70a341478fe506520a3414784430c5a1b547ec8fc9007a08fc33e865d0b923fa437a81fb25b217a236ac5cb0cb90ca6221862d0002008436a80b7124e0ca42e088a1923a195a194c8a125da110c41a80010daa02dc31683b51256196c06886590b1a1724194820f0e22249614689b0865324940d18e150652498a495c0010daa24a612d8de6923b0ed415485e71239228600086d5016e110c3168927051a0a3c00086d5016e00844948211012a1e844508fd909923fa2494c6d5246a31c2493cced0565249603d8001076a15bc0da80ab06ca248601f831a923b184c48dc7ad0a591b5636a8a8705b5243e2f0891f10fd1b56146828f00021b5498289151fbe242e48784928dab110c316828f051a00041da802105521b547f285c10bce184c3d686030e011b56221862d051e0a3436a828f051a0b6c91e890b092a3f7a48cc6570d82189429a490b847e1a244ef8c6908e6018a36ac0971fb1110e13c828d0002480436a938f21b2242c94b920515fa06745d283c121ae246449d86930382110c4eb82d11839246633e92ed21aa00f42df823f0a71242e000890b0002480424781c1122b45cc487d23d05b524364e186589217270c676929c921315ac29a85e30b461972480cd4d12020682483c5c11a6e1cda482c0431959240e112861d1203053499148ff84f60a5483e48fd90d6424247cd093088642421c3c387185115562d88c3c87130e242aa47378e6e09ec1498f9e91cb423c13d9074904b426c1498faa869b013c2ee824b006616c41a6452b902a44ba283c97b05762bca1c4c52b0a0d0d363de85fd0576332a000c00111ca0e2413985a1018a20948498f5911f24c6484e834d02c2094440a908f084623ec4248ba513ce424247dc8f10b4123e61c48825185e4c5c00980011f46168491a82732362291447bcc1b05722f2a412c5a1246a03141c4827300022394148882526323e0c1a68bfb04a2205489785bf17a221245d288ef93a644d2412c28f0522168491a838900023f9c06a834d104a1a4c1288af891d3096c5fd48e38d1a0bda434c5c11a6d210e4258fd8904b179c01093170c5a170400d808304e214d48bb871906d91f7e7ee8fdb08863f7a3eec6f51fd106661d2807b0b2e0664137438987120004839827f213a3d640b0825b0b4248d45e886930f4e184447191fd02623204335cbbb14660d245e9438982c20004472802104f20a4436a8dff21be0d342e092ed21aa16fc2d0923504a23dac2f38bd10d1a1a4c0e08389174a35ac6ec884923a218ac2b885348b430ef45a24389818a304c86b938f00a221a486c434d84b60582176cd790d3500061769235069a00045e8861104b500061a682ed246a09ec14680011b2a0a4c7cf829520fa238c1dc8021011a0e242d092ed20ea19ac392c5710cce0c52335c69320f6181c2e08535183618ac20c90788b4317049db86128713096c1a6c8e905d90bae3088c8705d614c411242ed877a238c1dc8cfe84a70d040534001804200049c9862d04e20e2412982ed0e2a)) (q (ReplayFast.packedGroup 6 0xbd44b440ed876a02dc107856d041a0aa403d80210156109c3fa8883036a061c6b580ed08c2255c92b428d831e0b940e08063052a3d7c2d78001076a034405b8c71041e15b4194802f2162092c0628ba5214e014458c80670f1e1e643c287ff1a12122c20291b70086028485485ad214a0e0c146886f25a60b4c4644405838216bc0c78001076a0b9406880b700f6018c010802901de136485642e58b02070400082e50a7247cc20280008b0307040319095052a42aa29cc00105ca063c01080b70c86223c159875f0282186c32f42e5838216bc00082a90d320b941c3c3bd05b50b960e085af00020a9c8ab9287198e176c0e085af00c600040108c71041a0b9484e909521021a1c4ba42e598e2083414a828d0706270484582d304d2292c48e860f07f907060c780010382354c2938387150e14ec34982e5237d149e93b852a870f00040e0818f00420e1c2e085270cde2bf48df862d0a7220d2293c3870b82070400088690637353c15741c1800200840e0831b0b821a4c0f28d4f24024a74247431b831e070497680630002149c337884f06363d64847909b006616c41258581014e00fc26590108b0319f40628bc111f90c6e0c781c10002018c293831b0cde213c053803f04f64bb42c088e5099640322c0c18f038200043378021076a18b411f884f014e00fc18e431b8cde213c1da8021016e4a5c91a89c301a2120441a823f0b0202840a6856f0ede15f42c4859501da0c6a2c0c66f076a00841c186530b4617bc454857112d1149e0c781c10002211442785270a77196c24a848f014e02a40e985532402030c01f8a6b0ade20d2293d2350a4d0706000818f070e17042f385f10a764bb403180a90b02030c1538773271e07042c388e48be30e1c000802103ca211490081c1253a24521c3c92b0be10e0e1c1838715690e0e1c18381159517c60c7865b0bb602a491d82da8bb724a400045d782f205c40da45af80c623fc3aa458780c6161c13d90791eaa41dc20c80cd26ed161e7ac909311f2033420c89e28b0319bc0109205115220d40a6856a8a77008405b853b115115560538cc7015514ee33792970c8615ac41a43e78066013c1f3452b816e270c493448181a21ef2194c063202a0a54808424993ca0b4c4e541fb80f607ec95e422f8eca050404686271afa1b2437f418f80c60ca461784810d2620940108001076a1cdc316818f24ee08fc1178faf0b5e2f047d385db1f4619f406282a10492089c2fe8fa110c20ee43e682e08493018c0c78329090208bc6178693104a3e8c91a8fa104920ee4586422f80c60ca461784810d2620940108001076a1cdc316818f24ee08fc5e0867d018a0a4c848909f0b5e08bc8d8802b1eb2092c435422f80c60ca461784810d262094000818f17820a4c84885db090e48d433e8737211e08bc01b8c1b05961552240c001031e02dc0318c2f0e6e008424081e5031a149e12d8c7089032114159432981aa063a146cac7070230920c7c063185e063c2e087370c5a00041da828d0cde0ca401085e70e4a14d2202d30512290f9e033875b0f1e1604666428d80c630bc483818f80c630bc0c78293051a4ab47d243b78566247c1db428d8002018c0c782931f560a3479b83e7260a3e74485867d06990f9e031818f052600840008c2f0e6e0a3431683b506ca08fc2648fae86cb282c16d428d80c6063c1498fab1f521a240008f37019a21dc4ef418f851a018c0c78001260a30bc1b2869312150d961468001031e4c140318c2f0e6e18b484a89150cde0ca68df8b4b034a247c47183b6851b018c0c78001260a0a34485866f237e247c172c255076d0a36982909510ee24520f2c5c10c5a22820c7c0630e6e30bc31681e50b820b940318f59185e1cdc31681e50b8200842f3853500020aa41da818f174a35ac98088950e32149c48c418f80c642547d1802d018e1cdc00090912636014414680670f1e1e14400818f0b0e46dc84988f900e6107c202418fa122063c1f3428d80c6091c84041e580c61cdc00082a9054e3e8c617862d076a008484d8f590496031c01681e5211e172c14686d50cb219f411f909f0b5e21ac84885f10d8235ac31287a083cb3d64063909b04960ca40f29090865316c41ea802d00a2019c3ad878f148a1e1436791b683cb0a8419490950b620f54063824b040e18b46589093148a079435b87ff0ff21f343c4897d041a26ec1b2867d0cb21724264909e86cb0b8401285e8865316c4063824b0d1210c44a386b70ff21e2441085e909fe1202146c5cb10ee1962117d1b71489063e8db88f880c70004146827905220a3c0c78fe721be08bc0318329218608a429580b7056619dc03d888721864c1406283b5054216fc01e8f83009e1d6c033878f0cc2465489d868b083244d489e80d112010ca60008063045e0a441468279031e437c1478fe70a5603142df8f8326960d9447785e7055202dc1da8bc100ba1c44194860305c50d9605b80d9039e01ec3b54063845e0a441468279031e437c1478fe700020a840319305218608a41b28f8312162ce489a868b00a61f043cb84f103510d9689e8365218608a403d85bf1f06013c066875b0832198489d4063876a0a9c1548063102a44bc05489eb03f6410419484d1097e180c2e186a9228a45042a886ae80c70a9c154934b076a44f40318365920a) (ReplayFast.packedGroup 6 0x83c26c9257041a031499392c104a90376000800f004208040328697004200041008065001e01d457482a70422083c26c9257052a0a4c06e83650f86245480040dda64e034c0e789c080eb000400780210402019434b800100420804032884f03fe01d494e80a680eb0004010820100ca213c0ff80a7000207fc1078021040201940078211109e1e1c15384d9114a040413a86350b3e01d48b5861b0c8a0a9c1da81cf01de036a03ac20f00420a9c427820d04220ed40e788830dd610ca007c00f00420004100806505660abc0d2888503fe225c179862d0b5d003e09b800101da07fc10080210422083410783bd045e14e49029201034a067405d80b10b0e1dcc029877101ba27048d883c906260ef401087370dda1bfc315828d0eb60f1c7dc8fdb1fca3f647ee81e700a217e40198075001d1cde4a782d107fb0ff452545398002084401082010c5a1bfc9d085388dff1b142a9c7ad0dfd14e601080010402084415388a9041e14e426c92570c5a04dc11783bd041a03b403283b50e6e23d42ae867f0cba16743a786251ad61184246828d0eaa154c3adc093012225aa3aacfe91fb212f47f047378106007c316802111ea157417e83170e6e041432e859d0e9e18940ba849e8e6f0ef44e0422f842203b4010820100ca0ed405b89c301aa1f849608bc511522f0432e869f07fe192209bc001004208bc39b8cf70782160409b4737804208bc39b929d1b411cde00082011a6d03b60ff802101da213c39b8527014d1cde4278211041e14e43c3929d13d502b601080b70566050432f80ad00264b1465385ba8e4b04043bf46f5a1d643bc20c90f08dab43e437990f48d8343348658419219d1ade35e86a10cb91aa67c1827f1ed51a1686a827f225d014e1b7871d00a518ce7b090b502564062221c04122d10d3622182bd0699186e0c7875d13d1092612482d105aa30aa2fed0b704fe430a2f8d04b236623122edd0b704fa3eca2d7cd5f0cb916b61598897034a0abc2c0888505e6357a117c677045d0f267b5827d1e790f1e1e383c9226516ae37793688b0f00840d2819d0f52060a2c0c5cd26bd086e3378207000a00843288877047e0c5c2b885350bde086c2d182fc888f0084223869685f34c5c31682710036020c32e82f90ca24c5c138801b0106168c4c185ef044913663d584d90f0d14e627b8786869f0d3c14a82931fa914de3ee8fe486270c4c13d82931f6d13de13284d982a2018a260c27f21aa108c86c44bf98160004188878304fe437437a90e0888b11141698ace888b254c16a8a4e87d30fa416a894e884f081c0028021044a165c6eb8531047e49fc18b441b9ede3dc42108f6c8827408c81384212049101610380050ae20cac35e8534869f3f2414b90f6865332bc14b8cc886273f2413e90c885cb01f420980ab0b2e486c0e042438486451a154d0eb0a6e40aa12ac00104aa0a5c7f28fd91f923f74342842314ce30ac19d8bf284ab3e0c8a390f7225e3f9c89d8783084a16c4466904083f743448658421219907061038005036a165430e418f8d961d32076c14100cb023446a865e80c709a4029c0210402106a000c00101da4c140c782e5038216bc032890500c60a8448591bf033a0f0426082e304aa2ce4029829520d6423c7ac90910d161f043fe8a85236e424a029c06505ca00040769305121646fc0ce83c105c6063c0e085af04aa2ce433793690982241403182a120de42947af8033009e429c029868b0f821e5c6c9806705a213dc61340ed831e0194543806303f600040c781c10b5e0194154831301da179c84e8905211e0b8c30680a9051a108c849863724ae45f42b58c02862703b40e080010b5e0aa434b428d93aa0b4460d41fb831e019454382950382018c0108001031e16bc153806505520ed40fd832901da4a247af85e705c60834107860d26d20c4c2b885350c6a09a421989c1051a1baa171c4c114510a368458873030f0ee40958a4a81db01941b282e480cb063c172800100ca03441e0927704a231c2032c1c100020ed40c782e5016e16bc07684810652121c8db8bc1018a018c0c38f59213a4244849802f00a2111484d8815211e108c0968064830f070400083b5031e0b9405b85af01da12041948bc1246a19f415480d1018a01ec03182a100420a547af90a7005e01440c385e7102a0a3417180a1070627042d182690e2a1f9c3a685c317d90b8e85283b501560b843b7817109a242ba170c2230fea16540da428d844e019c845879307721f2c1704187a162092c43585ab22d616b2076c18f05ca034400080b7018a07042d78063076a03b440a923518e2083c2b68329030e42047ac909d211e16dc46684230872424c84c86370de212fc84b4187838216bc0c78001076a0b9406880b7246a31c4107856d0652018c14a8f5f030e014484590a7077204ac6b5935b1495061e0c782e50382018c14a8f5f01da205485280330bce034400080b7018a16bc1da8c71044e083c033856d21161e5419483b902561f6c1a7831d0dda0b8a076c18f05ca034400080b7018a07042d7807b00c60ed401080ed1eb2427484d824b0d0a2c84107856d065200bc22290910fe635ac84988830156311c0218423211d03b6993818f05ca034400080b7038216bc1da802118e20844107856d051a03b402180a10706270413489c70a6a))) (q (q (ReplayFast.packedGroup 6 0x2fb493985e70c061b7c2ea818f062e13bc31a87170d6a1c8206cc06d00ea4a2203fc041122d01d6000800f0b9a4a3c5538011002601d403f9317255e03643498dd5022a0f2407685da822b003c00085cd00ea03643498dd5154e004403f92af00264c5c947827b05263ce47d880ed8466141a06cc8fb00ff01d4000800f0b9a01fc3498dd5077a0b8a03fc075001e00042e686170bce14ac4874075801e0584000800f0b9a01b45538045002a4a3c1de82e3015a270c10d865c80db003c026cdf90ef5003e1de804d168a01b403a8ae90002003c1a7804d01b2184404683bd049e07fc01091bf112e067403f80bf023a1dc439b4075809a0ef45a2804d042d017e3f68750809b003c06c8001077a01b41279277009a2ba413993a102e2000406c800f009a07fc0c38ca700da0ef4010838313821fb4183874c809b0004007824f00da03b411785fd0d52013c1098c0b01b249dc0628611011a181c1de8227026e205406884870d0a00cc033878f232a01340d18053034201d4105868b063e0c841518023218e045417e404d81b20004007824f24ee0ef4036822f181604dc47b80d1019e205407682130c2207fc1a0804d0156017c124413781b2003c308808d00da1a62076c06d0002003c1178c0b077209ec14a8e1701b2093c93b83bd0c2207fc0108137177603b406780d1090e122460e8c23015623dc0c985950b12008a0c9c56f036a2ff40a78193184103b613d806d052a08bc70b8001001e302c06c824f24ee0ef430887a70c8603b42e98248845f0364000800f049e49dc308808d0c0e01b40ff8021270601ec1d2826f0b3e18d42e28699019e034421980ab0dd615f42b740d981b20e1a099c19d035620ec099418f804216740c742178002003c12781ff1b8d036691a80d917a1084e6ff827f1ce901361a081b501561cd402683c480eb01d486b40d98002003c127802107b61d9404686770ce622f2036c001001e093c03680d90d1a0ef43038b4503fe008457e91bf112e01fc27b40d980da03641de883e81b30004007824f03fe08040108d4f0b5901b60368001001e093c10080d5246a1a4c6a783db17a101b6000800f049e090c11792ed0002003c12780210a4e4c6410986110d26181c3d3864301b2231c03688490002003c06c86430f4e231c91a824f03fe23dc37a8249015601dc1a0928703ba19ac15c821707ee42fa124d2350002003c127809f25aa1e1c08e802280db07fc100807d0c56234c94987870a6a01b432e405b80b6138206cc19f03620362117c001001e093c117824384861a3430385a103fe00846a98afd09ee225a121c001001e093c0ff82431a7620fa121cd530a761552117c001001e093c0ff92350426184434986430f4e149c98c827b25da008407688f7039e4b5406c859b0efe4e3c08e80230d81084e000800f049e149c47841a78d7a19720cccab906f630020a4c6d50df21bdc8a440238cd60ae41fe400f8046003c2d040238046003c00081ff246a061c0a48ae904e600045e8844707064e840b8c32911ed052601180d5000207fc8d88187246a0314007822717a205c433e848702920f240d38213069a07ec2ed8ba50331084e7ec827d21a9069e7f2827d21b906667ed827d21ad05261008148830f329c0108c190e4a323a0b8c023246a003c5e88ca7000208041c188cb02930be412c40dd8eda1a5a03ac27f2269008e011800f01b90136224921a804748d4062807502e2003c00081ff0402089c0108bd10d3a111c4fe846322d6033c0688489029201e410187350156008c90d87f5029e09bc1e2804d18861aa43428c1b180a311462587770e110526000820100ea45ac0b8800f03fe008412c8207174a0b94002876f03321aa43428c0b0292090c13f85b70982233481041498002080403a916b02e20c4425f87830b5613046244075801e01d406ecd3b168901d603a80d1246a003c9768171000207fc100822700422f4433e859b0d1e03740d3807904061cd4055814900461fd40a78259174a084c17e8317047e157432886d10dda12b415484b90bd2417442f8f81224e40fc3cb83fa81bb01d491a800f17a21a3c06880cf000207fc010822f07fe09646eb80dd0382006c0c3422f80ea034491a800f17a21a3c24480cf000207fc0108259040e0374002876f030e1e1c10a809f084e0ea48d18288842f0ae415183f721b505c612c800f0b4205c4103800500020a5413d800f0402089c062923500ea2f448b580d1090e19f42238ba50706027c10b83a504de165c48186351ae5085e7ba90e321ce43940fdc0330b6221aa0b8c00f02e216820c3c207000a08040c386bd0866079e32e870f0a69061e10380050f0e0894196834082e3000491a800f26324bb4103800504f607fc0108bd100ea1a3c06780d1090e0b9406e81370f0e02ac02c8213042e1dbc96a856f040605c417e83170aba18bc0f381fb0826061c20d41e788f2306a09bc079013e03b6465838281bb081c0028021003e007450187f5029207042f786a11bad01d60009235001e2f441008021117223d2007c00104020084032800f0d2e00049d0800100ea0374010820100ca0f6c1de82b3055e01fc982800f091e0924330828a81bb0084100806507b607fc4f5889680eb003c01080010402019434b800127420e1c00780750002037457482a70422) (ReplayFast.packedGroup 6 0x14220c7c19f0362034a07ad32701ea003c5fd40f58002003c01c821b04b2081c0f680f5000a063c489869b0d2e121c3a487450e82194c32885310866064c11280110036007499191b11a3a329c290820a81eb000401c832901aa1f84653848709120d6c000839704b220e40078dd701ea089412d828f118a18b41b840f580020e5c12c838f076207b410d88390072003c008801b23624c5c68e837111ee1c7438f88c5047e156c1c48b3701ea2d8485043298002003c01c832906b7096c186834f8b560d36046869686530e5c41c931904b60104462872f0c520dc20c7d327074500e601c8329001e00048ee93271366096c41c849b238647440c7432b93420d6a01cc34d0652003c000839d071e196c19589b304b6086c12c830d1bb216141a793a100721be44a284a486bf477424542d59b560b5415e894c86b726fc15d8bb0869f0d3c4ca9008869f09f414b90e6869b00041958db706510cae9938329801e2f42189c5310c3909fe646827f26790bc635c82911b65050e3e8819d0285062606880cf0369050e40d85970c39012e4c682cd0311003e00792010096050c337929705c64774194414380961dec9938142859f194432987410543064c219428f8eba0d7c19941c9876a0abc8d6805500d906de02a82228123024416682cf12bd003e0db81c9031a003c02592890ef507260db81c9042f02a41cd800083934c9c0dbc143001e4a220b4c3f32355050e0258c7081e31b7c4f4409192920b5450c40658cde0a8419283b50f5a10ca007c001001e18b402583b501220e5c3a0839d04ca006c032899f1a6e244c078858d051e2212032c2a1064a0ed4337865300ca2d2a078c001072e09940098aa700361d041d08745076a244c44284330a62088c19581c506310246316825d00960ed400083730cb619746eb866f0b9a172410b9327071e0e6c8ee869b04ca2d2c2318b6d0ece22cc1e181b701e202444c08a93164a0d6c58340918286072495980910e0e1c2c2198a8b065625440b441c995221f94582414392ca1f944bb40f180020dcc54b8b0b130e03c45948b3b0286072210bc21700960b8a10bcdd70cb60004007804b076a49dc10b828f904e1fa210bc62d0cba1734459865b178a18b410b82a1064a107210bc04b13e501b6298822280cb10cc29881930445012e032806d240a06741e1804a81eb09e41478fbd1f8210847dd404b80ca4a24032806d15fa08449028055017606ac0d292970cde0a8419283b5000220e410b862f074202a433f821b01ea02c43c392ad0095086e185825a842f0004032806d240a04cc1898afd041a067494b920105420c941d187a904b60c34382834d23720bc49d08737042e132c10d434d80da480403292970cde0ca6246869a85e3060417840cb8196033479b82791e710c4e032928900ca01b457e8211240a015405d81a505420c94000825b0b9a0bfc1898786863f18a438c853485e315ec24642a98c4a1b9429a420b8d5e2222036c00100ca096c036820b052b0be4000420ba512173431682a1064a19bc1da874108661eb41cb8259230608444548625106d00e614a8e0109aa00e2036c06500da4a22051c937106901b612d82011a81019612d806d01460a841928001061608048ec8065061a4a748d692b70e0a111427e8864814701b4105825b05420c94000830b040207fc032830d05e24a748d6819d0176028c1e191ad256e4a74154431385f60dc438e853480db01b4000825b05f30c2c09c42e5826204bc7a7426ba48e04bc79a406d84d6000412d830d0e0a4774993806c80733ddc87d9107220a3f2c017803880db01b40c384ff15be31a213dc041195909ae000827b05420c9412d82f103fe0c2c105826b027200041d091bb061a0c2c15442d381de4982154c70507d20aa2135c00104b6096415382a1064a080403281ff061609ac960884f0b490aae26d843285530aac52f8293851a0a5c99e428da48e3cea135c25b04020a84192800104b20844153820f061a01941da828d0cfe14d4135878701de07743828468851b096c13d820105420c940008259042216740328293054e083c1d0839703fe4cb414680d303ba155a14acf93052e40ea149c27b04b60804150832500020964108859d061a082c3a5428d83fe229213dc2db0002096c12c82a7041e084415083250402019417f830b076a09ec65387e118320e8c134826704e509ee000825b04b2083c1508325040201940ff830b109e1e1c2d2827b128a000213dc2a700020c3418583b5274211a40ee80ef111109ce29a87870cfe03d2124c24904ab095426884d32211095688184d5223d09268da902d0487133c81b420b84162c24000422f842e3234096827d1e75086e7e5827d2195085e7c9827d203d084e07e83f08417096c2e682a1064a0194105929d05b5082e12d85cd1a6d064e37386e30a69063e44d82d5031324cc0c4418792aa0b5452e4171892645cc4e6416192b223ca09bc30f026d01d642c82d300e904de3988f8f052e4052076c2df09fe03b2093cfcf051e421a08ec885055d0456316853481db308c1698c6881b345cc249847e815b007c09340839fa61bcc7eb407585aa273a036c9e105aa31ba007c36101060992000c001001e0582000c0750002003c1da80d90b8e487c574806d0cde03b405683b681db489402285c70042)) (q (ReplayFast.packedGroup 6 0x18040bb8011166501fe03a800f004648840768001133e01fc337884f02e31564148416981da008c1714137811a003c011922101da000403a884f0ab20a4469d807f80fe0b441668a1080ff03b44a982cb129101d601180ed1a7621ea011c07f01da04dc0c3818d16d2003c03a860f0c12008c1da807f01da063c8ee83c302e2067433c9305041e180c38086d90dba300c0b4418f80fe06fa0c6c21701da01fc222800101da061c148855902f607120c3c0ed00fe0634000830b031e061a0c6c0230002003c127807f01da06340df407580fe03b403a8137a3860b6a03ac07523ba077c03f80ed088a00e450680ed088a219400086f7025e04dc23241df800203b403a807f03be06fe07682da80eb06fc105800100ea01fc0768023071e2c4c0b8420b800203b46db807483cb213c2ac8138837f008c007824f00ea023453982b2831b0e6c221407580fe03b403a84f910c9008e076807f107e470c16a80230436008c03f80ed107e470c01c82d4804701fc076883f0046470c16a800f0c1e47643048001031a094414885590602006c5188224831b03b44498001061a208c719807d0e0229fc3b286390f59008e076807f107e003c011818d04a2075c1d79209247e0b7a0c6c2950047008c076807f05aa086c03f80ed05aa008c01cc0010616063a011c0ed00fe1294076807f107e0ebc007800100460b540eb8139241248fc1858202804703b400780010046093c148855900f60bc40988038804703b403f883f000209440c6804100450636076807f107e0004128830b05fe09fc3408343065501fe03f81e523ba003c30880ed000206341058a05052e0944506820d11c20b440df4297849e0c2c95b91be8417063400781e500fe477430880ed04160944506820d0e6d082e03f8001061606348ee818f05250636076807f01520634000407f80fe470c105407f80fe000400781e5052e04e41858611141a094410680ed11c20b4461384f918450a5e03f80010526063c185821b84363d0a03fc1e5001e184404680ed0002213c2ac8139001e18440f2807f000203b4046884f0ab20a44149c0ed14960b444aa407f81da003c308808d00fe0796076864705c10706076829703ca13fc0e041e581da0792111c2231e86086c14b418f831e0a4a170c00f02de184415dd1dd08d10a5e0768955057628ca111c16f042f03b410b41e593ba0aec5e7418d9456488a0b7c0ed1689050607680a8824b170455889ed075e0502076c12502de06340f280ed18e10796092800f03ca1a4c06a41e582de02dc09292c102de0794076800f264e182c337927717aa02dc1da81250002306417286df24e60cfc50641e582de02dc09292c102de2f14234416f81da4c9c5fd414188be21048eb4125a64e0a5c05b83b501da0494007800103ca088c0e7809f02de028417082b324ee0502170c5e70ede0b820f2c0b70b82270c2f082b3253a2fb41cf806503c9088e14b80ed001e00041118c70828305047204223876a4a5c93b866f073e01ec2f39323044647cc21985d5065a1f8c1a3818885cb1814277852d07450a5e0768bfa8257003c910812a84070b7c128418f84d60a5c17240eda64e03b20c0c07d08c103b60768a750406063c07681d500020be401f817b0616094410380050302083c05b856d09624a7401487650282023432f88dd00f24914380418181da000400782f9061609442f3818085f304e407642df8bce1872101c0ed040629d2147c1070ee1080e0768147019e080c1da929724ee120409c42038002003c07682f90c0e06066bb81d523fa48fc12881ad0c3905862e08b2b159a1d040a540ed81da003c2e0828f121a0582076c0ed001e0a3c0b081811e86283409882de830302dc1279305095d03b60768161016e0a3c18f81dd24721c9c16f8001001e06045019323064a18241da82510522083401f8203093e287c46f431f801e058405b83b5051e0ca42459201260a1204127831e8653003c0b0828f198e280c991832505be331c1d48290864b093c6a98786863f0a4416f40ed82c202341ed929d016e0ed40768481001e0844127828f00020e34309858b0b862612076c0ed02c10a4636d829105ca4cf20b0c28f17a104ae17880390256058215ec7650e0103b6102828f01da202215cc5e516e90a3e007861104df4d842344249863e189211fc71906e1086e0988a0c8417003c308846883832f4c15d89e083631af432b418f864a0af419282b91221037638f8bc6807300e48698279211500e6148834a804746ec03d839104dd003e01c800f0046224c06e80f5913e1a5c0a086690dfd037601c800f069902b600d80ac801f0374011800f066d037601c80dd0046003c000883904b2096c8ee839d118a0f0c0d886270c56067424684611bb247446b540dd8046003c5a24023807203d40e7800f000247641ca818f01ba008c3f0857517f600045b4830d069e00e2011c039031e1a7406e80f5000247640078373013e02840b7818102f6062410581eb061a4e842ca858917f616ac0118248831f03d400083a1007247640e7859b001e070406a87e1194e2a840c78c190912375c3b9820b061617348ed865d0c522fec12c861d0baa20620e0c00101ea0e840e78039001e027c050816f1bae125c10d8aa704b2070406781b0843703d48ec820b801e23a20d8c69b176e) (q (ReplayFast.packedGroup 6 0x440a0a0c2f306d104861bb8c0881eb03bc35740f197062d9419e8b4e809703c40ea8001009605040a380f0809703c445f804a81e34d840954039840e00140f6803880cb0aa4219404b809601360008ae28097089c02581d5009a048411580f10bce01948cf80b50cc6329a05ac82703aa1dbc3f482208157075c7ab823320d1019602680f5009607541138b3324b6004400d80b5252e4b0405581bf17d9013602581d5044e01944598161009a4d6408c919f060a0cca026c2270096075402692970cde02dc960921f109e01040ef404d843e013410e41df837e02aa032c0f5009607541138001046a01940a0c489028103d6025822701e203d4302882723f903d607881ed0096089c45980f502c34a3c0b04121a44248943f0812083af08a411e823b1ec505863f08aa7024301148ad40f18096470c93b80011735032e04284108097012c13740a1813e028401440658d3a4a3c06a404b8196244c02586df0766032c29980650c0a182c456891a81970194025800101962274078848902c22e94090416181e2012c24480010efa05820e0c699034f000416040f18002012c03280cb05821a62065c60b0dbe0ecc0d34065809603c402580cb00c90486440816081971b7c1d981208097012c000932716c9012e9b0846900961224095404b844e07040f68583252e19bc8f989c310ee4634065804a838349dc0008b94837f16342c78b6d1c2a15bc13a418f80020b0434d412b800204aa0c6c105027105de0808109005105c65c28385153905be5b28345144505a608380ff005105865118d2116fd050690a84f2826f0014298412b944613ec5bf4089834602242ca41278fea127a092c37507022ab2090c6bd09d903b633386d081b322dc88884311fa1032e3d684ee814726bc2488287053241f2048c58d0b321b4203fc63504e101d61d98535032615c40904065915a03d2026c58d147d00e610a86510ca6167415040238e8218a432e400fa6b21c0a000c04d00ca03b401c8001001e008c092887f13660f0c0ce91ad0eca24c43a2870080cb01948e1807480cb00e40118001009a01d41e1819d00ca46b41ce893080cb003c01c802300ca01d400083af02c209441e1819d23ba476402681410122003c01c80230b8203b4449800100fe0e7418086710cae28c43158dd908c1024601c80ed01b101fe01c80ed05aa1b6c13c8c8d025e04c47a44075807206fa032c04d0046003c12780390b820c6c0268023001e093c01c85c101da0b5441f83c323b2066c22c832b02820004185807f045e09f4319832105fe04bc80e404d8046003c4348039809a470c01c404d80ca03b4026803907860674902833680cb013400780390786067490291dd0c220702026c065004618b401c83af001e1a342e080ed11260f0c0cd819d237e179c29a8571009a064c199404d807201941e181d7001e00040768893004606748df85e703361704316853500ea01340254075801e46fc2f3803923ba0ebc011868d01da224c30880750d3e1922032c023000200e400785c1259201361c98d40807303b4171802300020134185816f0072003c34980ed0c2201949028afd08fe083458180cb1076253a032c023001e0194076889302de181c2e0862d0a6a01d41da868d0cfe2924000804d0c220c2c128820f0002008c007804d02de1a4c0768893020a03fc083802904ce0e8c3a4857905110196007816f00021844026830b04a2081c1068023000201341858039001e1a4c076837305261cdc0938f691392278401289b8809b05bc011800f0d1a1704076889300020134032920515fa06ac05f85e717da2ccc2028262809b02440b7804d256e4812048c0ed05c605bc076800f0072008c3498611009a2bf4127820d08fe2c0c065894e809b003c0768893004605bc02693a10c0e17043168535076a1a343338571063101fe135828c809b03b402682e280cb0ed434685c10c5a01945b983630026047402592250bce2fb43018405063101961da85c100ca169c938404d82de00e4011800f0d2603b4308804d00fe2bf423f820d01962384581407f801e03b4449802302de181c2e0862d0a6a0ed4346867f0cce222203ac3b50d1a1a4c2e08b3901864c041248102809b003c303816f076a008c34685c101da224c000824f023a1ca48df8afd04d2099c1ae81ab017e09ca01cc21701da0b8c011800f0d1a03b4000803903ca05ba01cc001001e03b4011816f00721a3442785590c220944106804d0e6e0a4c64682790db50136000800f01da008c346816f0072213c2ac83b50c0e1704449862d04ca14d41ae8667063100e6127804101462bf2011c023238605a2011c023009a05a401c807f076a01d401180ed1126003c00091dd0cde182c302809116d23d0c3008b6d16e610cc50686dd0262091c50b84f5142902461e1849b033a49cc8df404b84ea2d2c2f38b6c807301d401c802302d23d0c8ee8a0d048e27ca01cc00f004600040b482ff23ba01fc03a80ed007202441e1819d237e49cc8e880ed009501fe01182b700ea01fc01c8b6880ff003c076802310f600041119225071e158203ac171004603b4000800f026e01d403f83c302ee02440ce83b5003601ec6a9812b0562061e1808a3082e3008c0768001001e04dc03a807f078605dc048922102e105de0ce88930c1618143379205237e) (ReplayFast.packedGroup 6 0xd3e1f584e886930eac1d38be685df02a45078494858f010c452428f803e0bcc132402597062d3c5b280251445082600081d510d9080e00082c715320ddc59f41d5831a046209dc75f0e9904660ea8119035a04ea08cca7503aa04ec0388139007e046491f82090406069c452420994ea01c44c5813903aa0bbc14782090096093c1858d53250a18f218dc0011a950826038923f0272096c182830b06224a14382804b063605246138209170503f607e83f2810b02141a483f88407080c12d42cb8e760b2a1a6d0f321f212f4875434b83da017401443498a3210521a3c0bf06790c6e4e0926302e1032e28980ca85431d74150427384e611f42a089f884eb4d4c92b82750e36146a129c0011b5d05e6054817904a50abe35e831a836f48140db82ae868b172407640c18182118210ac137044902460488851054d07c610380050d1e07c417e4133826648120f8c21503e10d0e0e288a3237a12aa031c65100c509f6025865883df088413e4143834a050a08ac1ef02290cce449804b12790bd6449804b11cd018e0f686d280a7018c02941f183e21012133c2f504cd064e0c98332867f0acc08e81a524c50a6e8bc910883d3074c0f44125824a0a6a199c08906650a360d382af107d076619f828c815b076405684aa863f153435641d9863e0764255433f867e11dc239899a867f266423a8ba0855b060c230423f83be0ab40d2823e850f17b43584217816e480410b41039bb2030e9008286817f040c05f80c307dd0bee0ef82fb067d0a1e1438ba50b1a2b4215cc2b900d62caa0a5c73b02950cfe05882ac82eb05d48b8847508e22772093c109024d0cae33f832a867b48045e18a3a81830304112428993520a2423889f484e309c456685c906aa35f42304287a4022e940ef8ad90559060e0d2819d0305048605891ac8103020468e40df81be0484143835106fe037a19bc6f316450cd605e88ae82eb45d4623415782ae36220b6c17502da06d2198c5e30d410cae937850d05560ca633f92648243048461443258eba1d94032431f8c562f8218dc0fd0a690c06054810902e6094a13fc27f0c990a9e38b852284ab09649474125824a26b455b404d809a0a9a055c59d0e990136038804d04aa470c02581ff060203fc055831980021c32026c25100990c0609c825485f30bc49244171870605c212ac255054d0bc63ad880e85cb00044d3425584aa045a02fc04b1126017a171c7ed0e950b860008b7685bf34bc51142558c2201c20c0c0770301090e12a902d048640f2153c25900e109fe8ea83d6811306ac044426f931e26741a4894a83b302040da41c98392076421d843d223907667ea84391fa107268839103087e3f2a0e0c67f094d05863338402816b0c549d9831c815719bc11a40618e86196a026c061009a09fa038c071009b0184026804b112602ac05a85451af2321c20e862d23ba072443d40b58156012c449804d00c2178434991dd237206740b091ad10f502ae0308001016a045c09c80ab02df0114553411780022d7a05ac04d009601842e0869317da47748dc819d054d02ae4598ae280c30184038c001009a477429e4061845e47ec026806123ba16d2030c04d0002018491f8139016a076409d889100e2045c59980ab15c5018602681c10906012c8ee800100c205bc8ee8f771efe09bc21e842308723cec7bc8f7b05be02a20b7c16f15c50b7e2a7921c85b3300c2b59256859b137c169428582fa02a202dc05b08c1087e3a3855e837f07bc14286c480eb012c236404d80ea01320a3c04b091902d60ce91f080eb04ac09c81d7028e075c095813900e202ac0f685e7104e04ec0ce80b50b82178430b8161240a0b3414a807482c318b40b040b5825604e403880ab0bce48fc0df80b52386267c095813900e202ac2f38827027606740eb82d9240a087c93d86df15fd0b660d3812b03ae04e403880ab0bce209c09d819d0c1648fc0df80b50d320b64301805d0e021b64601846109190b66599806d24f60c2453f41d780023772055c0ab03ae377a16ac5a70a690b460c98334859b179c3cd42cb886603f437542c383260cc2160c03300763d2a15fc4c9099640f2142c6310c6a14a20a3c705062222ca06cc14701b243fa133c36b06da099c467426b8d7a1392051c2850145068e0d1826a856f00840bd8b468563012c1f081a707b50aa6025865a833326240cc8a62854f267c8df887a852731f41e8829308423f32150c5c90d7a27c214cc88b0b3e1a8a14bc50b095101b62ea806c852b0ecc36f86bc852731f47e5417182e22d9213cc3b3054109ce13c827305b227fa148d20124ae28ea0f0c39503c10a365c58477171109e613c8ab8823f13a4271811f0d8d0a262358c44850f0e145fe427f8b82185c2cb8aae84fb197c159427993fe0afc554427393fe0b0c55242718b3e17aa137c001117509ae0cd81828133107c04c4269819e1c42124c221115107a601081e882870a9c0a14235a6d6225a117c0010dd108ae40e888c83bf08842d441bf837e077a114c0bb0f55088e00083ac84432f54449421d8a16163c20a801f0b2212b210dc6530ca2012c4498534826f081c09b4217809612ba105c37f16e101d634685e700e9051e06c8147086a3f2a0f2c91b0d924de20efc0050466333a0b0c60502c106fe118800482c31f9c45e414781b2))))) (q (q (q (ReplayFast.packedGroup 6 0xbf21aec2b90c490d0615c834086af0ae433f43518572199a1a7c2b923450d1e15c85a6867f0ae42b840ef857203ba19dc2b90a510ce615c8432836b0ae40da4177857205ac0bb8173000d0c1e0a68306851300045a1899105922e02118c24704623d1a03ac0750511046615c8118866321dc09e91f28013150c00443258f5a1c0a02fc2b90c0e04f402588930a66017a181c0190cb50a7e14f9230860309fc05442f38572170c09e887d0e8635f456686290a522caa08dc29d1471013e027811a85b3193c3d842d59e9a000481581390262288a166c24f24410ae61da83af04cd0ac603e8449014a051c22a8410855711248a8429980824d02147c0510bbe08cc6dc421d8dda2fb208dc2330eed02ae1ee831c80bf017c306828f0155005610e87c70026005414c411981ca2b72073c1d504ae26dc0fa850d01ce06742bb8495028e19b4155846081cf046c1a0811881cb039c0728256853704f420e4237806608da07dc0fb0601017e09e805e8357066c0d5426981f609a2145c0fb0ad9016e3b2805a82a31b941a740bd817a10320a0c15102810a16656827f80960932138c45704e109de2db827e823304642814273827a0ae2055c021015506ae0d582cc84cf0c64025863c84ab1a6c09e8698849b0dc469b4239955e096a0f7c0b703dd02e604a92110f0202e211ac28b05c1088e378850b0b3e1efc256884d01dd086e2e383908433196c24a929b05f1067e0cf8f508407093437c813124bd07f62d8824b1a1246a413b41e7806208e43c587b30f1216cc2ee8e0909fa0bca0efc449271d06b60188066833f04e481e81310002288a0ccc62b0a16222c4b7801f0d5d040e47684d708c21d7462a40c19bae0f2c32e81150c56040c90080c082cf17043d2861306622b3202ac6ef0d350016103800506ae015402c85d681bb46cc06e91de824f02a41858167020a01c40be812723120004133922310d9059e07d816b02e60404182830b112600fc3d481670ada069c090412782ca066412a830b02fa0c440cf83cf007e38dc0b5924f09324624947810102e6224c07d876f005201dc41f8105007203d46ec84e3024d067e18881990e0a00fc71b928f0b9a04140b9816b02fa224c07d82590ede375c911822511a20dd20ccc30b020a05f4188813d0cb64a6c1e78d0708d1063e0c7829b223d063e0c79119097a440a0c7d179097644020b3c76f15ae07f411a40fb833203ec3d18167031e067c2bd8a1f0671066607d819f03aa0a142bd415983aa02a207dc0fb073a063c0d68769076a0ebc0ac84e726f2077a0acc39d076a0ebc0cc8a1e81f703ec04587a303ce0c0c101817b073a0ed41d7815904e5080e9c180050f46059c11187b10f8a000470882a30afe2f7c76740fb831e08643d1839d1cda022c07d8e2f1e361d8c3a793830cb6384478a872b040508663d184c302cd079e1ce83b5075e079c41f4203800a0ec41da821883cf079c9c1808b0f4603ec0c780050ec60ec41da830b0e9e080c72c8e391bfa3884396821985460d4c5dc4203a70600141d983af04320c8410182a31c3637fc39688d88433388c5238dfa840707541d983b5075e2ecc5d58baf0a7e0cea0f3d3831c220c2c7268a471cd9077e324819983aa20fa0c7c31102b2001410383b5075e0ac20acc005040e09420a5c5c905aa052a09bc0e1052504ce1018198812f18ac04b40f3876a1944329804b11261a3c1b68325017e4804982834706a20a441088159072e0b6200cc0f306e20f2c6eb81150a4a18ec0998001170a2e0c5af8d4b0d7e046c1bb8ae32386012c4498b65063248140ef8055041a03c42978019153904ce00080f31bae0dc41e581150096224c0f391dd0632086436e8b7b09e204cc51140f3831e15dc3a483c10096194c3a1929b01520f642a6873f0d1e0be410d813715b603cc19f83188437012c17c868f04360d744e083b10cfe2b6a1aecd131fb219fc237418f831e04f62e08693074a46e40ce8071009604f4303835d0b3e0e8a1aec5c10d260e942bc868d00e20d740258607073a224c29a865d05ee0e7a1d2c0710c22075a1d1c24906310e7e2b887490629079e31481e6873b0ed41d7804b06310e6e1dc8a208723093c09a438d80a2000411e8854871308f44d243878b7a00c412091ec86cb0004066885480bb01741b243838b661fec43a437f8f3e479a154ca2b0e920aa2158c2b110f50dee03280fc86ef0004025899105ae47745b24375877e19221b3c13b0d2d0d6e36184a2851f1cf414742f3809e08b41ad40e581ca062202dc1ab00b502d605a831505e60d9c2e743718b9a170417fc25b00e10bee3a1834485ab170c39d86510d1a0a3e33382d484cf069c9b4883e847f173411f8853023908fe2e6826705fe0e5c0268581047d099e13381ff009a0ef44cf42678b9a0bec31682670cde1962133c5cd05f618b4553823502a20a3c6af88c482cb1734110928f00820dd41b888350c5a01ec38a839704ce05940534267841e0844133853486eb01042e68375109e196c02580a686eb19bc6be43718082173454d89eb10a604820a3c14709150db61da84330b4616741088b4a86d718ac2ec41618a52058219dcbad067628d21b4c1d502550d962f286e086c71a44195436181de1b1a18dc61106350d76127804c806b00d40fc435b8062250a1a8c0bf1475) (ReplayFast.packedGroup 6 0xcea00dc64b001b006c00680310186133467e4031a58e00c2061c7a3006101be01f8e36806300c40618c11003500c600d80c3006209ca024c07d00f606aa018c23b050600c40618ea1045a012400d85690aca287c0ea812704464af466a8da51d0e01bc71e862103ce102211dc23b00350a0e00d80c3045a05f4139c4cd1acd098665f8d8b1ae207042118002807700cc01d8cbe845b00340618d188093006c024828683cf473c1c34049801a4b1c12f400d801a006c02484c505490126006801b0062072c14384b5021a00540dc80492742098206bc565188501262b48048801b006c0f3800d099232a43d18e94801b035c00d800d099208b43d180eb04e63a1c2858c17052e25bc359835c84e715a4310842b19f6200443180491b4a0c2c14f8e60809333ec0248816845b132426685691ace4e848fd80151a9232ac6b8829d0f6a0b64504400d801a1324616400d8f46133400641f1885610f4743400d801a35ea0f3c4c50035035e01880c31d4200c400d84cd0f46362a02ec0d700b906ae702847b1d0d00c6956801b00621324608403180364ab40f3828706e207c411681f9072e0a0c2648d67096a3a441ab926503561b9413981151d3600c4702428789920df2141c4c91d0108b61b881f903e24ab400d822d065608ee0618c2c845b13246b341f98d1e353a0f3c1e700364ab42648e8683e3133400d41e78036079c0f892ad06f907c631584cf054a12f40f8810d012a142c1ab866d081d07c626a84bd02a6305c08641e78c560dc40d380010ad2159c2b186590cba19f417a81e30e2601945c884831731078e2b485650ac62e4c2418b9c8307097c152843b06f9060611d803481af47941f140c38992006a056d23b107d00b6000827f0ac600b40568ba113320b74180865b24762dba056ca0f060100b60d380010ad2158c5bc8b7f0906095200dc5690aca158c06b802d1e6233e400d8d4325da3a9c00080ad0cfa1a4c79581fd1d86077c061883506022dfc5be871f12cd030e00d8d43005a3cc49768ea701ae0b84056867d19f215a43498f2b03fa3b0c0ef8ee308423c7415480c3077a099a056c0d7005a3cc400d8d43009e0bbc32d81a7253a4c94133404f84fe0bba00dc2e1015a3b8c0168f3101ae013c6e593a11d4e10ec78e81811d861de4224801b0f5e084a0c0c04f1b9602b477193a11d4e00b479885cd0c5633e406b856905ce1964795867d03f9013e02781811d4d013e0568ee301ae013c70e8cb11d8633e42df8182809f0a0c0568ee319f2060475385bf009e33e40168f3101ae1fcc3bc84491bee006c6a681e71e55060601692ad1e6102b60168f3100fe4ab4753407f884a0b82027c1831d8500c61f191a508f500b667c80d7005a01fc77187331d4e00c46a1843d018e013c3f98df68063035c016807f1dc61ccc75380311b9607ac056407f8062372c0c081b310021fdc5428cf8805b3b0c67c80311b9615a42b3805107ca20143c288110fee00b46a1804103c616dc01981b307ae3b8c21c8f1d00fe4a4a0f1c02d1a8615a42b3805107ca1e1442b8ea7102a219c795402d8ad2159c02883e50f0a1fdc0188dcb005a01740c0d3a11d4d01762db8cf2806333e40c08ea70062350c21e805d1d86211c0e0405d8062350c0c08ea719f216e406b81e307a608b41228ee31bee017479541c18ad2159c42d403181ae060475380310f6220040d98ee319f216e40c18ec308920b8490e84391e3a142c2598f0a8367108c5f1403199f200c42dc8001047a07e20c0c181258e350a0c0ccf90ad2159c0d98ec300a206042fb8cf8836733e406b873303663b8a0d1c43d05c1060e000803d0ad2159c11e805103f2060624e83e4815b035c17084391e3a010403e807f014a031406880ad1d86112415580cb0b2e0624003857d07e902b601985690ace01441f2880b0f32019c1238e5a80ff035c0be819f04462faa02dc69300b61d7439d871500e203cc03f86fd03e1016e03886510ca6012c449866d06721eb413c806500b60d441658edb14fa06040ff80a680b7224c13c806506721d3c93c83a50306066c0d1805b020a02b20c1c339074a224c03281c1255a060c226816d1111060e19c87ad04f201940c18011008a0dec1564183830645ec08083348307060c18b828708c10e96909804100b605e20f8d2590ca61a4c025873f0e7601c41d289eb024e0c5c0f88258874b062c082846887470cb4026436d93d602a44b9836c86cb01441b240db8ec2036a1c5c08d04a90ae668480510715052e3a28021029506f60d391ad107d06ee54e81bd0376263a073c2b901cd088e15c822281cb0ae40724199857206621cfc2b90e45052e15c814a82cf0ae40b3437b85720dea17dc2b905f5058615c816086c70ae41b140fd857203f21b0c2b906c10b2e15c82ca855f0ae41574179857205e21a2c2b906890b3e15c82ce815b0ae4056432985720ca20d8c2b903610cae15c832a82db0ae40b641c1857207020d5c2b9035509ae15c826a837f0ae40df42a185720a82169c2b905a501b615c806c81eb0ae407a406585720192076c2b901d9062615c818884270ae4109431385720c4a031c2b900c5073615c81cc873b0ae43ce42eb85720baa1cbc2b90d6d068615c81a0800f0ae400343918572180a1bbc2b908a50dd615c86bc86db0ae435742fd8572)) (q (ReplayFast.packedGroup 6 0x17d41b640038ad2159c2db84230366000c40083e50fee2a8a02ec4230366203449f40378966003425b803700d6079c02e406b9056200c259800d251a0a0a02ec309251a389a01bc01f001a008e9b18d66803f053c006801f00ba01fc0118577011e00dc03584cb1af5023e28587bf06c101fe01b806b00c3132c2618d7e80bb01ac061807f006e01ac2658d708047158c62280c30046024c2b18b7e8047008c2b18ac48047158c030802300ba3112011c03700c2062c00685650ac617243a2865d004618ac953811a80c30034047815117f201843a185c90cda04f442e80ec811f158c62e8c45006e01ac1ea80c3084a10f476e8d8b0a160d6201bc01f011e051c04780370196028c00680c300d6109421e8edd0e8634c42af80dd17f205fc01085c901220a9c1f5810281231d0c2e4817f0042024436e86ab0a1a17d419d87028197023c065411b814631fa06ec5650ac6023c63140d7905a079a051c06b0186109421d8ed0811f00dc03580c3001a023c212843d08763b74768830f1cce007c0068743006e0c2471685c901ee030c2b38163090622ac9af88eb0362037470586dd06a6301a047c01f018615a42b28c3f18861214047854f05f1023e00f8569187e1214061922305f100de2b280370146017462180d7001a023c1878a64811f00dc051805d01ae023c03580c3001a0c3c188923d09d604946cf811b1ced03d62618e4e81af00dc051805d0197158c62240a3801a18ac2e480a30d5649949b9830f0a2a008403285ff1a9d028e00f800d006e032c22580a317f218ac2e480d70e8a1cec010806481af007c00680370196112c051862b0b92158c32a86950cfa0ccc1928344819718ac2e481570cb9028e00f800d09060daa01bc01f001a19ec051844b0892032c241803701ea1d0c31588aa806f030c035843d001a12cc06b8eb10a22153401b81611dfd03d6006867b025d032e2b3856318b6007c05184490896003433d806b018607dc52482fb025e10f44d140a3801a19ec06580f5236e15a408f81f714921a9c76d830f0622028c5cb84fd1449032e0658151828e007a065c01f01961ebc2bb8007042504be03584b31e0903d62b485671899023e184800c80bb01ac061843d08763c5a00fc0c300d6007c0d181ca803f007c0a7810c803f03d402e812f004200343a185c902a61aac9b9801f10a2143404782c4829f12cc035412f801a0c3c0a9405d80d60f540c182e0806f030c035803700b903d6265806a803f01ac2d8800d0186007c1e981b8803f18ac445801f0d8d023e3c0833a80e7179c0f6869314022cac315835b09c901ae0c08073018615a42b285670ac601ac62c8c5b189a121462089d9011e2b042a7814f03a60612035c0730036359c0c080c3001a15a42b285670ac603d40358e9502be2afc5628ac311862af42428483085210fc7438ea108161724191871304bd01ae07a80730036359c0c080c30ad204bc2bb815100d6359c55e80f90f22294a0a8c1d50e4e2afc07c8a5480d715a42b2889302a2023c55f806b1585054644985690aca276c4eb806b896e01ac1ce8e90825f03d42b1800d003601cc6b380c3158a057410f8e6081eb01cc00d8d670302030c2b485650ac6054407a812f18c631444918c4500d7003425b8e910d56142c0f88ea10b923b6c2fa815b00d504be2b2854f031a04bc52c40f58ad215940ca85770a9e313c2278451096e03d474841958ad215942b18c6318a2053c22881cd14b604be0978e3c82a3006c0c080c30ad2158c74a8151032a31442248e87085231120cac01b1d2a060403980c30ad215940e98185029e313c2248c4308523a1a0a8c01b1d2a060403980c3001a15a42b281512536074c0c281a5029e313c2418c4304e210fc750415180363a0403987cf018600342b485650ac6318c628892308b6053c1cf818513ba074461182d702a217242e185d11d423a6c6d28401107905460a882b48323131c78b418180360df2039c00d0302030c039829682c7003435d87590ad215940ca81910eae158c6278c510a9e153461f8abf18ae023c0b189d706e60e1491a8c1c80e7003494685690aca158c18880731b4a3a8414e8b7d16fe2de42a684830ec10a5e061800d251a01cc0618e951d42086621f82e080e701cc2b4856300022dfc5bc8449089e11742418218850f00342b38563062238f46d286f9026234ac139c81f0a0101ce0068073045b4a347404073801a01cc0c0d28d06f901ce006822d04e6170c141880b0f76060475080730d263a1c315832310fa1cec3a28021068e22641aa815708960d42141c1c119a90606006822d1c7a0c446d285b900020602139c22d1d360f8c40587bb04e501ce0068805102215a42b2807317ba1024214861f05ee3a52139c00d1d3602741888da484bf1254247929b08960194560422da51a0032061c00d018633f4116928d1a3108b62618d33096634b41398d1f018633f4006830f004208b440b87bb04be0c446878d03080e212c69c82270b8617941b1861684e7030c67e800d04e6201440884c3096634cc696830f0d56008460b8d23036611ec69e8d0b0b921d0c76d862d05364d7a139c1c1197508ee188800c845b030c67e800d0c7e1aac9b984db182e143469181b31a7a172415741e78d4a038c25041ab88720b82061c00d0996192c68c40318c52) (ReplayFast.packedGroup 6 0x48ec0158551005a05fc000883f034e22d401186530ca21cfc332810500ca09e46cd80e1114d00b600f8029247620fc038929b074200cc011802d005e0952011c13b14ee008a015c02b006200ce1d0831c80631d4c1d0802b006600a4018801f0932062c18b89eb05f900ce015802900e2007c449923b0ea6173441f81a7007219441678a6b05a100c692c83992632062a015c02b003e00a4056402b80e2007c449929b005600b412a869704b60c2c017c05b028d00b603888b5011900ae09e82e2805300a4038801f11260e843a9802b040208fc108859d0e9d00ae0388029074212641e792f7063a0c54080927f0e9d00a600f802b074200a4038402b834e007c03883a1112600ac18e83150f5204240b6833f056646b402c820d016900ae015801f00e20cc41d093a1005a080411a85871a6e46b2016c04113d6059413d80b1027646b2015c5510bf648042334029a53649540a380f304561d32011c05f06cd007e0ea929b0255003609e800c8037194414d400d85da00340268063003e4a3c349868f0b92012c3db865d0c52006a00fc04b0f6e1a4c00f816505d6096200fc69304b5006e12d806d0099003600686930e09003609e8054800f18ac13e8e368007001c2658003003e003400d93631d01006e00d8cd50036008c6d280071c7a0904000802b26cd008e00380f70272006c0118e9b001a0c340f585e50b86001c096837d0ad215942b18029247a29b453c844f0e2e0cec23440298036001c0968001001a0c34730839b1c79008e003812d00360df407b801f001a15a40168da500820c342e8802900463a1c22482b103aa2952016c2451a5600ae006801b000e12dc74886ab025a00bc1be85690aca159c2b187b10f7220043cb8833035201a42808ddb0016131c37687f31d2a3a1c76d84090c423a82014c007025a159c2b180291025008e00f847b1c0a008c0168ea08047008c003812d0ad215942b385630c42102400583ed0f2a00a641885010df238f2011c01f044e091490f8da4800f007c0068029004600a400f800702e600ac0ac81c48057007c0b9800d006e007c0b98e2a800f00a4018801f005607544498033007605ac0038738807700a401581d5003e4af4019c01f001a01dc03c834f061218fc9b180491d22035c713402b803e00342b2803300fa01e403d81c502f605f404f802b0a3a049c9468da506fa01247438e051cc2205c14087c903c6265c5cf82c90afd00ce0068033006f4a34006801f007e228c74883091c4e38f41be8031003e00fc07186a503ce20bc3e982e9064203941a58dda806700c400f817b004205da018c003045a0032015c00d0d564994001801f068213741164029805600c400f800d0d5649940198029006e066c07d4029803e003435592650066224c075803f000601dc0148057098601ac75b4037803e00343559265006600fc01b807902d6029201bc01f001a1aac9328003036a0d3c26e8a1f09863ada019c0eb007e075445182b702d605cc050877f024606d2018c02b0006007c00681531ada00c406880cf01de01840fa89b70a1e13740c440318062361465f85670272356c09886f914ae217452f4031997e224c0018d6d02a600342b485650ac6170c2f281391ab604c452c8a5b14aa1c5c2278483067600c2015c02b096635ea018c5c30bca184a015c0310056007c00684b3021a3bfc2618ef902fa04640ea859305e63b2c02e8f04806308ec2598db4805700ac2598ce48057007c00685670ac612cc261810d1df205f408c8311025236d47258d2b0df209ca001c0310056000c01985b109963612019c031005600ec00184cb197e36141018d5a80630034188800305fd00ae00d8cd50036007c0018e9b07c6201440880371d220124015806b1ace202c3cc805104960fb2015c01b00063a6c74a8cd5098e0a1c6b34003801a000c01586ab0066072c09e80310e8a013c01087808063115c5668030809f052c39d833a80670034019813d009d00c63c085c3165600c429a404f8b8607e49dc82a106762caa019c02b000600cc0278cf48067006c750800d0b8603140258cf500660704028880b0f32019c1138233026a37ca027c01b1d4207044028811003e27ac0278edd08f63864656803f0996362a027c01f001a38dc363803f0322362a015c003006e3c1401b8ce503822014408880b0f1a04f4086801f001a013c706828f08f637940398eca800700ac00d8037001a0df4086832f0b6e000c35581c103721e143fb886f099610e40a98c17054901ae50f81d517c900ae31d803705c200ac21184390b6e01fc0e0806f10161e640358de5046e392a035c03700fe0704405879900de132c0358deb046e03d203fc01f19ca33a41118cdc80df00342e1803303820144405879900de03140258067044e04d2037c037003e01bc7658ef90996164c6bd406f803e132c0358ed100de35fa035c01f001a088c1308a1f02fa039a015c00d0b86006c00f85670ac6335402881c11016201c402879910622044024802b00d601fc6b383ed025a089c10e850080ff00fc053406b801a170c062804b026a086c11381ad1b4900ae00d801f19aa070440288110092202c3cc8051001a00dc74886ab0b86376c026806b018a07bc133823307da019c6b3802b061e0f32035c8930036003401b8e910d56170c00f8495091e))) (q (q (ReplayFast.packedGroup 6 0xbe0008311107e0a3497a824f004f1c1407040178326154c07040158a92082a009c02304b500460088013000b0014133401380e2011412d802305b600460838011000200540c383bc80230114038825b04a2179c01181a7008e00fc00b80130022089415d860f077a0f0c0ce91ad16e60e440138339035e00bc31b846106be08d2013c87104ca0e4c9af401d871e0782004cb8516fe00245b24005800a00040ea8b5e800b0da40028071034e007c00e4005a64e00141048031000a00cc03881a707b6083c103929d02160754025800103ba08143938a8117062e045c2802504d22de499d837302e20b843ec8455004e2df2018c00100610016000800500630754511401d83ba0f6c108820f253a02dc540828b058e0a6400e81bf04b500160d38071016e4a741ed820f000a00c40ee836880630a2c069400580e24c9c0d3810b03aa00040188a9d01f20b7c002403180e2069c05b8c190062073c05b83db041e088460c80a101de00dc02580da806700040d3807102162d3a005c01b00161d243a18705003e00cc17c80a901063f244f08c6f18922e0c564847507023f3c5058c26806707543a1800b0e0a045a00dc7490e86002c010801b0096007c05482f90002020c5c1400b8e7e0d1c2e08749001604f401a8033092a051c13f92352402099a01ac7430e921cfc1a385c1001600d401d803d004204f40198075017205d201ec005222e135487f403b806a1cfc1a385c100161d0c15e88b10652229a01ac5c10e921d0c01d40338e861c1495687490e860c7c458813d012a129c453401d8e021b7436c8032802b4774436400b8c32008c3094007808619bc94480070b2e0dd431682950dba06dc0008048800f012c449829a800b001400a903a800b0014816805d000a40b400580072066172c7a5801d033e16f48b587c71f260044063838d205e00d4349937b1162059a01acf4b003a067c11e81f32072096c3828336803b0014325902c800b001c81980152076007481c8035002a40ec0028f9300160b8421290310c5621f400390330016005481d83d50332145a01ac0051f263d2c00390330cfa013417080c7049610940fd90310fe640ba002c00505fe001c819801520760076349800b057e23ac3a186fb04d50016005801520760aa48158007206601042e6928f02ca0a1439a81a7077a407c00083970eba0dbc002901b04b20134151809b1682007c09940058eba1cd400280d103120cb418940058eba00140bc883f0746085200ac01505c1002e00e93a100163e4c81b902d08760b8200ed037003a130c816401d80163e4c81b803d201e002c7c9801d207202743d88785206e46c41708013085200d4818401d80163e4c81b80072066014481d8693003a0b842148097206100767a5900f00163e4c00e903680a3002c7c98219206d00f610c903a806b3d2c00390330e663474367902e803b016421d902c80174b1c8169037000e40cc00582e1084240c40ef938f0c5640bc220801d05ce40e200ecf4b000e40cc160824b03fa0ae433e80c505dd002e81b92c7205a06ac81d4007800e40b400e800b102a3e4a00ec007205a00d42e5801c806b40e40058f93000e40b4231903b26c601540cf401d80163e4c003916b2059002e7a58007205a0174003902d001616f4028400b847a007481c8463011603544498001000e40b41b28099205e40c41bb800b20750076003902d08c617cc02b4007806a001c3449038800f3d2c1ea8007201e00747c9843100b10076003900f007a40ec7a583d50002018a003c03d20763d2c02d82cd000e059480d801d263203344b183e680b700047a58f930192118c06a8990807b1a1c01ac035207610bc1704035800200f480f805b1f264c647a58165006a403c02f89a4807b000401e405f87aa018201ec05f201e016c7c983d5007a40ec7a58063806a2694030c419085a40c481b862b0de2190201ec05f201e00f4217862304ed017e02d8f9305c2001e020842f083240ec81885cd000d016e21882e080af0b8402d903b206640e421b8f9326c6015c0cf405da742403a02dd0392066033412593a11182096c4bd405980020e2481640578be61aec02ac7050be61bcc81986830c761a746374015802a0144816843d084610e42178f93206240dc81982230c810146325819e802b1aec02884b5206a131481b8015206210ac9638f9280a340b428b8243087a108c2178f932062088c819404f86f21b32024c547009219d43828c8704b609641038b65170a2dec51181c30222099c6aa8b4f05be1b5c19387d50fd6141443c8a9d06f20c1c5ad4049877a251412d4035847a091c807401d84623d2c119901a801703242dc803510aa1ee4005837e801f037c0aa85bb0a6a09b496b400d801a4764172400d8096224c007800d0b3e0a6a006c00f0096224c006859705350036021800f0096224c38186dd0eba01c4382835504b6003c0218705009200340388a7d061a07fc00e81e90255007600f801d03ea0c0c414404980861c1402180710622096a007c00f0087008c038403ba74202aa01bc27f253900ce0ee82d3111100c6021881507be1c12016c04b005900be3ae86dd01f9008e000861100462d7a016c01f015100ae5bf8a9d00532d6c9688b8480470c6c5028ddc803f007c365929b03ad000e0018196803f00a4038801f1126) (ReplayFast.packedGroup 5 0x2e143ba863b02e22a7417c854b257605145ad8b7d00324a82003c0230026099c6aa866f0002001c4c88b7f00120b842398015028e390c06082588013008c34e936908c60022003c007029a0e54011801304ce00346eb801780a6096a006c023045d001e00b80070026099c000889305c2006c0a39305041e2d945bf8b8516b60a441bc80bf0d9a21cc006401b802e008c00982671aaa00045eb8b6501e22dfc5c2804f16b5005e00982670002118c00b40078026099c0008007002a005e9808ba6802b008c009826717ae35540008008800f008c00982671aaa00042318007001303c40044007800e004e00080130046005445a91dd23b2185417684630cfa236c46b802b132100568ec80010c2a2a7400991dd0716118c33e800119ee236c46b899100522dfa009c013000247745bf4013802a15cc8b98001078647640ce81a705122a748d68cf70c2a09740094015a3ba33dc8ec91c300020a240ec8b7f170a2a74900825d077a0f0c3f2801d16b5004e5c287e516b500260048a9c802301c40e482930c5621c432c800100e20724438801111260a4c06c804d0d1e1fcc009826723ba47645bf82f1153a15047e840138c5608445ac833d0a6a480405e835704e9004614981c90c5602cc13f821701a6076c1334007800e099a007c319001e01c40098010801f01c400880231aaa069c00080f700420c442e68127047e0844107801f0b3e154c00b91ad04ba006c0828169153a06ec0438229004e003c0a48ba9002a2d8a013c00105c203c4017401b8022008403880230b3e154c0d3800101c236fc00d83cf0b3a0ce200bc23f00e200440118d551076050c00b401f80e208fc10885cd022a092441d80168023196c013801f107e00440d3824d0242095c038828d041a48040de803100020b84040866501d21b2c3a18136806320fc03881a7002203fc090862d0471009e41f81a70022173401380ff1a6e0482013c5cd1a6e005e0d38311008a049c00b8027107e06f4090858701d60504018800b2742063a013c027002e049c0d3816f060a0c4402282e10be200bc18c91ad0242161c075803181be19941a6402f803619941494027802e069c0b785cd06220114010862b004e1974315801f00360f3c0428342804f18ac0d3883f037a0a3432b92010242069405d82110016167420b80eb0a3d005e0d3800102de173418283110042005c3158027107e0a3432b92f50422079407040278c56069c00085cd0042008c2a980e1058600e432e4017824e00040b785cd060a0c440228021005e003401180170ca246cc06f82e1004e3554044826304a609bc4b88536804f008c0008311004d)) (q (ReplayFast.packedGroup 2 0x45b28b851bae1dd4004800306e60de45ad814d002d000e00080230026099c6aa8b4f031a288c08782df03a6264457a8b79015e2d940e3866f0d2e0d241dd87ef0fe21f5c001813f0342003408e8207004a044c42e8b7a801b008c33e8001044e0e5402990f521da003c840838305a900264c88b65038e) (q (ReplayFast.packedGroup 1 0x4038400385b6004c03840018046004c1338d550cde00040018697116a00b407882e1255a002c00840038026099c3378023000e1a5c57a8b5905c2) (ReplayFast.packedGroup 0 0x2001499380018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31449 : (runProg 6 (evenMask 217) (s31449,get4 s31449 0) p31449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h42 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7020,(R u1 Z3 1)⟩,⟨(R u90 Z905 90),Z4903,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1892,Z5660,Z1892,Z1892⟩,⟨(R Z2672 u36 36),Z6308,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7227 u92 92),(R u65 Z233 65)⟩,⟨Z1081,Z5052,Z1081,Z1081⟩,⟨(R Z2056 u36 36),(R Z5808 u102 102),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2870,Z6535,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z491 90),Z4498,(R Z7646 u92 92),(R u90 Z491 90)⟩,⟨(R u90 Z1320 90),Z5245,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6034,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6664,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z717,Z4780,Z717,Z717⟩,⟨Z1514,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1514,Z1514⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z6829 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7071,(R u65 Z29 65)⟩,⟨Z966,(R Z4941 u86 86),Z966,Z966⟩,⟨Z1929,(R (R Z5712 u36 36) u100 100),Z1929,Z1929⟩,⟨(R u49 Z2706 49),(R Z6402 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z284,Z4006,Z7253,Z284⟩,⟨Z1129,(R Z5085 u86 86),Z1129,Z1129⟩,⟨Z2109,Z5859,Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6563,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4572 u36 36) u100 100),(R Z7685 u92 92),(R u79 Z555 79)⟩,⟨Z1343,(R (R Z5274 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3175,Z6701,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4800,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1545 90),(R Z5412 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),Z6192,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,(R Z6905 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z7126,(R u65 Z67 65)⟩,⟨Z984,Z4980,Z984,Z984⟩,⟨Z1977,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1977,Z1977⟩,⟨Z2767,(R Z6458 u92 92),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z4146,Z7350,(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),(R (R Z5151 u36 36) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2146 42),(R Z5960 u68 68),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z2987 u26 26),Z6598,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),Z4716,Z7721,(R u15 Z620 15)⟩,⟨Z1403,(R Z5316 u86 86),Z1403,Z1403⟩,⟨Z2363,Z6098,Z2363,Z2363⟩,⟨Z3212,(R Z6728 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z763 15),Z4836,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5458,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2568 113),Z6223,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3505,Z6942,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3800,Z7162,Z158⟩,⟨Z1038,(R Z5023 u102 102),Z1038,Z1038⟩,⟨Z2029,(R (R Z5778 u36 36) u100 100),Z2029,Z2029⟩,⟨Z2806,Z6495,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z415 1),(R Z4282 u86 86),Z7443,(R u1 Z415 1)⟩,⟨(R u24 Z1207 24),(R Z5197 u86 86),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2235,(R Z6003 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z6626,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z692,Z4749,Z7801,Z692⟩,⟨Z1481,(R Z5360 u86 86),Z1481,Z1481⟩,⟨Z2401,Z6127,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z6764 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z810,(R (R Z4866 u36 36) u100 100),Z810,Z810⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z6986,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7034,(R u1 Z7 1)⟩,⟨Z940,Z4917,Z940,Z940⟩,⟨Z1897,(R (R Z5671 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2682,Z6314,Z2682,Z2682⟩⟩,⟨⟨Z244,Z3881,(R Z7235 u92 92),Z244⟩,⟨Z1085,Z5058,Z1085,Z1085⟩,⟨Z2076,(R Z5812 u102 102),Z2076,Z2076⟩,⟨(R u24 Z2878 24),Z6540,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4518 u102 102),(R Z7651 u92 92),(R u90 Z502 90)⟩,⟨(R u90 Z1324 90),Z5255,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2321,Z6042,Z2321,Z2321⟩,⟨(R u63 Z3127 63),Z6670,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z721,(R Z4784 u86 86),Z721,Z721⟩,⟨(R Z1521 u26 26),(R (R Z5386 u86 86) u102 102),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2518 49),Z6162,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z6868 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,Z7080,(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R Z4950 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1933,(R (R Z5716 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u113 Z2731 113),Z6412,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4034,Z7270,(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,Z5099,Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z5869,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z565,(R (R Z4580 u36 36) u100 100),Z7689,Z565⟩,⟨Z1381,(R Z5284 u102 102),Z1381,Z1381⟩,⟨Z2350,Z6076,Z2350,Z2350⟩,⟨Z3194,Z6706,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),(R Z4804 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5417 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6198,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z6910,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7135,(R u65 Z71 65)⟩,⟨(R u24 Z988 24),Z4991,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2004,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2004,Z2004⟩,⟨Z2774,(R Z6470 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z366,(R Z4190 u86 86),(R Z7423 u92 92),Z366⟩,⟨(R u24 Z1192 24),(R (R Z5155 u36 36) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5966 u68 68),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3002,Z6604,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),Z4734,Z7731,(R u79 Z645 79)⟩,⟨Z1413,(R Z5325 u86 86),Z1413,Z1413⟩,⟨(R u42 Z2367 42),Z6103,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3223,(R Z6733 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4849 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5462,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6230,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3525,(R Z6971 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3823,(R Z7176 u92 92),(R Z165 u36 36)⟩,⟨Z1064,(R Z5027 u102 102),Z1064,Z1064⟩,⟨Z2034,(R (R Z5783 u36 36) u100 100),Z2034,Z2034⟩,⟨(R u127 Z2834 127),Z6504,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4303 u86 86),Z7488,(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z5204 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2240 u108 108),(R Z6015 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z6639,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,Z4757,Z697,Z697⟩,⟨Z1494,(R Z5365 u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6132,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4879,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),Z5600,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6278,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,Z6991,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7042,(R u65 Z19 65)⟩,⟨Z950,Z4926,Z950,Z950⟩,⟨(R Z1919 u102 102),Z5700,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z6334,Z2691,Z2691⟩⟩,⟨⟨Z263,Z3886,Z7239,Z263⟩,⟨(R u24 Z1089 24),(R Z5064 u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2080 u102 102),Z5832,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2891,Z6547,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z519 15),Z4542,(R Z7669 u92 92),(R u15 Z519 15)⟩,⟨(R u90 Z1334 90),Z5260,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2329,(R Z6056 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z6691,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1529,(R Z5391 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6168,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z6886,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z7110 u92 92),(R u1 Z38 1)⟩,⟨(R u24 Z975 24),Z4955,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨(R u113 Z2739 113),Z6436,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4084 u36 36) u100 100),Z7290,(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),Z5136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5891,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u113 Z2953 113),Z6579,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4590 u102 102),Z7696,(R u44 Z585 44)⟩,⟨(R Z1389 u92 92),Z5307,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u42 Z2354 42),Z6086,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3199,Z6711,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),Z4809,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5440,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6207,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z6917,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3769,Z7146,(R u1 Z92 1)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z5010,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2010,(R (R Z5764 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2781,(R Z6480 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z394,(R Z4270 u86 86),(R Z7430 u92 92),Z394⟩,⟨(R u24 Z1196 24),(R Z5164 u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 Z2154 42),(R Z5986 u68 68),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3012 u106 106),Z6615,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4739,Z7741,(R u79 Z656 79)⟩,⟨Z1447,(R (R Z5343 u86 86) u102 102),Z1447,Z1447⟩,⟨Z2384,Z6110,Z2384,Z2384⟩,⟨(R Z3227 u128 128),(R Z6747 u68 68),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z787 79),Z4856,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6242,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3560,(R Z6978 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,(R Z7190 u92 92),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),Z5035,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2044,(R (R Z5787 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u127 Z2846 127),Z6520,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4332 u36 36) u100 100),(R Z7636 u92 92),(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),Z5211,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6020 u68 68),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3084,Z6648,Z3084,Z3084⟩⟩,⟨⟨Z706,(R Z4768 u86 86),Z706,Z706⟩,⟨Z1499,(R Z5370 u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6789 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4890,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),(R (R Z5614 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,Z6999,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7053,(R u65 Z23 65)⟩,⟨Z960,Z4934,Z960,Z960⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨(R Z2697 u100 100),Z6343,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z270,(R Z3988 u86 86),Z7244,Z270⟩,⟨Z1093,(R Z5073 u86 86),Z1093,Z1093⟩,⟨(R u42 Z2084 42),Z5837,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2909 u88 88) u128 128),Z6558,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7674 u92 92),(R u79 Z544 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5266,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2341,Z6063,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4795 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1536,(R Z5404 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6182,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z6899,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7115 u92 92),(R u1 Z43 1)⟩,⟨Z980,Z4962,Z980,Z980⟩,⟨Z1941,Z5748,Z1941,Z1941⟩,⟨Z2750,(R Z6450 u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z335 79),Z4108,(R Z7332 u92 92),(R u79 Z335 79)⟩,⟨(R u24 Z1184 24),Z5145,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 Z2141 42),(R Z5954 u68 68),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2961,Z6588,Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4680,Z7708,(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1399,Z5311,Z1399,Z1399⟩,⟨(R u42 Z2359 42),Z6091,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3203,(R Z6716 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4828 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u24 Z1617 24),Z5453,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2548 49),Z6218,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z6935,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,Z7156,(R u65 Z128 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R Z5016 u36 36) u100 100),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2024,(R (R Z5774 u36 36) u100 100),Z2024,Z2024⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6490 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4274 u36 36) u86 86) u100 100),Z7436,(R (R Z404 u68 68) u88 88)⟩,⟨(R u24 Z1200 24),Z5188,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2191 44),(R Z5994 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3045 127),Z6620,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4743,Z7757,(R u79 Z660 79)⟩,⟨Z1470,(R Z5352 u86 86),Z1470,Z1470⟩,⟨(R Z2397 u106 106),(R Z6122 u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3239 63),(R Z6753 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4862 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5484,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2596 49),Z6254,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3578,Z6982,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,Z7194,(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),Z5047,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2051 u36 36),(R Z5795 u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2852 127),Z6528,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4474 u36 36) u100 100),(R Z7642 u92 92),(R u42 Z472 42)⟩,⟨Z1274,Z5219,Z1274,Z1274⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6027 u68 68),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u44 Z3091 44),Z6659,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z712,Z4773,Z712,Z712⟩,⟨Z1504,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1504,Z1504⟩,⟨(R (R Z2501 u108 108) u128 128),Z6146,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u63 Z3270 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z887,Z4899,Z887,Z887⟩,⟨Z1873,Z5647,Z1873,Z1873⟩,⟨(R Z2668 u36 36),Z6292,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3633,Z7010,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7021,(R u1 Z4 1)⟩,⟨(R u90 Z910 90),Z4906,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1893,Z5661,Z1893,Z1893⟩,⟨(R Z2673 u36 36),Z6310,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R Z7228 u92 92),(R u65 Z237 65)⟩,⟨Z1082,Z5053,Z1082,Z1082⟩,⟨Z2064,(R Z5809 u102 102),Z2064,Z2064⟩,⟨Z2871,Z6536,Z2871,Z2871⟩⟩,⟨⟨Z496,Z4502,(R Z7648 u92 92),Z496⟩,⟨(R u90 Z1321 90),Z5247,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z6035,Z2295,Z2295⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6666,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z718,Z4781,Z718,Z718⟩,⟨Z1515,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1515,Z1515⟩,⟨(R u49 Z2510 49),Z6158,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z6837 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,Z7072,(R u65 Z30 65)⟩,⟨Z967,(R (R (R Z4942 u36 36) u86 86) u100 100),Z967,Z967⟩,⟨Z1930,(R (R Z5713 u36 36) u100 100),Z1930,Z1930⟩,⟨(R u49 Z2707 49),Z6406,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4008,Z7254,(R Z294 u86 86)⟩,⟨(R u24 Z1130 24),(R Z5086 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨(R u49 Z2921 49),Z6564,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4574 u36 36) u100 100),(R Z7686 u92 92),(R u79 Z556 79)⟩,⟨Z1345,(R (R Z5275 u36 36) u100 100),Z1345,Z1345⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨Z3177,Z6702,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4801,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1550 u86 86),(R Z5414 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2536 113),Z6194,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z6906,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7127,(R u65 Z68 65)⟩,⟨Z985,(R (R Z4981 u36 36) u100 100),Z985,Z985⟩,⟨Z1978,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1978,Z1978⟩,⟨Z2768,(R Z6460 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4150 u36 36) u100 100),Z7351,(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),(R (R Z5152 u36 36) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5962 u68 68),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2992,Z6599,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z621 15),Z4722,Z7727,(R u15 Z621 15)⟩,⟨Z1404,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1404,Z1404⟩,⟨Z2364,Z6099,Z2364,Z2364⟩,⟨Z3220,(R Z6729 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z764 15),Z4838,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5459,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2569 113),Z6226,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,Z6943,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z162,Z3810,Z7170,Z162⟩,⟨Z1046,(R Z5024 u102 102),Z1046,Z1046⟩,⟨Z2030,(R (R Z5779 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z6496,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),Z7451,(R u1 Z426 1)⟩,⟨Z1235,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R Z6006 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6627,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,Z4750,Z7806,Z694⟩,⟨Z1482,(R Z5361 u86 86),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6767 u68 68) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4868 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5506,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),Z6270,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3595,Z6988,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7036,(R u1 Z8 1)⟩,⟨Z941,Z4920,Z941,Z941⟩,⟨Z1911,(R Z5678 u102 102),Z1911,Z1911⟩,⟨Z2684,Z6319,Z2684,Z2684⟩⟩,⟨⟨Z247,Z3882,(R Z7236 u92 92),Z247⟩,⟨Z1086,Z5061,Z1086,Z1086⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5813 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2880,Z6543,Z2880,Z2880⟩⟩,⟨⟨(R Z507 u106 106),Z4522,(R Z7659 u92 92),(R Z507 u106 106)⟩,⟨(R u90 Z1331 90),Z5257,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2326,Z6043,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6671,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z722,(R Z4786 u86 86),Z722,Z722⟩,⟨(R Z1525 u26 26),(R (R Z5387 u86 86) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2524 49),Z6163,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z6878 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3699,(R Z7107 u92 92),Z35⟩,⟨Z972,(R Z4951 u86 86),Z972,Z972⟩,⟨Z1934,(R Z5722 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4036,Z7276,(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R (R Z5128 u36 36) u100 100),Z1171,Z1171⟩,⟨(R Z2133 u106 106),Z5870,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6570,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z579,(R (R Z4584 u36 36) u100 100),Z7693,Z579⟩,⟨Z1382,Z5289,Z1382,Z1382⟩,⟨Z2351,Z6078,Z2351,Z2351⟩,⟨Z3195,Z6707,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),Z4805,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5432,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6202,Z2541,Z2541⟩,⟨Z3458,Z6914,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3764,Z7136,(R Z87 u68 68)⟩,⟨(R u24 Z989 24),(R (R Z5002 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2006,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2006,Z2006⟩,⟨Z2775,(R Z6471 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z369 24),Z4210,(R Z7424 u92 92),(R u24 Z369 24)⟩,⟨(R u24 Z1193 24),(R (R Z5156 u36 36) u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5970 u68 68),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u90 Z3004 90),Z6607,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4735 u86 86),Z7732,(R u79 Z646 79)⟩,⟨Z1414,(R Z5326 u86 86),Z1414,Z1414⟩,⟨Z2368,Z6104,Z2368,Z2368⟩,⟨(R Z3224 u128 128),(R (R Z6736 u68 68) u92 92),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4850 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6231,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3547,(R Z6972 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3828,Z7177,(R Z166 u36 36)⟩,⟨Z1065,(R Z5028 u102 102),Z1065,Z1065⟩,⟨Z2038,(R (R Z5784 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u127 Z2837 127),Z6510,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4326,(R Z7633 u92 92),(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R Z5205 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R Z6016 u68 68),Z2241,Z2241⟩,⟨Z3068,Z6640,Z3068,Z3068⟩⟩,⟨⟨Z702,(R (R Z4758 u36 36) u100 100),Z702,Z702⟩,⟨Z1495,(R Z5367 u86 86),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6134,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6782 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4880,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,Z5605,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6279,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z6993,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z7049,(R u65 Z20 65)⟩,⟨Z951,(R (R Z4927 u36 36) u100 100),Z951,Z951⟩,⟨(R Z1920 u102 102),Z5701,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2694 u100 100),Z6336,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z267,Z3978,Z7240,Z267⟩,⟨(R u24 Z1090 24),Z5069,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2081 u100 100),Z5833,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2897,Z6548,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z531 15),Z4546,(R Z7670 u92 92),(R u15 Z531 15)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5263,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2330,Z6058,Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6692,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4790 u86 86) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1530,(R Z5392 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6170,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R Z6889 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,(R Z7111 u92 92),(R u1 Z39 1)⟩,⟨(R u24 Z976 24),(R (R Z4956 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1938,Z5739,Z1938,Z1938⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4098,Z7292,(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),Z5137,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5915,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u113 Z2955 113),Z6580,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4617 u102 102),Z7697,(R (R Z612 u68 68) u92 92)⟩,⟨(R Z1390 u92 92),Z5308,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2356,Z6087,Z2356,Z2356⟩,⟨Z3200,Z6712,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),Z4810,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5442,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z6921,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7150,(R u1 Z104 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z5012 u36 36) u100 100) u102 102),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2015,(R (R Z5765 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2790,(R Z6482 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4271 u86 86),(R Z7432 u92 92),(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 Z1197 24),Z5170,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2155 42),(R Z5990 u68 68),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3025 63),Z6616,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4740,Z7742,(R u79 Z657 79)⟩,⟨Z1452,(R Z5349 u86 86),Z1452,Z1452⟩,⟨Z2390,Z6112,Z2390,Z2390⟩,⟨(R Z3229 u128 128),(R Z6748 u68 68),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u79 Z788 79),Z4857,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5471 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6246 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3561,(R Z6979 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3843,Z7191,(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),Z5043,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2045,(R Z5790 u102 102),Z2045,Z2045⟩,⟨(R u127 Z2847 127),Z6522,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4356,(R Z7637 u92 92),(R u65 Z452 65)⟩,⟨(R u90 Z1267 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2248 44),(R Z6022 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6651,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z708,Z4769,Z708,Z708⟩,⟨Z1500,(R Z5371 u86 86),Z1500,Z1500⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z6790 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z864,Z4891,Z864,Z864⟩,⟨(R Z1815 u100 100),(R Z5622 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2647,Z6287,Z2647,Z2647⟩,⟨Z3619,Z7000,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R Z7056 u92 92),(R u65 Z24 65)⟩,⟨Z961,Z4935,Z961,Z961⟩,⟨Z1926,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1926,Z1926⟩,⟨(R Z2698 u100 100),Z6346,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z272,Z3990,Z7245,Z272⟩,⟨Z1094,(R Z5077 u86 86),Z1094,Z1094⟩,⟨(R u42 Z2086 42),Z5853,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z2910 u88 88) u128 128),Z6559,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4560 u36 36) u100 100),(R Z7677 u92 92),(R u79 Z545 79)⟩,⟨(R u90 Z1339 90),Z5267,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2342,Z6064,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6698,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4796 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u90 Z1538 90),(R Z5405 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2532 113),(R Z6186 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7116 u92 92),(R u1 Z44 1)⟩,⟨(R u24 Z981 24),Z4963,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨Z2753,(R Z6454 u92 92),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z4114,(R Z7339 u92 92),(R u79 Z340 79)⟩,⟨(R u24 Z1185 24),Z5146,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2142 42),(R Z5955 u68 68),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2965,Z6590,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4686,Z7710,(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1400,Z5312,Z1400,Z1400⟩,⟨(R u42 Z2360 42),Z6092,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3208,(R (R Z6719 u68 68) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),(R Z4829 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R (R Z5454 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6219,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z6936,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,Z7157,(R u65 Z129 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R Z5017 u36 36) u100 100),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2025,(R (R Z5775 u36 36) u100 100),Z2025,Z2025⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6491 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z4275 u36 36) u86 86) u100 100),Z7437,(R (R Z405 u68 68) u88 88)⟩,⟨(R u24 Z1201 24),(R Z5193 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2229,(R Z5998 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z6622,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z4745,Z7758,Z671⟩,⟨Z1471,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1471,Z1471⟩,⟨(R Z2398 u102 102),(R Z6123 u92 92),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6757 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4863 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5495,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6255,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3585,Z6983,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,Z7195,(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),Z5049,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2052 u36 36),(R Z5803 u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2855,Z6530,Z2855,Z2855⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4476 u36 36) u100 100),(R Z7643 u92 92),(R Z480 u26 26)⟩,⟨Z1280,Z5236,Z1280,Z1280⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6030,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3099,Z6660,Z3099,Z3099⟩⟩,⟨⟨Z714,(R (R Z4774 u36 36) u100 100),Z714,Z714⟩,⟨Z1508,(R (R (R Z5376 u36 36) u86 86) u100 100),Z1508,Z1508⟩,⟨(R (R Z2503 u108 108) u128 128),Z6147,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3271 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z888 u26 26),Z4900,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1874,Z5650,Z1874,Z1874⟩,⟨Z2669,Z6298,Z2669,Z2669⟩,⟨Z3635,Z7014,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7025,(R u1 Z5 1)⟩,⟨(R Z913 u86 86),(R Z4912 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1894,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨Z2678,Z6311,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3879,(R Z7230 u92 92),(R u65 Z238 65)⟩,⟨Z1083,Z5054,Z1083,Z1083⟩,⟨Z2065,(R Z5810 u102 102),Z2065,Z2065⟩,⟨(R u24 Z2872 24),Z6538,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4514 u36 36) u100 100),(R Z7649 u92 92),(R u90 Z497 90)⟩,⟨(R u90 Z1322 90),(R Z5249 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2300,Z6038,Z2300,Z2300⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6667,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z719,Z4782,Z719,Z719⟩,⟨Z1516,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6159,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z6841 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7074,(R u65 Z31 65)⟩,⟨Z969,(R Z4944 u86 86),Z969,Z969⟩,⟨Z1931,(R (R Z5714 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4010 u36 36) u100 100),Z7255,(R Z295 u102 102)⟩,⟨(R u24 Z1135 24),Z5091,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2128,Z5867,Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z6566,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4576 u36 36) u100 100),(R Z7687 u92 92),(R u79 Z557 79)⟩,⟨Z1355,(R Z5281 u102 102),Z1355,Z1355⟩,⟨Z2348,Z6072,Z2348,Z2348⟩,⟨Z3184,Z6703,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z748 79),Z4802,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,(R Z5415 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6195,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z6907,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,Z7131,(R u65 Z69 65)⟩,⟨Z986,Z4988,Z986,Z986⟩,⟨Z2001,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2001,Z2001⟩,⟨Z2769,(R Z6462 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z353,(R (R Z4152 u36 36) u100 100),Z7395,Z353⟩,⟨(R u24 Z1190 24),(R (R Z5153 u36 36) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5963 u68 68),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u90 Z2995 90),Z6600,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4731,Z7728,(R u15 Z622 15)⟩,⟨Z1411,(R Z5323 u86 86),Z1411,Z1411⟩,⟨(R u42 Z2365 42),Z6100,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3221,(R Z6731 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z765 15),Z4845,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5460,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6227,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,Z6944,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3813,Z7171,(R Z163 u36 36)⟩,⟨Z1048,(R Z5025 u102 102),Z1048,Z1048⟩,⟨Z2032,(R (R Z5780 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u63 Z2824 63),Z6498,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u86 86),Z7459,(R u65 Z434 65)⟩,⟨Z1251,(R (R Z5199 u86 86) u102 102),Z1251,Z1251⟩,⟨(R Z2237 u108 108),(R Z6007 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6628,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,Z4751,Z7807,Z695⟩,⟨Z1490,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6776 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4873 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5589 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),Z6271,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3596,Z6989,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z7038,(R u1 Z9 1)⟩,⟨Z948,(R Z4921 u86 86),Z948,Z948⟩,⟨Z1912,(R Z5679 u102 102),Z1912,Z1912⟩,⟨Z2686,Z6327,Z2686,Z2686⟩⟩,⟨⟨Z261,Z3884,(R Z7237 u92 92),Z261⟩,⟨(R u24 Z1087 24),Z5062,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5815 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2886,Z6544,Z2886,Z2886⟩⟩,⟨⟨Z512,Z4534,(R Z7660 u92 92),Z512⟩,⟨(R u90 Z1332 90),(R (R Z5258 u36 36) u100 100),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2327,(R Z6054 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z723,(R Z4787 u86 86),Z723,Z723⟩,⟨(R Z1526 u26 26),(R (R Z5388 u86 86) u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2525 113),Z6164,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6881 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R Z7108 u92 92),(R u1 Z36 1)⟩,⟨Z973,Z4953,Z973,Z973⟩,⟨Z1935,(R Z5723 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2733 113),Z6419,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4038,Z7281,(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R Z5129 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2134 u106 106),Z5871,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6572,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4586 u36 36) u100 100),Z7694,(R u44 Z580 44)⟩,⟨Z1387,Z5299,Z1387,Z1387⟩,⟨Z2352,Z6079,Z2352,Z2352⟩,⟨Z3196,Z6708,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),Z4807,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5434 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),Z6203,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z6915,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7143,Z88⟩,⟨Z990,Z5004,Z990,Z990⟩,⟨Z2007,(R (R Z5762 u36 36) u100 100),Z2007,Z2007⟩,⟨Z2776,(R Z6478 u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u24 Z372 24),(R Z4262 u86 86),(R Z7426 u92 92),(R u24 Z372 24)⟩,⟨(R u24 Z1194 24),(R Z5160 u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5978 u68 68),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u90 Z3006 90),Z6608,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4736,Z7733,(R u79 Z647 79)⟩,⟨(R Z1415 u26 26),(R Z5341 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2377,Z6106,Z2377,Z2377⟩,⟨(R Z3225 u128 128),(R Z6737 u68 68),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z785 79),Z4853,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5468 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),Z6232,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3551,(R Z6974 u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3829,Z7185,(R Z167 u36 36)⟩,⟨Z1069,Z5032,Z1069,Z1069⟩,⟨Z2039,(R (R Z5785 u36 36) u100 100),Z2039,Z2039⟩,⟨(R u127 Z2840 127),Z6518,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4328,(R Z7634 u92 92),(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),(R Z5206 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6018 u68 68),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3071,Z6643,Z3071,Z3071⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨Z1496,(R Z5368 u86 86),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6783 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4881,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5606,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6280,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z6994,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z7051,(R u65 Z21 65)⟩,⟨Z952,Z4931,Z952,Z952⟩,⟨(R Z1922 u102 102),Z5702,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2695,Z6338,Z2695,Z2695⟩⟩,⟨⟨Z268,Z3982,Z7241,Z268⟩,⟨(R u24 Z1091 24),Z5070,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5835,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2906 u128 128),Z6555,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z539 79),Z4550,(R Z7671 u92 92),(R u79 Z539 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5264,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2338,Z6060,Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6694,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4791 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u90 Z1532 90),(R Z5394 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),Z6174,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R Z7112 u92 92),(R u1 Z41 1)⟩,⟨(R u24 Z977 24),(R Z4957 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1939,Z5740,Z1939,Z1939⟩,⟨(R u113 Z2744 113),Z6442,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4100,(R Z7295 u92 92),(R u79 Z331 79)⟩,⟨Z1181,(R (R Z5138 u36 36) u100 100),Z1181,Z1181⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5939,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u113 Z2956 113),Z6586,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4620 u102 102),Z7703,(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1392 u92 92),Z5309,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2357,Z6088,Z2357,Z2357⟩,⟨Z3201,(R Z6713 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),Z4811,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5443,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2546 49),Z6211,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,Z6930,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,Z7151,(R u65 Z126 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5013 u36 36) u100 100),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2016,(R (R Z5766 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2800 u102 102),(R Z6486 u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4272 u86 86),Z7434,(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1198 24),Z5179,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u42 Z2156 42),(R Z5991 u68 68),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3036 63),Z6618,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4741 u36 36) u100 100),Z7746,(R u79 Z658 79)⟩,⟨Z1464,(R Z5350 u86 86),Z1464,Z1464⟩,⟨(R (R Z2395 u102 102) u106 106),Z6118,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),(R Z6749 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z789 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,(R (R Z5472 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2593,(R Z6248 u92 92),Z2593,Z2593⟩,⟨Z3572,(R Z6980 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3854,Z7192,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z5044,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2046,(R Z5792 u102 102),Z2046,Z2046⟩,⟨(R u127 Z2849 127),Z6526,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z4362,(R Z7640 u92 92),Z455⟩,⟨(R u90 Z1268 90),(R Z5213 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2249 44),(R Z6023 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3086,Z6652,Z3086,Z3086⟩⟩,⟨⟨Z710,Z4771,Z710,Z710⟩,⟨Z1502,(R Z5372 u86 86),Z1502,Z1502⟩,⟨Z2478,Z6143,Z2478,Z2478⟩,⟨(R u63 Z3268 63),(R Z6791 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z885 u26 26),Z4892,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5630,Z1817,Z1817⟩,⟨Z2652,Z6290,Z2652,Z2652⟩,⟨Z3620,Z7001,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7069,(R u65 Z25 65)⟩,⟨Z964,(R Z4937 u86 86),Z964,Z964⟩,⟨Z1927,(R (R Z5709 u36 36) u100 100),Z1927,Z1927⟩,⟨(R Z2699 u100 100),Z6347,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z273,Z3992,Z7246,Z273⟩,⟨Z1095,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1095,Z1095⟩,⟨(R u42 Z2089 42),Z5857,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z2911 u88 88) u128 128),Z6560,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4568 u36 36) u100 100),(R Z7683 u92 92),(R u79 Z550 79)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R (R Z5268 u36 36) u100 100) u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2343,Z6066,Z2343,Z2343⟩,⟨(R u127 Z3165 127),Z6699,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4797 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1539 90),(R Z5408 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2533 113),Z6190,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z6901,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z7117 u92 92),(R u1 Z45 1)⟩,⟨(R u24 Z982 24),Z4965,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1943,Z5752,Z1943,Z1943⟩,⟨Z2755,(R Z6455 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),(R Z4126 u86 86),(R Z7341 u92 92),(R u79 Z341 79)⟩,⟨(R u24 Z1186 24),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2144 42),(R Z5958 u68 68),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2968 42),Z6592,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4710,Z7716,(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1401,(R Z5314 u86 86),Z1401,Z1401⟩,⟨(R u42 Z2361 42),Z6095,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3209,(R Z6720 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),Z4834,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z5455 u102 102),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2550 49),Z6220,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,Z6938,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3797,Z7159,(R u65 Z130 65)⟩,⟨Z1023,(R (R Z5018 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2027,(R (R Z5776 u36 36) u100 100),Z2027,Z2027⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6492 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z406,(R (R (R Z4276 u36 36) u86 86) u100 100),Z7441,Z406⟩,⟨(R u24 Z1202 24),(R Z5195 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2230,(R Z5999 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3050 127),Z6623,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4747,Z7766,Z688⟩,⟨Z1478,(R (R Z5354 u86 86) u102 102),Z1478,Z1478⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6124 u92 92),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6761 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4864 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5496,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3586,Z6984,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,Z7200,(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),Z5050,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2053 u36 36),(R Z5805 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2859,Z6532,Z2859,Z2859⟩⟩,⟨⟨Z486,(R Z4478 u102 102),(R Z7644 u92 92),Z486⟩,⟨Z1287,(R (R Z5237 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6031,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6662,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z715,(R Z4775 u102 102),Z715,Z715⟩,⟨Z1509,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1509,Z1509⟩,⟨(R Z2504 u128 128),Z6148,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R u63 Z3272 63),(R (R Z6826 u68 68) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z889 u26 26),Z4901,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1875,(R (R Z5653 u36 36) u100 100),Z1875,Z1875⟩,⟨(R Z2670 u36 36),(R Z6302 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3639,Z7015,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7026,(R u1 Z6 1)⟩,⟨Z917,Z4916,Z917,Z917⟩,⟨Z1896,(R (R Z5666 u36 36) u100 100),Z1896,Z1896⟩,⟨Z2680,Z6312,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R Z7231 u92 92),(R u65 Z239 65)⟩,⟨Z1084,(R Z5057 u86 86),Z1084,Z1084⟩,⟨Z2066,(R Z5811 u102 102),Z2066,Z2066⟩,⟨(R u24 Z2875 24),Z6539,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4516 u36 36) u100 100),(R Z7650 u92 92),(R u90 Z499 90)⟩,⟨(R u90 Z1323 90),Z5254,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2319,Z6040,Z2319,Z2319⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨Z720,Z4783,Z720,Z720⟩,⟨Z1520,(R (R Z5385 u86 86) u102 102),Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6160,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z6867 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7078,(R u65 Z32 65)⟩,⟨Z970,(R Z4949 u86 86),Z970,Z970⟩,⟨Z1932,(R (R Z5715 u36 36) u100 100),Z1932,Z1932⟩,⟨(R u113 Z2727 113),Z6411,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4012 u36 36) u100 100),Z7263,(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,Z5098,Z1167,Z1167⟩,⟨(R Z2130 u106 106),Z5868,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z562,(R (R Z4578 u36 36) u100 100),Z7688,Z562⟩,⟨Z1366,(R Z5282 u102 102),Z1366,Z1366⟩,⟨(R u42 Z2349 42),Z6075,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3190,Z6704,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4803 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5416 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6196,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z6908,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7133,(R u65 Z70 65)⟩,⟨(R u24 Z987 24),Z4989,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2002,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2002,Z2002⟩,⟨Z2773,(R Z6464 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u24 Z365 24),Z4168,Z7412,(R u24 Z365 24)⟩,⟨(R u24 Z1191 24),(R (R Z5154 u36 36) u100 100),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z5964 u68 68),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u90 Z2998 90),Z6603,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4733,Z7730,(R u15 Z634 15)⟩,⟨Z1412,(R Z5324 u86 86),Z1412,Z1412⟩,⟨(R u42 Z2366 42),Z6102,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3222,(R Z6732 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z766 15),Z4847,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5461,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6228,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3519,Z6945,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3817,Z7172,(R Z164 u36 36)⟩,⟨Z1063,(R Z5026 u102 102),Z1063,Z1063⟩,⟨Z2033,(R (R Z5782 u36 36) u100 100),Z2033,Z2033⟩,⟨(R u63 Z2826 63),Z6503,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4302 u86 86),Z7486,(R u65 Z437 65)⟩,⟨Z1254,(R Z5200 u86 86),Z1254,Z1254⟩,⟨(R Z2238 u108 108),(R Z6014 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z6631,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z696,(R Z4752 u86 86),Z7852,Z696⟩,⟨Z1491,(R (R Z5364 u86 86) u102 102),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6777 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5598 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3602,Z6990,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R Z7041 u92 92),(R u1 Z18 1)⟩,⟨Z949,Z4924,Z949,Z949⟩,⟨(R Z1918 u102 102),Z5694,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2688,Z6328,Z2688,Z2688⟩⟩,⟨⟨Z262,Z3885,Z7238,Z262⟩,⟨(R u24 Z1088 24),(R (R Z5063 u36 36) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5816 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2888,Z6546,Z2888,Z2888⟩⟩,⟨⟨(R u15 Z518 15),Z4538,(R Z7663 u92 92),(R u15 Z518 15)⟩,⟨(R u90 Z1333 90),(R Z5259 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2328,(R Z6055 u92 92),Z2328,Z2328⟩,⟨(R u127 Z3151 127),Z6690,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4788 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u90 Z1527 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),Z6167,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R Z7109 u92 92),(R u1 Z37 1)⟩,⟨Z974,Z4954,Z974,Z974⟩,⟨Z1936,(R Z5724 u102 102),Z1936,Z1936⟩,⟨(R u113 Z2738 113),Z6434,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4078,Z7288,(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5135,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6578,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4588 u36 36) u100 100),Z7695,(R u44 Z581 44)⟩,⟨(R Z1388 u92 92),Z5301,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u42 Z2353 42),Z6080,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3197,Z6710,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z753 79),Z4808,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5439,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),Z6204,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z6916,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7144,(R u1 Z91 1)⟩,⟨Z1000,Z5009,Z1000,Z1000⟩,⟨Z2009,(R (R Z5763 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2778,(R Z6479 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z383,(R Z4266 u86 86),(R Z7427 u92 92),Z383⟩,⟨(R u24 Z1195 24),(R Z5163 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 Z2153 42),(R (R Z5982 u68 68) u92 92),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u90 Z3009 90),Z6614,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4738,Z7739,(R u79 Z648 79)⟩,⟨(R Z1420 u26 26),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2378,Z6108,Z2378,Z2378⟩,⟨(R Z3226 u128 128),(R Z6746 u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z786 79),Z4855,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5469 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6234,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R Z6975 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z7186,Z194⟩,⟨(R Z1070 u86 86),Z5034,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2040,(R (R Z5786 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u127 Z2841 127),Z6519,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4330 u36 36) u100 100),(R Z7635 u92 92),(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),(R Z5207 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6019 u68 68),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3075,Z6647,Z3075,Z3075⟩⟩,⟨⟨Z705,Z4766,Z705,Z705⟩,⟨Z1497,(R Z5369 u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6785 u68 68),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4882,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z5607,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),Z6282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z6995,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z7052,(R u65 Z22 65)⟩,⟨Z953,Z4933,Z953,Z953⟩,⟨Z1923,Z5704,Z1923,Z1923⟩,⟨(R Z2696 u100 100),Z6342,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z269,(R Z3986 u86 86),Z7242,Z269⟩,⟨(R u24 Z1092 24),Z5072,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨(R (R Z2907 u88 88) u128 128),Z6556,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7672 u92 92),(R u79 Z543 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5265,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2339,Z6062,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6695,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4794 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1533 90),(R Z5395 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),Z6176,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z6891,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7114 u92 92),(R u1 Z42 1)⟩,⟨Z978,Z4958,Z978,Z978⟩,⟨Z1940,Z5747,Z1940,Z1940⟩,⟨(R u113 Z2745 113),Z6448,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4106,Z7296,(R u79 Z334 79)⟩,⟨(R u24 Z1183 24),(R Z5139 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5947,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4678,Z7706,(R (R Z614 u92 92) u108 108)⟩,⟨Z1393,Z5310,Z1393,Z1393⟩,⟨Z2358,Z6090,Z2358,Z2358⟩,⟨Z3202,(R Z6714 u68 68),Z3202,Z3202⟩⟩,⟨⟨Z758,Z4827,Z758,Z758⟩,⟨Z1606,Z5450,Z1606,Z1606⟩,⟨(R u49 Z2547 49),Z6212,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z6934 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7154,(R u65 Z127 65)⟩,⟨(R (R Z1020 u68 68) u92 92),(R (R Z5015 u36 36) u100 100),(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨Z2022,(R (R Z5767 u36 36) u100 100),Z2022,Z2022⟩,⟨(R Z2801 u86 86),(R Z6488 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4273 u36 36) u86 86) u100 100),Z7435,(R Z403 u88 88)⟩,⟨(R u24 Z1199 24),Z5187,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2189,(R Z5992 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6619,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4742 u102 102),Z7752,(R u79 Z659 79)⟩,⟨Z1465,(R Z5351 u86 86),Z1465,Z1465⟩,⟨(R (R Z2396 u102 102) u106 106),Z6120,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),(R (R Z6752 u68 68) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z4860 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1735 u36 36),(R Z5478 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2594,Z6250,Z2594,Z2594⟩,⟨Z3575,(R Z6981 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,Z7193,(R u65 Z221 65)⟩,⟨Z1075,Z5045,Z1075,Z1075⟩,⟨Z2050,(R Z5794 u102 102),Z2050,Z2050⟩,⟨(R u127 Z2850 127),Z6527,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z4470,(R Z7641 u92 92),Z459⟩,⟨Z1273,Z5218,Z1273,Z1273⟩,⟨(R u44 Z2252 44),(R Z6026 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3087 44),Z6658,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z711,Z4772,Z711,Z711⟩,⟨Z1503,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1503,Z1503⟩,⟨Z2495,Z6144,Z2495,Z2495⟩,⟨(R u63 Z3269 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z886 u26 26),Z4898,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1871,Z5639,Z1871,Z1871⟩,⟨Z2665,Z6291,Z2665,Z2665⟩,⟨Z3632,Z7009,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7070 u92 92),(R u65 Z28 65)⟩,⟨Z965,(R Z4939 u86 86),Z965,Z965⟩,⟨Z1928,(R (R Z5711 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2700,Z6348,Z2700,Z2700⟩⟩,⟨⟨Z275,Z4002,Z7247,Z275⟩,⟨Z1096,(R (R Z5079 u86 86) u102 102),Z1096,Z1096⟩,⟨Z2102,Z5858,Z2102,Z2102⟩,⟨Z2912,Z6562,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4570 u36 36) u100 100),(R Z7684 u92 92),(R u79 Z551 79)⟩,⟨Z1341,(R (R Z5273 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2344,Z6067,Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6700,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4798 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1542,(R Z5409 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6191,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7118,(R u65 Z66 65)⟩,⟨(R u24 Z983 24),Z4979,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1944,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1944,Z1944⟩,⟨Z2756,(R Z6456 u92 92),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z343 79),Z4142,Z7346,(R u79 Z343 79)⟩,⟨(R u24 Z1187 24),(R (R Z5149 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2145 42),(R Z5959 u68 68),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2977 42),Z6594,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z618,Z4714,Z7720,Z618⟩,⟨Z1402,(R Z5315 u86 86),Z1402,Z1402⟩,⟨Z2362,Z6096,Z2362,Z2362⟩,⟨Z3211,(R Z6721 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z762 15),Z4835,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1655 u92 92) u128 128),Z5456,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u49 Z2551 49),Z6222,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z6939,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3799,Z7161,(R Z139 u68 68)⟩,⟨Z1025,(R (R Z5019 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2028,(R (R Z5777 u36 36) u100 100),Z2028,Z2028⟩,⟨(R (R Z2805 u86 86) u102 102),Z6494,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4278 u86 86) u102 102),Z7442,(R u1 Z414 1)⟩,⟨(R u24 Z1203 24),(R Z5196 u86 86),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2231,(R Z6000 u68 68),Z2231,Z2231⟩,⟨(R u127 Z3051 127),Z6624,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4748,Z7774,Z689⟩,⟨Z1480,(R Z5358 u86 86),Z1480,Z1480⟩,⟨(R (R Z2400 u102 102) u106 106),Z6126,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6762 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4865 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5503,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2610 49),Z6262,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z6985,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,Z7201,(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),Z5051,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2055 u36 36),(R Z5807 u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2860,Z6534,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z488 90),Z4482,(R Z7645 u92 92),(R u90 Z488 90)⟩,⟨(R u90 Z1319 90),Z5244,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2261 44),Z6032,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6663,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z716,Z4776,Z716,Z716⟩,⟨Z1510,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1510,Z1510⟩,⟨(R (R Z2505 u108 108) u128 128),Z6155,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R u63 Z3273 63),(R (R Z6827 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 Z904 90),Z4902,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1879,(R Z5654 u102 102),Z1879,Z1879⟩,⟨(R Z2671 u36 36),Z6306,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3641,Z7019,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31449 ok31449)
