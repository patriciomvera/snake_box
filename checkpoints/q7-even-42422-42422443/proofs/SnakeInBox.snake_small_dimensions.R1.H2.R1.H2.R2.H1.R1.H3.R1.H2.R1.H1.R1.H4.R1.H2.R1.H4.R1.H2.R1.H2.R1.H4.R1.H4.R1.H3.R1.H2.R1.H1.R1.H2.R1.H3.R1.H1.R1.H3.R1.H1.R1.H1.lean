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
private def s23489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297978751853001097240) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 1004423672578670604) (lf 100616656707719) (lf 100616656707719)) (node (lf 134154513055892) (lf 1062964968028889170) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554793) (lf 8560172059089269456956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1140957195) (lf 9150404808059149271080) (lf 1140957195) (lf 1140957195)) (node (lf 1378164161762451474) (lf 909832139095752740) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1827035) (lf 111055640920072) (lf 1827035) (lf 1827035)) (lf 3424519)) (node (node (lf 86321931657349) (lf 119858445107246) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980091037) (lf 1098983323848310826) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860028456) (lf 6567779561946705330196) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260743)) (node (node (lf 103914386137229) (lf 105015306240008) (lf 103914386137229) (lf 103914386137229)) (node (lf 7315431437) (lf 1099000917242314812) (lf 7315431437) (lf 7315431437)) (node (lf 132507192074449) (lf 9003056033251550101540) (lf 132507192074449) (lf 132507192074449)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 9150548914451132366872) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 1004396185324437524) (lf 3825541157) (lf 3825541157)) (node (lf 8120885273) (lf 1099005860212703327) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 8707908145663846449220) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 105565330604086) (lf 5301985295) (lf 5301985295)) (node (lf 16443220133) (lf 1098983323445657636) (lf 16443220133) (lf 16443220133)) (node (lf 1892581) (lf 1044946171204288520) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 12282175639) (lf 8855446067257749012544) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 1098983324385181746) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1044916484390191124) (lf 7181262891) (lf 7181262891)) (lf 3277139)) (node (node (lf 1269911) (lf 115461539381256) (lf 1269911) (lf 1269911)) (node (lf 1712209) (lf 1062957277017636932) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 8560172053591711318066) (lf 16443662547) (lf 16443662547)) (lf 1179664))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 909832138022010900) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029675210) (lf 891794094777597960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1139548161054572732)) (node (node (lf 87970662170764) (lf 123158187999296) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558569) (lf 945860936248999974) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564517) (lf 8117306059743079727116) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 87971199107220) (lf 138553498501216) (lf 87971199107220) (lf 87971199107220)) (node (lf 126457663250566) (lf 122609640030264) (lf 126457663250566) (lf 126457663250566)) (node (lf 139104396091627) (lf 8560036937906308562980) (lf 139104396091627) (lf 139104396091627)) (lf 3490145)) (node (node (lf 4362346513) (lf 1004384090159480844) (lf 4362346513) (lf 4362346513)) (node (lf 131956429430990) (lf 1062958370959122502) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980549875) (lf 8560235103986494619698) (lf 16980549875) (lf 16980549875)) (lf 8265105194513416765456))) (node (node (node (lf 9740061028098951421956) (lf 8855419025868775440412) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664260750) (lf 1099000914557960212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103322218715) (lf 1044925280483049480) (lf 139103322218715) (lf 139103322218715)) (lf 8658067553)) (node (node (lf 12013707411) (lf 119861129461846) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 882810541734133802) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 7674728317161321299980) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 14698111115) (lf 9298276025712291807322) (lf 14698111115) (lf 14698111115)) (node (lf 7315529803) (lf 891817742196850748) (lf 7315529803) (lf 7315529803)) (node (lf 16040943823) (lf 1044925280483213348) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 160535408869413) (lf 1004406080392364044) (lf 160535408869413) (lf 160535408869413)) (node (lf 14698569875) (lf 1062972121162809418) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 1044942872669356088) (lf 7986667575) (lf 7986667575)) (lf 1245208)))) (node (node (node (node (lf 155659) (lf 8265006119719660945432) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 1062954524816015372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839151175) (lf 1044956066809110620) (lf 5839151175) (lf 5839151175)) (node (lf 16712122600) (lf 9003074060844199149628) (lf 16712122600) (lf 16712122600))) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308953267) (lf 936838888822538276) (lf 16308953267) (lf 16308953267)) (node (lf 106390194929471084095471648) (lf 129749620293640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260681)) (node (node (lf 1253525) (lf 105565330604086) (lf 1253525) (lf 1253525)) (node (lf 516151) (lf 882810542271004722) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 8560036929110215540756) (lf 136905372803301) (lf 136905372803301)) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 14965735432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 100949364644900102929465358) (lf 909834889686761540) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990160) (lf 1062940778772758566) (lf 132507124990160) (lf 132507124990160)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 9150593950447406153752) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 1004400583371014164) (lf 57728185999397) (lf 57728185999397)) (node (lf 1549304248956272664) (lf 1099008066416705644) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 68727329366109) (lf 8707809069770579001418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222795) (lf 136351656640566) (lf 11745222795) (lf 11745222795)) (node (lf 134153036513428) (lf 860285396503117862) (lf 134153036513428) (lf 134153036513428)) (node (lf 1990887) (lf 1044956066809085960) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 12282159239) (lf 123159127523406) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 122608700391480) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 7305793440084505690132) (lf 15906726059) (lf 15906726059)) (lf 3211609)) (node (node (lf 1237135) (lf 122610311200776) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 1098986069003329604) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 8560181060790966075442) (lf 16846315731) (lf 16846315731)) (lf 131951059927056))) (node (node (node (lf 79187223900077411688054791) (lf 9297996768450533867548) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102266259726474) (lf 936830092729516052) (lf 102266259726474) (lf 102266259726474)) (node (lf 1810525) (lf 1044916484389896200) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 114359947894926) (lf 1687630) (lf 114359947894926) (lf 114359947894926)) (node (lf 66524279136297) (lf 1004423674323501094) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638241477) (lf 7748434228663000907788) (lf 15638241477) (lf 15638241477)) (lf 3326257)) (node (node (lf 10738671764) (lf 9150548944137946316878) (lf 10738671764) (lf 10738671764)) (node (lf 6107553867) (lf 127556167467064) (lf 6107553867) (lf 6107553867)) (node (lf 131957302051044) (lf 7453286336677250744356) (lf 131957302051044) (lf 131957302051044)) (lf 3195235)) (node (node (lf 10805813393) (lf 860278797688422412) (lf 10805813393) (lf 10805813393)) (node (lf 1080987069898670224) (lf 1099000917913403462) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980582645) (lf 8707908135768241799218) (lf 16980582645) (lf 16980582645)) (lf 85772107743256))) (node (node (node (lf 5033271307) (lf 100066832859176) (lf 5033271307) (lf 5033271307)) (node (lf 7583686697) (lf 765702102982148132) (lf 7583686697) (lf 7583686697)) (node (lf 139103053766813) (lf 990883183660941320) (lf 139103053766813) (lf 139103053766813)) (lf 8658034753)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 909832139498405930) (lf 1548349) (lf 1548349)) (node (lf 15638257831) (lf 8117477196528920117260) (lf 15638257831) (lf 15638257831)) (lf 3440961)) (node (node (lf 33537051025429) (lf 9298276037806919712880) (lf 33537051025429) (lf 33537051025429)) (node (lf 5033730061) (lf 1004413780195098684) (lf 5033730061) (lf 5033730061)) (node (lf 16040714415) (lf 8707709969688055742500) (lf 16040714415) (lf 16040714415)) (lf 3506545)) (node (node (lf 11342749829) (lf 891817738975625228) (lf 11342749829) (lf 11342749829)) (node (lf 16443482323) (lf 1004418179583852624) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 1098987168514752568) (lf 16712130743) (lf 16712130743)) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 1098955282677751820) (lf 2751782949) (lf 2751782949)) (node (lf 135804116066455) (lf 1062972122370768988) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 8707773037675025088580) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771571798154) (lf 100067235512366) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089973376620322962) (lf 990882084351082532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1013431976714698912) (lf 1098981670956531720) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277077)) (node (node (lf 1237015) (lf 9150449853951027707962) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 1004411580500721714) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 7674647256766074994708) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490127)) (node (node (lf 270351) (lf 122608700391432) (lf 270351) (lf 270351)) (node (lf 114912858300559) (lf 1004417079266902084) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986913395) (lf 8560172049193664806954) (lf 7986913395) (lf 7986913395)) (lf 8043465042451602014224))) (node (node (node (lf 10000375941) (lf 6420223628153316507676) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 860290892853379092) (lf 7046766601) (lf 7046766601)) (node (lf 104575551798932480008470554) (lf 936825693675814920) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672121417788) (lf 9003056054142271029322) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13892968591) (lf 123157785346106) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 860290894061338662) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 6051198665889813790732) (lf 7315726437) (lf 7315726437)) (lf 3326245)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (node (lf 1468220762757849094) (lf 111063492804664) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16846250155) (lf 8560181044298291658772) (lf 16846250155) (lf 16846250155)) (lf 3391835)) (node (node (lf 1826959) (lf 127558314950664) (lf 1826959) (lf 1826959)) (node (lf 6510223377) (lf 945864786217418822) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 8117477217419641045042) (lf 2007157) (lf 2007157)) (lf 113259361976336))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 990873288258060308) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8389369947) (lf 765702099425329160) (lf 8389369947) (lf 8389369947)) (lf 2023663)) (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023577) (lf 1062972118746890278) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 936825693676175372) (lf 15906676901) (lf 15906676901)) (lf 3277107)) (node (node (lf 6107389979) (lf 8265123247394833252438) (lf 6107389979) (lf 6107389979)) (node (lf 120410416439435) (lf 129749620613176) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 8560090981101837107236) (lf 1957999) (lf 1957999)) (lf 3342691)) (node (node (lf 12953329817) (lf 860285394758287372) (lf 12953329817) (lf 12953329817)) (node (lf 1522279352254513235) (lf 990902981514461258) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16980549861) (lf 909830483788398648) (lf 16980549861) (lf 16980549861)) (lf 92369177608216))) (node (node (node (lf 11476770955) (lf 113260972589096) (lf 11476770955) (lf 11476770955)) (node (lf 4362412049) (lf 860290893927120932) (lf 4362412049) (lf 4362412049)) (node (lf 16980353181) (lf 1044928579017981960) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 1243008891927830546) (lf 136355548954736) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 945849386612178986) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 8560226075896518934540) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 51131384569877) (lf 105013292728328) (lf 51131384569877) (lf 51131384569877)) (node (lf 6241787973) (lf 990896933999181884) (lf 6241787973) (lf 6241787973)) (node (lf 62129722695761) (lf 8117459195324550135844) (lf 62129722695761) (lf 62129722695761)) (lf 3309941)) (node (node (lf 1368103) (lf 909804096918732812) (lf 1368103) (lf 1368103)) (node (lf 16443400341) (lf 1062963868517261392) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 945870276460675128) (lf 16577781943) (lf 16577781943)) (lf 6715398552731947221016)))) (node (node (node (node (lf 80273610948740) (lf 8043708241229526974488) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825541159) (lf 1004392886789505044) (lf 3825541159) (lf 3825541159)) (node (lf 1108007568553853078) (lf 1062977068226936936) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 8560235113882099269700) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 123156980039726) (lf 5301739535) (lf 5301739535)) (node (lf 12013838485) (lf 1044957720103157796) (lf 12013838485) (lf 12013838485)) (node (lf 876647) (lf 1062957271447273480) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 5838659591) (lf 9298276008120105762874) (lf 5838659591) (lf 5838659591)) (node (lf 96718788228421268288241696) (lf 1004423675128807474) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621449384) (lf 846758097833099284) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342673)) (node (node (lf 1319063) (lf 111063492804616) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 1004423676336767044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332435) (lf 7453367409167124955186) (lf 8255332435) (lf 8255332435)) (lf 95667175669776))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580068) (lf 1004410478975811604) (lf 127554691580068) (lf 127554691580068)) (node (lf 121510733439131) (lf 801722100888010760) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527037) (lf 9003056064037875679324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5435957261) (lf 1572928) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 891817740720455718) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852630117) (lf 8707529812508821061644) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 3825410069) (lf 136354072559706) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 114355585286200) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930667) (lf 8560280123490093989908) (lf 68727060930667) (lf 68727060930667)) (lf 3375457)) (node (node (lf 4362346525) (lf 134153237331976) (lf 4362346525) (lf 4362346525)) (node (lf 132506252353743) (lf 1004423676470984774) (lf 132506252353743) (lf 132506252353743)) (node (lf 1675407238955417700) (lf 8117504239017405317170) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 131951059927056))) (node (node (node (lf 79790579942186610048679940) (lf 136349911810076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218744414351) (lf 1044957719029415956) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510321693) (lf 891802890870751240) (lf 6510321693) (lf 6510321693)) (lf 1958079)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 860285396771553322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 1098955282677432332) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 14698127515) (lf 9298167937122211463254) (lf 14698127515) (lf 14698127515)) (node (lf 128657491845258) (lf 134155384815672) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194347) (lf 891802890870915108) (lf 16175194347) (lf 16175194347)) (lf 3260777)) (node (node (lf 15101075617) (lf 76972189745164) (lf 15101075617) (lf 15101075617)) (node (lf 12470512453668972421138) (lf 1044946171204460618) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8121147495) (lf 891820483057057848) (lf 8121147495) (lf 8121147495)) (lf 9150341748868272947224))) (node (node (node (lf 13624369291) (lf 138549740404776) (lf 13624369291) (lf 13624369291)) (node (lf 1369129474180055056) (lf 1004410480049553444) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 778331) (lf 945853783786012680) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 86321931657363) (lf 8264961095818015064110) (lf 86321931657363) (lf 86321931657363)) (node (lf 139100906021021) (lf 1044928579018416170) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 8560280119092047478796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342661)) (node (node (lf 103914386186381) (lf 90166329114632) (lf 103914386186381) (lf 103914386186381)) (node (lf 6241787917) (lf 1062954528037240892) (lf 6241787917) (lf 6241787917)) (node (lf 7584161873) (lf 8560235096289913225252) (lf 7584161873) (lf 7584161873)) (lf 3187075)) (node (node (lf 10847144912192706764806) (lf 945860934504169484) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16443285653) (lf 1004423677276291154) (lf 16443285653) (lf 16443285653)) (node (lf 8121131113) (lf 1062977062656868408) (lf 8121131113) (lf 8121131113)) (lf 100065759117336))))) (node (node (node (node (node (lf 155653) (lf 7084387477402337886232) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 1044940126306500620) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098999269451923604) (lf 1062972121699680338) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905708437736) (lf 8707854098070271393852) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946263563) (lf 105564391079976) (lf 1946263563) (lf 1946263563)) (node (lf 1378164162030886930) (lf 909817291058266148) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1827031) (lf 114354578456584) (lf 1827031) (lf 1827031)) (lf 3457287)) (node (node (lf 10537345173) (lf 8265123225404600696878) (lf 10537345173) (lf 10537345173)) (node (lf 1135012671898730652) (lf 1098971775352168490) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136905372803303) (lf 738671706507608084) (lf 136905372803303) (lf 136905372803303)) (lf 3293511)) (node (node (lf 121506572181645) (lf 97862910623752) (lf 121506572181645) (lf 121506572181645)) (node (lf 7315628045) (lf 891820491177246788) (lf 7315628045) (lf 7315628045)) (node (lf 132507057856721) (lf 9003074047650059616292) (lf 132507057856721) (lf 132507057856721)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 8265123213309972791320) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 801722101760671764) (lf 2751766537) (lf 2751766537)) (node (lf 8120967193) (lf 1099005867393450088) (lf 8120967193) (lf 8120967193)) (node (lf 16846119099) (lf 9003056050843736145988) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 1490998) (lf 9731956871) (lf 9731956871)) (node (lf 16443220117) (lf 1098968476817285156) (lf 16443220117) (lf 16443220117)) (node (lf 1925349) (lf 1098989367538040840) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 14429659287) (lf 9298276011418640646208) (lf 14429659287) (lf 14429659287)) (node (lf 178127595151364) (lf 105015977410616) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040960235) (lf 1062930883168108564) (lf 16040960235) (lf 16040960235)) (lf 3293523)) (node (node (lf 1269903) (lf 115455096930312) (lf 1269903) (lf 1269903)) (node (lf 6510223439) (lf 1062957271447494724) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 9002893911361545863218) (lf 16443662515) (lf 16443662515)) (lf 113259361976336))) (node (node (node (lf 4764803079) (lf 7084333436405832597532) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966160039946) (lf 909808494965243924) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 9224371956933029675162) (lf 909808493555515400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548160517701820)) (node (node (lf 936836693155233932) (lf 131954281152576) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558553) (lf 945847187588923430) (lf 35737953558553) (lf 35737953558553)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 87971199107220) (lf 136355548954736) (lf 87971199107220) (lf 87971199107220)) (node (lf 126458200121478) (lf 120959097602104) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104396091621) (lf 6567806592340562624548) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)) (node (node (lf 6509830161) (lf 860277698176778252) (lf 6509830161) (lf 6509830161)) (node (lf 123159329751184) (lf 1062972120894373958) (lf 123159329751184) (lf 123159329751184)) (node (lf 16980549875) (lf 9002956961756329164850) (lf 16980549875) (lf 16980549875)) (lf 8855419019271705673744))) (node (node (node (lf 1138699) (lf 9150593952646429409308) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 860278799299035172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709890977949) (lf 1062939679260966920) (lf 123709890977949) (lf 123709890977949)) (lf 8658067521)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 882798991828877354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040927463) (lf 8117450174931155845132) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 14698373275) (lf 9150666047623862812768) (lf 14698373275) (lf 14698373275)) (node (lf 5436432397) (lf 1004411581171810364) (lf 5436432397) (lf 5436432397)) (node (lf 16040943791) (lf 1062939679261130788) (lf 16040943791) (lf 16040943791)) (lf 3441009)) (node (node (lf 1315106069458231300) (lf 882810539720867852) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 133605361377491) (lf 1098989367538212938) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1062957271447273528) (lf 16712130803) (lf 16712130803)) (lf 113259898847256)))) (node (node (node (node (lf 1161938600137375748) (lf 9150449835259330035736) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981128999046) (lf 1062926485121916940) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 135804116164807) (lf 1044957723861254236) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712106216) (lf 8707755023276515573828) (lf 16712106216) (lf 16712106216))) (node (node (lf 702640716170477700) (lf 123156577386536) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550824083) (lf 945860936114782244) (lf 12550824083) (lf 12550824083)) (node (lf 123709890896033) (lf 134148203675656) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 10537312389) (lf 9150449851752004452406) (lf 10537312389) (lf 10537312389)) (node (lf 516143) (lf 882803389875388466) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 7231925398996240449556) (lf 132506789388457) (lf 132506789388457)) (lf 3260747)) (node (node (lf 8117414157133615939724) (lf 105015977410568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 100949364644900102929432590) (lf 909834883244310596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507124957392) (lf 8560235097389424853030) (lf 132507124957392) (lf 132507124957392)) (lf 3473791))) (node (node (node (lf 2483200005) (lf 9298167903037351002136) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 105013293023252) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248956272664) (lf 666609712007053320) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 68727329366077) (lf 8560280153176907939914) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706443) (lf 138550679928886) (lf 13892706443) (lf 13892706443)) (node (lf 134152365310100) (lf 1004400584578973734) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990891) (lf 1098999263142838280) (lf 1990891) (lf 1990891)) (lf 3227941)) (node (node (lf 14429642887) (lf 119861129461846) (lf 14429642887) (lf 14429642887)) (node (lf 47834057990151) (lf 108864469516344) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 7453367392674450538516) (lf 16040943819) (lf 16040943819)) (lf 3277145)) (node (node (lf 1564823) (lf 127550328659976) (lf 1564823) (lf 1564823)) (node (lf 53331750412305) (lf 1099000917779185732) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 9002902918560800620594) (lf 16846315699) (lf 16846315699)) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 8265006121918684200988) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124075) (lf 1004417076045676564) (lf 128655344124075) (lf 128655344124075)) (node (lf 6510321755) (lf 1062930883167813640) (lf 6510321755) (lf 6510321755)) (lf 2056431)) (node (node (lf 114359947894924) (lf 1753174) (lf 114359947894924) (lf 114359947894924)) (node (lf 66524279136281) (lf 1044940128051331110) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241445) (lf 846753699786588172) (lf 15638241445) (lf 15638241445)) (lf 3162419)) (node (node (lf 1269787) (lf 8855419053356566134862) (lf 1269787) (lf 1269787)) (node (lf 50033081278475) (lf 127550328922168) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554573168874) (lf 7674647265562168016932) (lf 138554573168874) (lf 138554573168874)) (lf 3228003)) (node (node (lf 12953329821) (lf 1004393985764278284) (lf 12953329821) (lf 12953329821)) (node (lf 131956429430928) (lf 936859779543466058) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712114405) (lf 9003056040948131495986) (lf 16712114405) (lf 16712114405)) (lf 8043483061248158040088))) (node (node (node (lf 5033517067) (lf 102265856147496) (lf 5033517067) (lf 5033517067)) (node (lf 4362461201) (lf 860285396368900132) (lf 4362461201) (lf 4362461201)) (node (lf 16980386013) (lf 1044926379994693640) (lf 16980386013) (lf 16980386013)) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 936853737262678058) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 8560199054298754662412) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 18143888187405) (lf 105012755791880) (lf 18143888187405) (lf 18143888187405)) (node (lf 7315628107) (lf 936852082962071612) (lf 7315628107) (lf 7315628107)) (node (lf 8855513644349823500462) (lf 7453367401470543560740) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178869)) (node (node (lf 15369314469) (lf 891789698409218060) (lf 15369314469) (lf 15369314469)) (node (lf 14832787605) (lf 990906273606893648) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 936859778536783928) (lf 16577880279) (lf 16577880279)) (lf 131951596797976)))) (node (node (node (node (lf 1138823) (lf 119856968712216) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1099000914021089292) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951430) (lf 1098999268176199772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 8117504248913009967172) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771370446980) (lf 102266258800686) (lf 85771370446980) (lf 85771370446980)) (node (lf 12685041829) (lf 1004423674189283364) (lf 12685041829) (lf 12685041829)) (node (lf 123709957996704) (lf 936856480001851400) (lf 123709957996704) (lf 123709957996704)) (lf 3293461)) (node (node (lf 1677910023) (lf 136351925076026) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 909832140035276850) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461608) (lf 7748434233061047418900) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3539279)) (node (node (lf 221199) (lf 108864469516296) (lf 221199) (lf 221199)) (node (lf 131405666967751) (lf 945863680263340100) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 882803388063350834) (lf 8255348851) (lf 8255348851)) (lf 9150269686876188377104))) (node (node (node (lf 11074117765) (lf 7084306414808068325404) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 1004406080929234964) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357895706) (lf 1044912086343319560) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 8707854109065387671632) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1187857) (lf 131953878499386) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 882810541465698342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852597349) (lf 666609714423037964) (lf 7852597349) (lf 7852597349)) (lf 3162407)) (node (node (lf 2214797333) (lf 138552827412566) (lf 2214797333) (lf 2214797333)) (node (lf 1468229558850871302) (lf 111057050353720) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15772246187) (lf 8560199058696801173524) (lf 15772246187) (lf 15772246187)) (lf 3490139)) (node (node (lf 8191210140627507527822) (lf 129755190755336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7583965201) (lf 945864779774967878) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681444) (lf 8560199075189475590194) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 1004423673115541524) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 801730896981164040) (lf 6241869853) (lf 6241869853)) (lf 2023647)) (node (node (lf 3422724115) (lf 2031736) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 1098983323579875366) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547845) (lf 990868890009927692) (lf 16443547845) (lf 16443547845)) (lf 3309875)) (node (node (lf 10537361555) (lf 9150566962934502342742) (lf 10537361555) (lf 10537361555)) (node (lf 128657491869899) (lf 129757338239032) (lf 128657491869899) (lf 128657491869899)) (node (lf 7584211023) (lf 9002812838871671652388) (lf 7584211023) (lf 7584211023)) (lf 3178857)) (node (node (lf 15100813465) (lf 801717705861644300) (lf 15100813465) (lf 15100813465)) (node (lf 1522266157846519826) (lf 990902975072010314) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16980549861) (lf 1044938474622779448) (lf 16980549861) (lf 16980549861)) (lf 6715371531134182948888))) (node (node (node (lf 13624254603) (lf 123156577386536) (lf 13624254603) (lf 13624254603)) (node (lf 7583834153) (lf 846766896274964516) (lf 7583834153) (lf 7583834153)) (node (lf 1135030266232520860) (lf 1062942977795899400) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3219847)) (node (node (lf 1243006692703223812) (lf 138554572243056) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953559227) (lf 990896932791222314) (lf 12953559227) (lf 12953559227)) (node (lf 15503777959) (lf 8707800028486463782924) (lf 15503777959) (lf 15503777959)) (lf 3195205)) (node (node (lf 51131384569869) (lf 81370235961352) (lf 51131384569869) (lf 51131384569869)) (node (lf 7315529797) (lf 1004423675799896124) (lf 7315529797) (lf 7315529797)) (node (lf 7584194665) (lf 8560181053094384680996) (lf 7584194665) (lf 7584194665)) (lf 3342709)) (node (node (lf 56628003266567) (lf 1004413776973873164) (lf 56628003266567) (lf 56628003266567)) (node (lf 16443482309) (lf 1062972121565462608) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 1062963868517138488) (lf 16577650871) (lf 16577650871)) (lf 7084333434206809341976)))) (node (node (node (node (lf 1089541) (lf 8265069170114444247064) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 860278798225293332) (lf 2751782921) (lf 2751782921)) (node (lf 9076798001593970114710) (lf 1062977062656868447) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 8707809066472044118084) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301723147) (lf 131953073193006) (lf 5301723147) (lf 5301723147)) (node (lf 16443138213) (lf 1062954526426628132) (lf 16443138213) (lf 16443138213)) (node (lf 942183) (lf 1044943972181000200) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 5838921751) (lf 119859653066816) (lf 5838921751) (lf 5838921751)) (node (lf 12953567420) (lf 1044940128856637490) (lf 12953567420) (lf 12953567420)) (node (lf 1925227) (lf 882786895388934164) (lf 1925227) (lf 1925227)) (lf 3162451)) (node (node (lf 1319055) (lf 111057050353672) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297806) (lf 1044942878508122180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 7674728338052042227762) (lf 7718199347) (lf 7718199347)) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 1277980) (lf 13221798021) (lf 13221798021)) (node (lf 127554691580068) (lf 891817739512496148) (lf 127554691580068) (lf 127554691580068)) (node (lf 138003542139083) (lf 81367618715656) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 9003074085033454960744) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5435957257) (lf 113262583201856) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 909832139229970470) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 738667308461096972) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 2214797321) (lf 138553095848026) (lf 2214797321) (lf 2214797321)) (node (lf 118211393151111) (lf 122609505796152) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501035) (lf 8707908119275567382548) (lf 8389501035) (lf 8389501035)) (lf 3408225)) (node (node (lf 6509830173) (lf 134148203995144) (lf 6509830173) (lf 6509830173)) (node (lf 123709085573265) (lf 1044943978019749958) (lf 123709085573265) (lf 123709085573265)) (node (lf 1675407239156768868) (lf 8560226096787239862322) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 7896134284241535614992))) (node (node (node (lf 9739988966106397196292) (lf 7896134290838605381660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 1062930883168428052) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 909817289648668680) (lf 68725987057693) (lf 68725987057693)) (lf 1126035162746568894)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 105014769418282) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 7231970430594467725324) (lf 7047274567) (lf 7047274567)) (lf 3506487)) (node (node (lf 12550627475) (lf 8855446081551400173658) (lf 12550627475) (lf 12550627475)) (node (lf 1053962173398212746) (lf 882810542942093372) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194343) (lf 909817289648832548) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 8265006124671490523280) (lf 122604942196748) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14698602707) (lf 1044957722653294666) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 909834881834975288) (lf 8121147479) (lf 8121147479)) (lf 95667712540696))) (node (node (node (lf 13624500363) (lf 8264925063722461151272) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667130408) (lf 891817740586237988) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 778327) (lf 990889780730806280) (lf 778327) (lf 778327)) (lf 3326211)) (node (node (lf 10268876947) (lf 9297978763947629002798) (lf 10268876947) (lf 10268876947)) (node (lf 12953559197) (lf 1062954526829281322) (lf 12953559197) (lf 12953559197)) (node (lf 108807751488355205487820840) (lf 8707854071681992327180) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162439)) (node (node (lf 121506572230797) (lf 105014500835336) (lf 121506572230797) (lf 121506572230797)) (node (lf 7315529741) (lf 1062972120223285308) (lf 7315529741) (lf 7315529741)) (node (lf 111225898279995991999184976) (lf 8560280132286187012132) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3219847)) (node (node (lf 100617059377319) (lf 945832893937762316) (lf 100617059377319) (lf 100617059377319)) (node (lf 134155184259268) (lf 1044950575089516626) (lf 134155184259268) (lf 134155184259268)) (node (lf 66528306077753) (lf 1099005860212703288) (lf 66528306077753) (lf 66528306077753)) (lf 8043600154838469885976))))) (node (node (node (node (node (lf 90119) (lf 105563317338136) (lf 90119) (lf 90119)) (node (lf 819750800968704134) (lf 1044912086343999500) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 134155184144532) (lf 1098993770618060882) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905708437736) (lf 8707908141265799938108) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1946296333) (lf 8265006128515753967656) (lf 1946296333) (lf 1946296333)) (node (lf 12550856883) (lf 1004413778584485924) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 120952453529608) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 10537345173) (lf 8855446057362144362542) (lf 10537345173) (lf 10537345173)) (node (lf 532543) (lf 105015306289202) (lf 532543) (lf 532543)) (node (lf 132506789404841) (lf 8117306064141126238228) (lf 132506789404841) (lf 132506789404841)) (lf 3342663)) (node (node (lf 121508719730829) (lf 12818251784) (lf 121508719730829) (lf 121508719730829)) (node (lf 1695823) (lf 891820484734795844) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587536) (lf 7231925408891845099558) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3359103))) (node (node (node (lf 1409392645) (lf 9150566928849641881624) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 860285395295158292) (lf 7046766629) (lf 7046766629)) (node (lf 189124053827670) (lf 1099008064269221996) (lf 189124053827670) (lf 189124053827670)) (node (lf 9298289549712696230074) (lf 8560280150977884684358) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 123157516910646) (lf 11745239183) (lf 11745239183)) (node (lf 16443023509) (lf 1099000915631702052) (lf 16443023509) (lf 16443023509)) (node (lf 1990885) (lf 1062963868517138440) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 12282159251) (lf 117661569302606) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 107764957872184) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 1098959680723943444) (lf 16846266603) (lf 16846266603)) (lf 3342675)) (node (node (lf 1564827) (lf 120959097602056) (lf 1564827) (lf 1564827)) (node (lf 7583965263) (lf 1062972120760156228) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 7748524321546269409330) (lf 16577880275) (lf 16577880275)) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 8855220867485170778140) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965346314) (lf 1004413777510744084) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 9224371956933029609626) (lf 936830091722391560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1139544861982818492)) (node (node (lf 114358941237388) (lf 136352327729216) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524816023607) (lf 1004418176765280294) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3211569)) (node (node (lf 10268885140) (lf 8043744299713359953998) (lf 10268885140) (lf 10268885140)) (node (lf 1035945575865442438) (lf 120952655151160) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1135039063399416036) (lf 7231925407792333471780) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3539297)) (node (node (lf 6510092321) (lf 738667311078342668) (lf 6510092321) (lf 6510092321)) (node (lf 131955422773392) (lf 1098987173548294214) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007283) (lf 8560280139982768406578) (lf 2007283) (lf 2007283)) (lf 9150593946049359642640))) (node (node (node (lf 1812045835) (lf 9298239962830412316700) (lf 1812045835) (lf 1812045835)) (node (lf 4362461225) (lf 1004393987374891044) (lf 4362461225) (lf 4362461225)) (node (lf 16980353243) (lf 1098968476816801800) (lf 16980353243) (lf 16980353243)) (lf 8658034801)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 1004410480452206634) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577798375) (lf 8560172032700990390284) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1286173) (lf 9298240000213807661152) (lf 1286173) (lf 1286173)) (node (lf 6241738821) (lf 909832140706365500) (lf 6241738821) (lf 6241738821)) (node (lf 16040911055) (lf 1098968476816965668) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 1315106069458231300) (lf 882782499154460684) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1089990970954113170) (lf 1099000918181838922) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130791) (lf 936857579513495608) (lf 16712130791) (lf 16712130791)) (lf 117657945423896)))) (node (node (node (node (lf 1106053) (lf 9298023787849274884120) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1062972117002059788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211661586583) (lf 1062970471157170268) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8117477227315245695044) (lf 8389615707) (lf 8389615707))) (node (node (lf 702640716170477700) (lf 8265105207707556298792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308986035) (lf 945846088077295652) (lf 16308986035) (lf 16308986035)) (node (lf 123709958095056) (lf 882808885621522440) (lf 123709958095056) (lf 123709958095056)) (lf 3326217)) (node (node (lf 1286293) (lf 9298023804341949300790) (lf 1286293) (lf 1286293)) (node (lf 1581247) (lf 1004410480989077554) (lf 1581247) (lf 1581247)) (node (lf 136904835899561) (lf 7305712375291212873748) (lf 136904835899561) (lf 136904835899561)) (lf 3342667)) (node (node (lf 8117414155484147122316) (lf 107764957872136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912858300615) (lf 1004413780731969604) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506990739664) (lf 8560280133385698639910) (lf 132506990739664) (lf 132506990739664)) (lf 3506559))) (node (node (node (lf 4630683653) (lf 9298275989428408090648) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 81370236256276) (lf 3825541129) (lf 3825541129)) (node (lf 1794139) (lf 76969572139016) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 8707854105766852788298) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222791) (lf 105565599039546) (lf 11745222791) (lf 11745222791)) (node (lf 134153036398740) (lf 105014500982822) (lf 134153036398740) (lf 134153036398740)) (node (lf 133056612319460) (lf 1099005860212703240) (lf 133056612319460) (lf 133056612319460)) (lf 3260709)) (node (node (lf 14429905047) (lf 123159664394326) (lf 14429905047) (lf 14429905047)) (node (lf 56630687883271) (lf 108858027065400) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 8560172037099036901396) (lf 16040943787) (lf 16040943787)) (lf 3293529)) (node (node (lf 1826967) (lf 127556167467016) (lf 1826967) (lf 1826967)) (node (lf 62127843434513) (lf 909835989198389318) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 7674755359649806499890) (lf 16309182643) (lf 16309182643)) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 8855301932278463594524) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 945837291984273428) (lf 128654538793098) (lf 128654538793098)) (node (lf 68725987057755) (lf 1098959680723648520) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 1204243) (lf 1785946) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 1062954526560845862) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443613413) (lf 882782497342423052) (lf 16443613413) (lf 16443613413)) (lf 3195187)) (node (node (lf 3959660571) (lf 9150593980134220103758) (lf 3959660571) (lf 3959660571)) (node (lf 12175328519692063694858) (lf 127558314950712) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 138554371817700) (lf 7748434241857140441124) (lf 138554371817700) (lf 138554371817700)) (lf 3260771)) (node (node (lf 15100813469) (lf 860280996711710732) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 1004417079669555274) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 882808885621522488) (lf 16712114405) (lf 16712114405)) (lf 8264843990133075312664))) (node (node (node (lf 9597722763) (lf 105564391079976) (lf 9597722763) (lf 9597722763)) (node (lf 7583834159) (lf 105014366765092) (lf 7583834159) (lf 7583834159)) (node (lf 15101304989) (lf 1098969576328445960) (lf 15101304989) (lf 15101304989)) (lf 8657838145)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 936842187357421610) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 8707773006888699510796) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 33537050976269) (lf 76972189384712) (lf 33537050976269) (lf 33537050976269)) (node (lf 6241738765) (lf 945860937725395004) (lf 6241738765) (lf 6241738765)) (node (lf 1974385) (lf 8560172045895129923620) (lf 1974385) (lf 1974385)) (lf 3195253)) (node (node (lf 15369281669) (lf 1004411577950584844) (lf 15369281669) (lf 15369281669)) (node (lf 16443400389) (lf 1004423677142073424) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 1044946171204288568) (lf 16577880247) (lf 16577880247)) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 860277698713649172) (lf 22542605918217) (lf 22542605918217)) (node (lf 999917328870719638) (lf 1098999263142862940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 8560226106682844512324) (lf 16980599019) (lf 16980599019))) (node (node (lf 85771571798148) (lf 105564793733166) (lf 85771571798148) (lf 85771571798148)) (node (lf 12685041813) (lf 1044940127917113380) (lf 12685041813) (lf 12685041813)) (node (lf 843877) (lf 990899676335603720) (lf 843877) (lf 843877)) (lf 3326229)) (node (node (lf 3691192343) (lf 9298140900131284402234) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 945860937054306354) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 8117369114535909539860) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211601)) (node (node (lf 86441664369572614215221262) (lf 108858027065352) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 1004418178778546244) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1044932977064607794) (lf 7852679251) (lf 7852679251)) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 8855193845887406506012) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 882810540257738772) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510733439179) (lf 738671705165299720) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8560280157574954451026) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9346855575561) (lf 136351925076026) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 882796792805621798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 7231790286609372577804) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 31337759285257) (lf 123159932829786) (lf 31337759285257) (lf 31337759285257)) (node (lf 1468229559387742214) (lf 122609103093816) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9224444023324234301610) (lf 8707773011286746021908) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291)) (node (node (lf 1318945) (lf 129749620613128) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 1004418178912763974) (lf 62128917192721) (lf 62128917192721)) (node (lf 1675407239156768882) (lf 9002920932959310135346) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 119856431841296))) (node (node (node (lf 891803995751956615) (lf 119857237147676) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3154468903) (lf 1044940126843371540) (lf 3154468903) (lf 3154468903)) (node (lf 68725718605853) (lf 90163711868936) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 5570207763) (lf 2064508) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 1098969576328912934) (lf 1531963) (lf 1531963)) (node (lf 16443547813) (lf 1044912086343680012) (lf 16443547813) (lf 16443547813)) (lf 3326259)) (node (node (lf 10537361547) (lf 9298140915524447191126) (lf 10537361547) (lf 10537361547)) (node (lf 119860593516682) (lf 134153237332024) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449927727) (lf 846766893926121508) (lf 7449927727) (lf 7449927727)) (lf 3211625)) (node (node (lf 12953329809) (lf 1004400582834143244) (lf 12953329809) (lf 12953329809)) (node (lf 1522279351986053138) (lf 1004423676739420234) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 2072821) (lf 1062952873400696888) (lf 2072821) (lf 2072821)) (lf 7084306412609045069848))) (node (node (node (lf 11476787339) (lf 131952670539816) (lf 11476787339) (lf 11476787339)) (node (lf 7583637521) (lf 882810541331480612) (lf 7583637521) (lf 7583637521)) (node (lf 1826911) (lf 1098971775351734280) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 1243008891726479364) (lf 138555109113976) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107357) (lf 1004423674591936554) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 9002947933666353479692) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 85837127663781805736280076) (lf 122605478772744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436383245) (lf 1044940129527726140) (lf 5436383245) (lf 5436383245)) (node (lf 8657969261) (lf 8560199067492894195748) (lf 8657969261) (lf 8657969261)) (lf 3252619)) (node (node (lf 10847144912193109426215) (lf 936825694683004940) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14832672917) (lf 1098992666073096272) (lf 14832672917) (lf 14832672917)) (node (lf 9150697582724241866934) (lf 1044956066809086008) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6863008534118911098904)))) (node (node (node (node (lf 872488965) (lf 9150512885654113337368) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 1004393986301149204) (lf 7046766631) (lf 7046766631)) (node (lf 8120967255) (lf 1062977070374420584) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 8560280149878373056580) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 136351119769646) (lf 3154239495) (lf 3154239495)) (node (lf 16443138197) (lf 1062939679261450276) (lf 16443138197) (lf 16443138197)) (node (lf 942187) (lf 1062958370958917640) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (node (lf 106115624304800) (lf 1062954527366152242) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315742795) (lf 936830091722686484) (lf 7315742795) (lf 7315742795)) (lf 3195219)) (node (node (lf 1564833) (lf 122609103093768) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125265038) (lf 1044942872669577284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 7748515314347014651954) (lf 16577896691) (lf 16577896691)) (lf 102264245534736))) (node (node (node (lf 882795696851353733) (lf 123155772080156) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 15570641062) (lf 891794096455729172) (lf 15570641062) (lf 15570641062)) (node (lf 121510733373595) (lf 846758097832804360) (lf 121510733373595) (lf 121510733373595)) (lf 1139548161054703836)) (node (node (lf 114908697059469) (lf 117660629778496) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974220161174) (lf 1004413778718703654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605)) (lf 3244331)) (node (node (lf 3825410057) (lf 131956428636256) (lf 3825410057) (lf 3825410057)) (node (lf 126458200178887) (lf 115461539381304) (lf 126458200178887) (lf 126458200178887)) (node (lf 8389533805) (lf 747687701855387684) (lf 8389533805) (lf 8389533805)) (lf 3440993)) (node (node (lf 2214797329) (lf 860268902083624972) (lf 2214797329) (lf 2214797329)) (node (lf 132505178595473) (lf 1044943972181205062) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028083) (lf 9002947954557074407474) (lf 139104933028083) (lf 139104933028083)) (lf 8855364976076177129488))) (node (node (node (lf 9740061023700435124228) (lf 8043744272225569259548) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 855780147877691534) (lf 1062972117538930708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369885) (lf 936838887815544840) (lf 8389369885) (lf 8389369885)) (lf 8658067577)) (node (node (lf 10134659219) (lf 131955220676686) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 860290894329774122) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274535) (lf 7453331359479384997900) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 14698111123) (lf 9150593986731289870426) (lf 14698111123) (lf 14698111123)) (node (lf 5436432453) (lf 882808887433527356) (lf 5436432453) (lf 5436432453)) (node (lf 16175194319) (lf 936838887815708708) (lf 16175194319) (lf 16175194319)) (lf 3342697)) (node (node (lf 1351717) (lf 860290892316508172) (lf 1351717) (lf 1351717)) (node (lf 16309215443) (lf 1062960575552520266) (lf 16309215443) (lf 16309215443)) (node (lf 8121147447) (lf 936856480001851448) (lf 8121147447) (lf 8121147447)) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 7084369471799921393704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 891802892548751396) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 1098976173398310920) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 10537312403) (lf 9297996778346138517550) (lf 10537312403) (lf 10537312403)) (node (lf 16980123837) (lf 1062942977796333610) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040680) (lf 9003001976861882023948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211591)) (node (node (lf 88521223348365) (lf 122606686879752) (lf 88521223348365) (lf 88521223348365)) (node (lf 7315628101) (lf 1098983325056270396) (lf 7315628101) (lf 7315628101)) (node (lf 132507192107241) (lf 9003001990056021557284) (lf 132507192107241) (lf 132507192107241)) (lf 3391869)) (node (node (lf 96218610196615) (lf 1004418175020449804) (lf 96218610196615) (lf 96218610196615)) (node (lf 120960373522580) (lf 1044950569250971730) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121131065) (lf 1099008059235991608) (lf 8121131065) (lf 8121131065)) (lf 8264961083723387158552))))) (node (node (node (node (node (lf 155655) (lf 8043645190834743672856) (lf 155655) (lf 155655)) (node (lf 1035927981531660455) (lf 1044957718492545036) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1761367) (lf 1098993765584724050) (lf 1761367) (lf 1761367)) (node (lf 16712122612) (lf 9003056046445689634876) (lf 16712122612) (lf 16712122612))) (node (node (lf 86321394720907) (lf 9150449844055423057960) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388627) (lf 936853736860024868) (lf 12282388627) (lf 12282388627)) (node (lf 1843297) (lf 127550328602632) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 10268876933) (lf 9150422830154240180278) (lf 10268876933) (lf 10268876933)) (node (lf 516155) (lf 860290894866645042) (lf 516155) (lf 516155)) (node (lf 136904835915945) (lf 8560027921910960783380) (lf 136904835915945) (lf 136904835915945)) (lf 3162443)) (node (node (lf 8117288054694580748428) (lf 6375800840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 100949364644900102929465414) (lf 1004411581708681284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990184) (lf 990883183661088806) (lf 132507124990184) (lf 132507124990184)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 9298140881439586730008) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 801722103908155412) (lf 31338833158153) (lf 31338833158153)) (node (lf 189122443132952) (lf 1099008059235991647) (lf 189122443132952) (lf 189122443132952)) (node (lf 2072701) (lf 8560235117180634153034) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 131953610063926) (lf 13892722831) (lf 13892722831)) (node (lf 134153036513444) (lf 860280998456541222) (lf 134153036513444) (lf 134153036513444)) (node (lf 1925351) (lf 1044950569250865160) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 14429642899) (lf 119860592590926) (lf 14429642899) (lf 14429642899)) (node (lf 15302434948) (lf 107758515421240) (lf 15302434948) (lf 15302434948)) (node (lf 15906726091) (lf 8560136008302017871892) (lf 15906726091) (lf 15906726091)) (lf 3178841)) (node (node (lf 1826971) (lf 120952655151112) (lf 1826971) (lf 1826971)) (node (lf 5436465169) (lf 1098986074036666436) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8117459203021131530290) (lf 16577880243) (lf 16577880243)) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 9297942725255005323292) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 936853735786283028) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956382669815962) (lf 990873288056143880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 115457138689183988937637950)) (node (node (lf 936836693155233932) (lf 138551351017536) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772715033) (lf 990896932522786854) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645)) (lf 3244337)) (node (node (lf 10738671766) (lf 8265105228598277226574) (lf 10738671766) (lf 10738671766)) (node (lf 1663051) (lf 122610311200824) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 7305712384087305895972) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162467)) (node (node (lf 10805813401) (lf 1004392886252634124) (lf 10805813401) (lf 10805813401)) (node (lf 1080987069898670224) (lf 1098987168514957382) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16980582645) (lf 9003001997752602951730) (lf 16980582645) (lf 16980582645)) (lf 9150666003643397701648))) (node (node (node (lf 2885787659) (lf 95668786282536) (lf 2885787659) (lf 2885787659)) (node (lf 3154452497) (lf 860280998322323492) (lf 3154452497) (lf 3154452497)) (node (lf 14832853149) (lf 91263223513096) (lf 14832853149) (lf 14832853149)) (lf 8658034785)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 891817740988891178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 8707745985290935238668) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 15944730714125) (lf 9298276029010826690656) (lf 15944730714125) (lf 15944730714125)) (node (lf 7315480645) (lf 909830485197799484) (lf 7315480645) (lf 7315480645)) (node (lf 16040911023) (lf 8560136017098110894116) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 160535408844804) (lf 1004410478438940684) (lf 160535408844804) (lf 160535408844804)) (node (lf 14832787653) (lf 945870277333106768) (lf 14832787653) (lf 14832787653)) (node (lf 16712130775) (lf 1062958370958917688) (lf 16712130775) (lf 16712130775)) (lf 119856968712216)))) (node (node (node (node (lf 1138821) (lf 113259898847256) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 1098983321835044876) (lf 1384489) (lf 1384489)) (node (lf 135804116164759) (lf 1062970465587028060) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 8560199085085080240196) (lf 8389615675) (lf 8389615675))) (node (node (lf 79174300680324) (lf 8855446054063609479208) (lf 79174300680324) (lf 79174300680324)) (node (lf 133603213598867) (lf 990896932388569124) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709958095008) (lf 1044938474622779400) (lf 123709958095008) (lf 123709958095008)) (lf 3178773)) (node (node (lf 1220741) (lf 136351656640566) (lf 1220741) (lf 1220741)) (node (lf 1564859) (lf 891817741525762098) (lf 1564859) (lf 1564859)) (node (lf 136905372803241) (lf 7453286327881157722132) (lf 136905372803241) (lf 136905372803241)) (lf 3359055)) (node (node (lf 8117414157133615890572) (lf 107758515421192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 131405666967755) (lf 936856481008582724) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 7231925411090868355114) (lf 1990771) (lf 1990771)) (lf 83572547584016))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (node (lf 7046897705) (lf 122605479067668) (lf 7046897705) (lf 7046897705)) (node (lf 51133398278219) (lf 882782497342062600) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 8707908148962381332554) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706439) (lf 1523770) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 122606687027238) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 1099008059235991560) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (node (lf 1468229559387799623) (lf 122608834625592) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16846250187) (lf 8707745989688981749780) (lf 16846250187) (lf 16846250187)) (lf 3342681)) (node (node (lf 1564815) (lf 127550328922120) (lf 1564815) (lf 1564815)) (node (lf 7584096337) (lf 1004413780866187334) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 7748542335944778924082) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 9298023790048298139676) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099466) (lf 1004418175557320724) (lf 128655344099466) (lf 128655344099466)) (node (lf 53332555816989) (lf 747687700647411720) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 1062940778773078054) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676933) (lf 909804095509299212) (lf 15906676933) (lf 15906676933)) (lf 3227955)) (node (node (lf 6107144219) (lf 9150666037728258162766) (lf 6107144219) (lf 6107144219)) (node (lf 129207314800843) (lf 129755190755384) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573168868) (lf 8117369123332002562084) (lf 138554573168868) (lf 138554573168868)) (lf 3309923)) (node (node (lf 10805780625) (lf 765688908842614796) (lf 10805780625) (lf 10805780625)) (node (lf 50033618214931) (lf 945866978798223434) (lf 50033618214931) (lf 50033618214931)) (node (lf 2040053) (lf 891816085010481208) (lf 2040053) (lf 2040053)) (lf 9297861658262689251352))) (node (node (node (lf 10403029131) (lf 1376296) (lf 10403029131) (lf 10403029131)) (node (lf 7583686673) (lf 90166329278500) (lf 7583686673) (lf 7583686673)) (node (lf 139103322218653) (lf 891806189405683720) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 138553498501216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 945860936517435434) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 8117504218126684389388) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 51129237020685) (lf 81368088477704) (lf 51129237020685) (lf 51129237020685)) (node (lf 7315480589) (lf 1004418178241675324) (lf 7315480589) (lf 7315480589)) (node (lf 7584211053) (lf 8707745998485074772004) (lf 7584211053) (lf 7584211053)) (lf 3277173)) (node (node (lf 125355601207428) (lf 909832137485139980) (lf 125355601207428) (lf 125355601207428)) (node (lf 14161584277) (lf 1044949469739343952) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 1062960569982206008) (lf 16577781975) (lf 16577781975)) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 738671709124853780) (lf 57727112241189) (lf 57727112241189)) (node (lf 1108007568553951382) (lf 1099000919389798492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 8707800059272789360708) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 1425454) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 1044925280483532836) (lf 16443220147) (lf 16443220147)) (node (lf 942181) (lf 1044942872669356040) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 5838675991) (lf 9298167921729048674362) (lf 5838675991) (lf 5838675991)) (node (lf 4362575929) (lf 990896933328093234) (lf 4362575929) (lf 4362575929)) (node (lf 1117024664621465768) (lf 9002812830075578630164) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3244369)) (node (node (lf 1319067) (lf 122608834625544) (lf 1319067) (lf 1319067)) (node (lf 113813078204559) (lf 990899676537126980) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 7305793456577180106802) (lf 7852679219) (lf 7852679219)) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 11342758052) (lf 882786897200971796) (lf 11342758052) (lf 11342758052)) (node (lf 138003542139091) (lf 765693303332175880) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527069) (lf 9003056058540317540434) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1140957193) (lf 138550948364346) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 1004410480183771174) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 7453151215494289850380) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 1677893641) (lf 131956025983066) (lf 1677893641) (lf 1677893641)) (node (lf 12027736550504854511622) (lf 114362027737144) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1941613) (lf 8560235087493820203028) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 2214830097) (lf 134148203733000) (lf 2214830097) (lf 2214830097)) (node (lf 12396716473473078771728) (lf 990900776048754758) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1675405039932162148) (lf 7748569357542543196210) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 123154966773776))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943849737030778894) (lf 1044916484390510612) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8389402717) (lf 846766893925957640) (lf 8389402717) (lf 8389402717)) (lf 1958111)) (node (node (lf 5570224147) (lf 117661569302606) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 1099000915765919782) (lf 33539064487979) (lf 33539064487979)) (node (lf 15369543845) (lf 1062926485121597452) (lf 15369543845) (lf 15369543845)) (lf 3359031)) (node (node (lf 12550643867) (lf 8855446079352376918102) (lf 12550643867) (lf 12550643867)) (node (lf 128656686538890) (lf 134148203995192) (lf 128656686538890) (lf 128656686538890)) (node (lf 7449731119) (lf 882795691481956388) (lf 7449731119) (lf 7449731119)) (lf 3228009)) (node (node (lf 15100813457) (lf 105012756152332) (lf 15100813457) (lf 15100813457)) (node (lf 1522279352254488594) (lf 1044946177043005514) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 2007269) (lf 1098981670956531768) (lf 2007269) (lf 2007269)) (lf 92369177608216))) (node (node (node (lf 13624270987) (lf 136350717116456) (lf 13624270987) (lf 13624270987)) (node (lf 7583834129) (lf 882795693293994020) (lf 7583834129) (lf 7583834129)) (node (lf 794719) (lf 882803388063301640) (lf 794719) (lf 794719)) (lf 3285391)) (node (node (lf 1243008891927830532) (lf 7084369475098456277038) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16980091067) (lf 1044940128319766570) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 8707809035685718540300) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 86322065875085) (lf 105014366601224) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315628113) (lf 1044938474623066172) (lf 7315628113) (lf 7315628113)) (node (lf 7584194641) (lf 8707773020082839044132) (lf 7584194641) (lf 7584194641)) (lf 3449251)) (node (node (lf 10847144907794660253702) (lf 1004417075508805644) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16443482261) (lf 990907373118521426) (lf 16443482261) (lf 16443482261)) (node (lf 2039929) (lf 1062970465587003448) (lf 2039929) (lf 2039929)) (lf 7084369463003828371480)))) (node (node (node (node (lf 1409359877) (lf 8265105198911463276568) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 860280997248581652) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510272537) (lf 1099005865245966440) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 8707854102468317904964) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723143) (lf 138550143057966) (lf 5301723143) (lf 5301723143)) (node (lf 12684927125) (lf 1062972118612672548) (lf 12684927125) (lf 12684927125)) (node (lf 1594336947366314084) (lf 1098987168514752520) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408159)) (node (node (lf 10268893319) (lf 8265123235300205346880) (lf 10268893319) (lf 10268893319)) (node (lf 12953567392) (lf 1062972119552196658) (lf 12953567392) (lf 12953567392)) (node (lf 7315742763) (lf 990873288056438804) (lf 7315742763) (lf 7315742763)) (lf 3227987)) (node (node (lf 1826977) (lf 114355585286152) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 1044957722250641476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8117450195821876772914) (lf 16846332147) (lf 16846332147)) (lf 105562780467216))) (node (node (node (lf 1105927) (lf 131951865233436) (lf 1105927) (lf 1105927)) (node (lf 15570641060) (lf 1004411578487455764) (lf 15570641060) (lf 15570641060)) (node (lf 120410684874907) (lf 882786895388639240) (lf 120410684874907) (lf 120410684874907)) (lf 1139548161054703804)) (node (node (lf 114909770817677) (lf 119859653066816) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107989974220062870) (lf 936853736994242598) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 7453223273088327909388) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 87971199107220) (lf 136354475212896) (lf 87971199107220) (lf 87971199107220)) (node (lf 117661570228358) (lf 115455096930360) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429788193594314408036) (lf 8117315080136474017828) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473761)) (node (node (lf 4362346521) (lf 666609717040283660) (lf 4362346521) (lf 4362346521)) (node (lf 132506252353681) (lf 1062958376529264710) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114419) (lf 8117513246216660074546) (lf 16712114419) (lf 16712114419)) (lf 9150512881256066826256))) (node (node (node (lf 9740061028098481635332) (lf 8265105201110486532124) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176664260774) (lf 1098959680724262932) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101305051) (lf 990882084149297160) (lf 15101305051) (lf 15101305051)) (lf 8658067569)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 1004406082405629994) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449927751) (lf 7453367388276404027404) (lf 7449927751) (lf 7449927751)) (lf 3391803)) (node (node (lf 12550627467) (lf 9298239996915272777818) (lf 12550627467) (lf 12550627467)) (node (lf 6241787979) (lf 1004410481660166204) (lf 6241787979) (lf 6241787979)) (node (lf 16175194287) (lf 990882084149461028) (lf 16175194287) (lf 16175194287)) (lf 3244397)) (node (node (lf 160531382312964) (lf 846753702135431180) (lf 160531382312964) (lf 160531382312964)) (node (lf 16309248211) (lf 1062960569982378058) (lf 16309248211) (lf 16309248211)) (node (lf 7986798679) (lf 990899676335603768) (lf 7986798679) (lf 7986798679)) (lf 105563317338136))) (node (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 1004411579561197604) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843423) (lf 107756703383560) (lf 1843423) (lf 1843423)) (lf 3408135)) (node (node (lf 1220755) (lf 8265006131814288850990) (lf 1220755) (lf 1220755)) (node (lf 139101174472861) (lf 1062972119015325738) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282196222757368004648) (lf 9003074034455920082956) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227975)) (node (node (lf 121506840682637) (lf 105014769303560) (lf 121506840682637) (lf 121506840682637)) (node (lf 6241689613) (lf 1098981670956818492) (lf 6241689613) (lf 6241689613)) (node (lf 132507192107217) (lf 8707908128071660404772) (lf 132507192107217) (lf 132507192107217)) (lf 3416479)) (node (node (lf 127005338443943) (lf 990868890211549196) (lf 127005338443943) (lf 127005338443943)) (node (lf 134155184259220) (lf 1044957723190165586) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121032761) (lf 7453367414664683094076) (lf 8121032761) (lf 8121032761)) (lf 9150404799263056248856))))))
set_option maxRecDepth 524288 in
private def p23489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc39846df8efe1b7a3a5c7870e9519fe3c3867e8e1f1e1c38746dd8f0e1b7236bc7870dad1d463b0876e8e571d8439547178eea1c5a384c7750e111b1e3ba86c68e531dec39447158ef61c52362c77b0d891a963bc86a48cdf1de4337471b8ef21c6a323c78b0c8d1d3e3c486468e9b1e34323474b8f0a191a24fc74d093d1d263a5849e8e8f1d2424f46a58e8e127a351c751093d1a863a7849e832b1a8c0ca469d8d4a0652341c6a1032919fe34e8194809319fc02446818d02012233dc6830091002e33d800a8cf319e400546758cea002a337c66f00153cc625c81e685b30c1c16c42db860e0b6a1c3c47d070d0e2e23e838a9cdb1204736480b88fe202a785c30f1e153b8e0e18ee29deb148477a4ed38b5a3b4a745c4bd1d153abe0e68eae9d6b0c1c75a4c938902324a737c3131cdd097e189825e873f12141cf4441890211021ccc48507310e76242839c85770c4415d42bf86220afa173c30f05cd106e241841a8833120c20c44178906105a15ec3110579104e2418412882b120c20a431b861a0c6a247c47f091d111e240844688871204221444589021112246c47f0919124623f84909e5f134476542ff83960bfa73dc4831cf53a1e1888e869e5b00d47264f2b8abe162a794c76b0b6d0986102820b09da098234fc69f03293c9e01683228db31ddc36c4f25809606ca791c55f0b0d3c860e780c89e3f16dc19186f70ee13c760e8831c9e371a4c3b84f198a82150c2564e6d82c239b278bc05309e60d1278ac6190c260a4243fc0ad01520062402c46b091d1fe640287f90fae0b0c43f47f9859a1fe2441c61708d21902402c80512120b1c4414f13862602947374f11894207ba34dc6ef0d353c3e0e7813e90fb13a428a47f78ab6156425647d58fee21f43ea82c50fa521f616882cb10f91fde16982c9059e1fda774c4d71dd1242e01680f30fff3bac19147d98ffe1f62440c8811081221e29984ac9103231417588b485c70c3c171480b83a6123a360c6e50d811ffe3ff82cd058622023ffc887058e242a3ecc7ff0fb20b044054f0d89e213b432d4f0b8c320b8a3fcc7f905822012784c75b0d171cdc3454f0789d2081a172c30f05c93c16299807b049d098e18982629bdf0c346f74f03896a13fa780c25f1dff159c2b184ac9dfb019c1224ce98842107c49f4cb3827a04dc6594cdf99be33a4671836719f533a666f8ce906ca339a676c4b5064533a61b58cdf99da33a41be8cde817302e405d8c2c9df719243044ef986da0da470f4ef7832e06840a04ef580d6091237bc7370ded3bce0cb81a1028d3bc606a802b1cfa3bbe73b80f28d271cdc349472189821c8438d87610ef21ab43b581e51ddb0b4c2db4eeb8df21a5637286949dd300ec0f74e4789e6391a1cdc47f0776029c1cd4ee783b20c7217fc2ff06393b9633183189dc711dc33583b509113b860ea831c9dbf12e401081e69dbb12f428f80671d16090c35c86a69db7032c3474ed99d86196a76bc48509060d1276ac1d701291b2e09b80f2892701ac12140cb8ef21b2a062c0cb033603120a4c47f03b2124a0a2c14503320522769c0e907c90ace18482b29da31a1c3794ecf899607ba766c4cb1d9700cc0f74ec980e60d52361c7870d85030e0ce81af01853b1e39d86978efe1a5a762c123028d3b0e30a8ec18c2612b204ac0a501910246048800f01293afe03983569cc714bc1a9861b09590c7e186831e9c6712140588e629c2f01cc1ac4c938c360f7c2214c31992632941c08c309c27384c70b837f19e5384e1be838319c133be6778e330702384a75ec4c50a4e152275dc6eb0e831d0c3a04eb983aa032275bc0311cce006275ac61102a20b62759c30f0c423ac62ac865a9d5f11fc236848e9d5b00e4193418f83b20c7a0c6c18d032e063a755c4b703c93aa60e781469d4f0854752c1e31d470174750c6a90d0f1dec3434e9f8abe162274ec6a703c93a6e1e683fa9d33186432d4e97830a024a74ac22b03c53a4e33886f09d2318ec2a54e8f844a078a746c6290b713a2e01381e68117022c0bb817d03651d7e3ba875e9d1318ac2dc4e878be604b415e4e858ada0f12383c7070ef21a9a741c00f064d3a062be865a9cff035407a4e7d8982079a73dc5f3025a105a73cc0f51cef1ab4348c7610d2139d6300865a9ce700d41934e718aba1622737c55f04c539b630b84429cd711fc2494e698a6601ec1ab4793827a17f43c94e6781be03740d94e65899e0c9a731c56907353986189856904c5397e1c6832709460d5a72ec31304c1396e2428569073d3966090813e8d6f12141cd467d8cfa1ada381c7370e051bee3bc87068ce319c437d4e538006394a72bc6fb0ef21d4a35cc7790d7119de33b87208eab136c19946738ce61d5272ac4ff093616ca729c2d70b2e0a0a368c6770da11bf633986fc9ca3135c1934e4f8bf213fa35ac77b0d69388626584d709a23882726c4c9064d0976189825c8d671de435946cf8d9e1af63ba86bc9c97137427f454f824e04ac00c454b8a9e128c2a541258252049400c411d823e047400c431d861a0c72724c589098a162a723c053041537be0e5831c9bb7391c6f783811bb5391e1b783691bc537fe1c08dfe9c8b12cc2fd85b29c87066c0d1818a9c83390449e87b987621ee2720c3af074a24a271fc04b009e06ca71ec1c50631) (q (ReplayFast.packedGroup 6 0xc0c5584639920e298c25e8acd09822b4c31b8639158e05c45584aa9920e298c3a5802b03ce1abc3498fcd01e604e455649238b2e248c5544fcd81aa034c5608fc515513f2621083d49f8b0c3c18880e981d216b41484fb58a4e1512491c30f0622163c2ca829101d22b023a5ca1b12461d2c1518655061a181c46249238e960a8c56985fd15591d2e4838a63061e0c443a58aa9053a03845568ad3052213042c789231f6a079c35687510bfa16da7dac90714c6006c0178fbf1565248e3a58aa9061e0c4407082910b1e241c531829d15a613045588acd0c56248c35687510b71248e4838a6315a6130449181e0954f1d7c29f474b95622a9c3a58acd1f6a27223a5c74b15613f0e4838a6303be08845564fbf898a0c9a3a5c30f061a22b47aa874a9f6b0e0c7da8ac6954f0c3c18688ad1f621d2a483c30f061a3efc7d88aa7120e3f1450d8299053e2aa4558891185ae22b2483c90712f62ab418b8ab105260a7c1508aa914362b4c00f8fc2920f3efc7d88aa7155a0c3c1888655061a2b2c7e48a1b054a0a6414f8ad30c0a2aa455885fb11020b5c483810312220b0c3f64fc9955a3f147e482a11f970c5c5584fc981da2b2c55681ab033a195456986050bf625ec09f81350fd93f1e18687de9f8b03b455681ab033a0c344bd813f1f8304d43ef4fb1861e0c4c7d84fbf93923efc14f8a1b004a0a84569829315522ab47e08fc51f8e2b2c2598fba9f8f3efc7e08fc513920a7c50d802505422b4c1498aa9155a3f0e7e18fba9f8b0a7c55681ab033a0c4418688c511420b2c09f87de9f833f047df4fc385422b4c25f8ab3007639327e0c2a11f4d3efe55889c9155a06bc0ce830d12f6030418b80b70f3d3ef6188830d1153231416188a89eab0c3c1898f549f77165c0698fb905021b4c06586930ed603cc16885b69f730b141618fb69ddb3c6c07942c78b2e034c16382810da6032c349876b1dda03ca163c2c705923ede0798f1b0b6d248e5588aad15a6193c1888655061a2b3431f862b121a0b2430389229f6b0e041fa8ab29f67147c77e4fb180e209227d7c4db00860cd27d6c02b01e639dc0f24fab89b63c0a7d4c4e706853e9e32a86069f4b079c2db8fa38ea21ab23a5c2d7154d0c1e183860f0e953e8636b86e68b57143c2c345a78b56169a7cfc02b03bd3e762698e729f37075c1df8e6a9f3314a42a24f978342111a7cac12302813e4e32885869f23008411384c11f1f017c7c6cea103c93e2e0b1862308853e262e386068237178408d82b49f0f0bbc4594f8588b605d27c1c4c306451e0e17787829f033e0411882231ac13e06643822518a93dfe1798f529d6f01c475b4f7d80e2024a7bdc4a30a213de616581150bba0ad26fecdfd1bf217f471d4dfd8bf217fc6fe4ce9902a33a44964f77825a106a3e7c44d0f9d38b6706893108462042706c41d083e205a073ccdf0eee38341c08e2c81cb039c07281b29eeb0f6c20949639e92048414a8142929f075418f494d85fa3b823e3c00d0026024a0c7c311031d1f16187815703651efe416844d10490ed61da89630f8e0eac4a743b58f7e0ed41d6894c8f7f1f141d487be9ee701c4294824c8f630e8c1d887b08a330ebc1d1894e8a2f145c25085189ee30f6c20b4f698ad23da27b7c531049d18c6306863090c7115c22e88629edb04b420c4f4584ea21da330c6611e893dae43f82629ed302c41314e339c663c1475847138d3a1c4a34dc69b02e91e0e0a6860f0f0605d27b3c6730e8d3d960fd826303520afa758c0b11d613d7e1878f5e9ea33d4419142db829a0b6a7b1c12308310b6e17782da9ec317ac32d45578692155c1c44f5f8c3a0b8c2d3c5a70cb53d7627f8f5b8ce61aa27acc14d05d605d20dbc1b71eae0bbc7a64f5788b6198424442db8c1e0b6a7aac52904953b8e08080f900311d8633587611dc53d4e12e82630ac6093a7a8c6b10df110ce308834908653d3e050838a9e9b053422d81bb0e761a5c04281749e97073c0604f4982420af23c0c03101190a3e30e815b051e0b9a32fc53d0cbe11740a7860d069218c43c084328f0718c434dc69b0f053d1e09082be9e8b1d842444f43839a39aa7a0c15908893cfe27983429e7b183421947818dca1e02763c1bb1d8d3cee0b1862308893ce60528e5c88df11bc77c4ec79dc63b1c0ba4f37814a3b9275dcebb09113cd603980929e67075c2474f0183ae39aa77cc1cd091d3b962af8e5c9d6315a472e4ea78cee1bd2746c1a9028d1d8631887610e753956186818e9c7b1bdc3504e1383960c7a677c6790d4120160e8831e8fb306543a647d5897e3c7a3c6c55f04bd1b8e3718744811700c4045478b896639523c4c3131e011e1e0108ea68f0b007c365477f89723a323bec4c11d111dee7098cee8ef311fc402477786de3be23bac02319d91dbe30a8eb08ecf1f543ec4743860a3b92249c52109251cde0158e7c8e6712dc747448988ee122215ac3090569095e18582568ddf0c1471e4319860a0c62218c479086110ce23c8432871311f41c4469d8dde1a72376c6ef0dd91b8e37786e2832b1d0c0ca46998e861a62388c7430e211b963a1873280171b9400546c98dca1b22358c6e50d611a36372868c8dab1b9436a46798e6e19e2396c7370e591c8e39b87228cf71d9c33d47658ece1d92340c7770d011d863bf877c8e63) (ReplayFast.packedGroup 6 0x9fe1878311062600fc0098015052225dc255877504a21bc413f8a668f630c3c1888313040a081c00a87b08d43298c187831106261a844e88b1d1342005414884a90b46081c5d38bc513722a84612820f00462b4a4d0cb1d06220c4c102820d041e136458a8a7513422e825eec043026a017a58ac311062608141078a6317ba2c545908a7a97bb2a6c590c02f1ea23aaa58ac30f06220c4c10684a90522038426c8205041e2c8450a802d06462c543794b21805e2b4a58eca6316122c3c5358b1d005e26041158ad39642078a4e8cb9b1faa2a52350c6a1173626664cc89ac934b01c4128499994c62eec0218a95005e306418883130446078c35386af0ce21a2c02e80b3016e0d9c5018bd700e62664106800d011d266625384d91d7e0e1419946a18d422b4c4cc898c934315cc48981e0933326cc1b3899917ba268428f897e93430d9c4cc8fdb0b360c4418989d1041e08141038013094e26841ac843506fa26924e8c02f1eb627427edc367005e3d6c3a386a30dfa1ac47ec820f1d553f66531831106260814103803f0026129c4c989991f870d5c1c287549eb7298c26d899295a725dc350ca63061e0c4418986a1041e08ac102820714ea29ec5508a9b007e004c25384d904a2299c28f836715020d5c1c287550dfa3d6c3a346a194c62b4c3508b8314f63a16017890f9ea2078a350c90f14ea2a6c1b38a8109b62f74533851f1d0a1a847adc59b15160df41f48a8e9d0b008c7e8490f89b6010c010890e959b00845664b2189b62c825eec30f062614cc03d825096431aa458ac673162715cc27e4ad3974e2f14550802f15a52b3656686f895a7136c021890f83c61a9c35786a90ce21a2c339833500be108427f427f89b6243a061c639018612bc26b84c909a6133c18983110942081c106830f0946004c2528015052200fc13f490f8ce21a943aa85210a3e0e141ab8bdc84ff0c3c1898251041e298c13f89b91366264c4d6897f1302147c26d85f90b2e3d9c27f427f94c619540d58419041e1964569827f0b0e243c26d85f915423094520c02113a315cc39989139eb613f2487ca95183e306458d80210b2e078c35786ad0d161d4402f85b9084214f4497427f8caa180c18783111262244c487840904fe2a545fd8b1b00420fbc52a8137148109fe187831304a2136c27f875313a22c846128b0104fe147c35249d189b613fc3ac8751162627445354b1389b613fc3ae86b115652b4e5dd8a7b161e2f1401085970bf216dc7d18eaa959b1ac47554acb894e0d5a3d8c4a90521030e31c80c30f620c9a563c42312a1274625989d0957f0cd424d83d4957719dc3804ab380423aaa4aec41f12b92aa605b8792948f11f405081949483034c4f7c05f0d121a44079496b826e017a3d8ca63061e0c44189800d001e004400d8039007600d4102820d041e129c25484d909d20a444b587b11776264c51d8a7b161e12dc06986cb83c61abc34986ca8f631ec452a8a4712e2285425b804303c61a9c35786a90ce21a2c339833300ba13f41c280b31d091ec6187831105221ec44bb89ad130212dc06981df0d5e1ab4349875101ea05bc4d283f3137227462cb884a8f630c3c18882910626094402189d106b21ec41b680691482010c1878311052227bc338866f066a0354069840707ca2c52520c1ab033a195454a8a8f07e6180c5508141148127460d5819d0caa2aa40a086031566274454a8a4115412ace32a860316362c84520c1370bf2205a4e8c0d313a23aac0f284c1183d274635386af0cde1a4c04180f492d70c3c1898251140627a44b589c313a2010c1ab8eab070a1a9c338875493df1a9c7cf47b194822eb4574899915022c4c033804301a61ec47cf49d1940626f44f489d113de25ac4e189cd01a6010c0358eab0f6319e435740c3874206bc32c8a63073a06741938035018639ac1d3c7b112520e9c3db4aa98c9e06941f683f30885298e1888313143713cc029820c93930d4c1aa897b894e004c10649078a4e385a31cc63915662aa450d89071596248e2648eac920f241c53184b712f61ab43a8863915662aa450d83f915a6248c425497b920e298c4bd89c91552286c31c8ab31d162b34556c4cf1d5925ee5548a1b0c722acc1fc8ad31246241c5318f2d159612dc2fc85b70ee61ac4556802112f52ae6009808c955b241c3998a628c733f645638aa9143618e41bf836513922aec0188073157202340c08aac9573241c5318fd9158e0d9455d837f13920df4566852706e22afc0178fc30d5e1a2c75f838d157202cc4bd8043044601727e5c03103063cd2556cfcb15593f665548a1b120e298c1fa8ab31fa700bc2618fd29faf0e347344fd5805e3f4e7a881e69fa31bdc1914fcf89b60cba7e6c4351c2d3efe3578ac18d2623da558c18506052aa67e6890714c600ac4bd8aa90d5e1a4c079813515592aa64bd890714c6088c7cf48f7827203ca425c5f90b6d1fce17788ac8e970c44189830d11ee0b2c3f94639955a241c5318639159608a4186886d0c72241c11c46398e963f344838a63005603b455484970986130425e8ab315a62b3431c80f50d1e1c6c1f98ab10baa212a558c19d034a061c01a8fbe90972b1c0ce830d109e0fb42478ac1109611341eb4639920e298c55484c115a6130c559874b0c722ac41f98ac695630594187830d02e2))) (q (ReplayFast.packedGroup 6 0xc4c78384c7046a13a41fb864f034a2a3c1be836515362a0448385270886168425647af862e25dc0d7819d061a03044bd87ae9343130c188831313423c1a4ccc2c106220c4c783820f046a298c5c18a75131a00844f481de92e3250c1608311062613a4106803f1e0e083c11a897114ea263451a8021026a017c343c6870d52077a4c0c0d5135925c618883131e0e13a41068015007e083c5318999098600bc4c08971147607944f4c6af0d1626e609e89b2930300bc26181e50d5e1a4c345813901e6034c06a89ad00be26024d6c30f06223f1414885a31809266618883131e0e083c11a8a6314f625dc50a8023026a26cc344869101e6264e06980d514d63f14545494385820c4418984e9041a3c1c1078235128629d4260898d00420794357868b002600fc0068993027a0164059808e932713044c6802103ca1abc345803f13c602dc09e805892870c4418984e9041a004c01f800d1e0e083c11a84bf1286008c19186a10df202cc358808f03ca25ee05b89c2928712fc74289769223149c487c4c50b061522350c02306463b4402e42c1964a0c441898f07046a29b4017820f0986243a13fc5830a2104be061863904fe04ba041c0830cdd09fe4bd82c114c61fd44d6820f04fe2e0c4c686a10ea61d6c065868b15c22c94488801f146a0a945d38299053e2c247298b5a8d43298c5c184db164a083c16084ff0bf6250a13fc9ad041e1fd4531830f06220c4c4c98999004626e413f8b2b15b61a8426d804300ba02cc047809100c6004c00b8073041a2cc425084a7095214841488b0506ce2d3c2a68549060215b459184fd05ae1d4c35c824484ff298c4c989ad133226e4011820f0fea0c3c188831312222b9c501805f00c200fc05980b7041a27a425484d9011e09fc00b8073178a0a445d685fb161e148478185971ecd280e32a813514760a943028bc50bf63ef2488c30f0caa0c344d981351406181414d82a5144a287c15089111461280e188830d1f7a274616582d1114126e60f489ac8d432cac4eb80430d4126b61888313040a00344d649998fea25fc187830d130a266414d89810542262c488c317122126661888313137226644e8800d03d208124e8c9d11eb626b41078f031fa21d6a4e8c7f512fe3d6c00d802d12e226b41078f030ea6032c14c829f1302394c4c549ad86220c4c788820693271a343ae8b75004600b47ad8971130a0a944cc822f1e0509fe4c981ab033a0c3415082a516c209fc51d497b85822e6c5df8311062625ec25081eb040d25ee5208c1914c62eec4d68043004625ec1078b4900ba274405980b71406023c039836717ad29064d6802309a225ec5df820f09a22d244e88a4114c62eec4d680430c9e0c44189805d00be02cc09a8091011e295458d801303020a941068641183f129c2a64bbf935a2ec60118b758d1a1be41914b1b935a06ac0ce8183030a295409f8b75026a0c5c7e34a41935a06ac0d7819d06220c3450180c1016e1e7c3cd831705862dd43c7829f027d27464d681ab035e067401b803314aa04fc50180c1026a02dc3c7497b86220c4c1028803801a07ba3fac30f06220c4c125897b04910b064e88b9b097630641608f5515ed0b064e88b9b097e307c5318bbb135a008c24b8b49135a06ac187819d06220c3414d82a1054a2c6c5ba8a55027e0b5c09a80d310061fd414182c10da61a2c4d949d1896a12cc4a1c98d174e06ac0ce830d164a0a841528b5b146a09fe09f8251862e3f02097c0c3025e094425b84b514e909465cd84c3152904be061863904fe2904128812f17351d9e433826b10d904be5a4812f044e26b2097cb49005e298c5dd865503ca1a9c35786b90d1626b4021805f128604bc52a87670c0a13342e4829d05462c6c5ba8f550a9a2bdc29382d71dea2f5a3b3cb4906220c3411f87668f63129c2a242518c72030c5208bb1177e00bc12881e50d5e1bdc3ba8a4104a2298c4c985f913a10946017830f06220c4c107822b040a081c3d88f5b0026129c4c082510b2e25fc0f386a70ce21a942908fd8977f030c5df81e10d5219cc31c8a6301862e0c26d8e4e976318e40618a4104fe0c441898bb1005e0c8c37c86b103ca083c11582070942129c4dc85d50a992ec60618ba70baa2ec45dfc22b13192ec631c8a6301862e0c26d8bb10d5219cc27e856d0a952ec60f2802113192c7625084a70a912b4e187831101c303841484a4194ea2a545208acd14c629ec26d8ad314da1be43468977008608cc7d584fd1366017409782d104de1d2a58ac5271d7d2b4e1918acd804625da520ca950eb61bdc3ba897693a300bc56681e49367010c02f4999937217ec4c24943805604d41138f8e8d4302dc02e427f94c609fc5c18b9b14ea2e8426d898d0456290213fc6a104fe26644a18a9b13a226ca566c6a90ce63eaa4e8c02f04562b341914943933227442d886590caa161c53686050ae617ec4a149d18b2e0c3c18883131d0a083c1158205040e3f6c00984a70a3e09444bf427f8d4209fc54a8b1b005e1ec44d0c20f121d09fe531827f14f62c3c5df802f1f8a1ec45d8820f0b2a079435386af0d5a1bdc3a887750b723d6c29dc53b0d4909fe58e87b1041e09fc7428a9a84ff1ec41078fc509b60c3c18883131d0a2a2c2ca827f041a129c2548291002e03841288a1514ce00b428f8e3d0645) (q (ReplayFast.packedGroup 6 0x1af439186790e920f54203832d02cf0d0c62c4113803600e462680d5007631940898caf0d022682089c113194600ec6328039189a03544db89bb064a006c00783cd0a4e0d6421689c30d721c6c1eb83d3093a125c2c78a31095a32445338c7500ce3bf4121866f013a2a1c08c8cad0e661abc34980f502d6059c0ca86e10b31270e01c8c4d01aa006c53d41138072313406a803b18ca0c9400d800d06de32bc1b68cab022632b44e18a7b8d1e29ea4e1c06901aa1c6c3378a871516125c4e14a8b81aa079c357869314f703cc340c1391915044e06a84b71462324403489b7137628ec3998c750d4e1abc29086b90cde1a4c77e849301ea03cc04e816b02ce044c0ca86830dc216643528a7b09b61a022ccc5990b360b624e1c3d5080e10244e14a8789d2139c6368047193d2a06273834094e329c407a4a7b8a421ae433786a503e6124a53ace791d1529c61eb8a6d8e361a3a535c3431881299e2948a3b1f16093a51dc63b1475298e2fc8424948305b473f44418c2e110251dc5290a9928d62948548946305b473c81e69457149c1ab4a1f8b66285629e84f8941f14cc1ac406581b201943374a0984562aca4fcc4db13bb010c19949d7935a05b43b886931cfd273634a878493870d0c64f49a589b610244d2832e937b1d544d2cabb07a526867778e8a93331c9434a80f2932704dc778498b826e32822e9c5d30c7d26162f98f7692ff128c250838d0682245e0098356922b009c0108c2e916f08440f14849805e3e0a364c6c915c11fc606d859b07ad1f4e523874c8e97002414146c984aa030a348c5270a99168e48a8917089e212214ac497064509fe17888b6842706945368a6b042609fc09e897684ff285406182b1018607c41888237043204243e9421381da29ac06182b103e206ac0ce831112ee04fc11b8219026a1f4a0d2c2130fe2270c0d28aa1052e29b45388fb11286299a0d2c2130fe2270c0d28fb114cd06961098fc50fe22a2c2ca85a3138629d40d28ad3142a0c3c18882910022033400b802d04fe1a4454d8907085a0f5c392869505291a461098fc50fe22a2c2ca85a3138629d40d28ad3142a0c3c18882910022033400b86c90b72189c18689ad0efe25fa13fca8b0b2a1b242db85f70482030c327865915021484348849f0e96136426e853506ba2a5413f8a868d2300b4348867711273f24079474b8186127c26c84dd06ce12b454a84c515351b2601687710d260a5607a8165012506967e28a8b0b2a12ac4c28a6711262a6c0d282950b721dac38d83d7085a385c540806b0a42262a14ac4ab094a189c2a641a591262a6c7e280091326285414a8a6d14e212ac4c28a67151616540d2874b0b6d06963b986c90ed600c44c28a670186193c0d2898b0a422a0403989070886060c04680b3043226824c5c6b9130a299c4c580c2912712ac4c28a671f8a2a2c2ca80c30a3e224c0048993142a0a54538862b0b721dac35c898b84aa090a449c4ab1f8a2a2c2ca88930ee216e4313898a91271654449498b861e0c34315862912ff29c45588a8e91271c8c1eb842d06ce385c54047f18fe20a642d18fc501860a4c449897f164a28ac59e89d71646165406a8fb1135a2b6c3b5851f0e361a941ea84d909c2101c595837306ce0cf459b838d166125fe44982930fe20a6c14c85a31f8a25fc4f18b5b1f62250c570497f92fe26f45188fb11286287a4bfc5370c9e18fc4bf899901aa00b44c589dc93330c347d8899915ba18ac18b88c6933303542ca802d01860c4c186825513323ee444a499986220c4c448498b935a2b043b8497f93f22db47d8894315dd224e149829b141e2df45aa8fb112862c023f8c29b042626944cc87f114122d3c1498b791f62250c57d47f18b461fc44eb829313ba3d544a189cc906f18142fd88808fe33d547e2829905261fc450f8aef15b600b406a883701e604d44bf483781aa165434786930e361dc41eb85b70b7210b42fd8627120e2bdc2a58ae90b060d7457547f18b62030c1878313061a1fc45918255112a224c20182ed05d6227c23888368fe3250c5188b6d005a165406a8a31018606ac0ce83110626095409f898b026a3f1c7dc87f093332e847aa8ae105262d6c4c0cb251287030c189830d1331168e10980c306260c342d184bf097229d45d082931eaa2d6c592899915c1168e1098fc5061e0c444c084bb134a168c148829b053a03345458943142926960618313061a2a8461282931eaa2df45aa89991601250e01684b50976125c061830f0622168c148801505362a544e18a9b14da250c53388f70d1e1c6c1ea83d7080e10b44838a8100d619bc0238fa914f5260653a829b174d084e06189a5098613045d3829d164a28d4109802b13023efc7cf4a258022005c0464981819a2602501c63b0a9926964d2897b1d0909fe262827e934b26944f149e98d4e1abc356871b0d261d441ea80f3084216da4d6c5951d11269606183131f622b8412a88969343095418b82789333095418b88948e97030c18b825502121d2a13dc25504f526161878313134925ee0618213042a26124b8c5fb0b6d250e18783130a5226923d7c017052118e602e8f0909f90b062ff84fe825f136c27e40c38c720c4418980c3025e3c1c11a82c1128625c44cc87af005e2b323d7c31106263c1c11a89a115420a8c53887af0622) (ReplayFast.packedGroup 6 0x2c642cb85f91e3d24f65ea860d00d220ac74d8893889a305c259865307de2fe430185f9104e11fc2418481090a224c2048bb91e2e2b244d48041043e13fc3a9875b0cde1a2c1e7895d00bd224e2418481090a254c1a48948905700744d448278906121426e84db103b2b2478b8bb8901b00fc2418485067d202606083c68c1b1834403ca5306da2912306c3f90c1a2f541b48b988c1b0fe41b6837f1719177e24084851d9111362ef844d0c1a302c1fb881c8f9f19c438d83d507a6126c1a4832e8e4711fc240863708e518363068b9f06ca1c8a306c5df089a0fe440e44538b2a114c73f45df889a26c440387cf173e26c4011860d17b60da450383651816308c25f844d08fe12041f5818317fe11cc2ca862706461bd43a885b30842108c2ef47cf890a12044068a071d922f6c4d887cf1012302a406c44d101a2f6c1b68c0b07ea207652c8137136120362ad8c1d0706302c40489b08d7b0f0c35e83c08ceb19dc33a47cf889a1f3c09b842f14b20fbc5ff4809889a0fd4403c13714b11f3e226847f0906194c24086030f9e25744a947cf88fe120c2408421158d113622681ad033e1f3c0a048018942307a3fec4cf1ce51f3e084844c8f9b120c240848506aa0d4c00b84ab07c9190e14f86428e93194c304467b8902121403d853306b5113633d844d0ab62f6c3a485cf0e9f11fc24087cd06921d3a3e6c47f090a1f32226c44d183a1f3c5cf83f507e60f9c52c8c2317fe3bc454c87fb807639423e7c60d06ce2f6a04fc09b013e19ba3a4c67b08fe194c24286030e920d243e6c81b083a20723a4c47f0902208c33d86530c061d223dfc48309023b4a3a7c8230e93107441244539e3616e2226cc0b089a1d2432686410602114c240844b08b21f2a229c47f09021f3422988228e93302c23f8749089611444154749981611fc240882308ae209a226cc0b08fe120422685d501b303643a4882308b6209a3a4c44f08aa20aa226cb4d1816067c0d3844d021a0622226c1ad0ca61204180829705f60af422687fb100e0b142e78824889b11fc240844d10121ff416285cf10511136226880d10020b142e787be8e4718345ed45df8906120423f8951090a251c76485de8de73bac07746e1884e1b7e39486f28d7b1a042c3467b8cf6121424189248cf719ec5ed848309020d2449546818362067c2678e73018119ee240848506a60d5430684a3001e0c9c5cf460d89021214764855b140e0e0460e45df86922f6a030c01d016e3e34030416b940e177c0b545d9895615322c7c25503ed05ae306858f0bb2281c25a816b0eb61bdc33d83228bb3281c15285d88cf700bc15289c68b1f183450384b5142617e42c78f1f005e19ec4e3458f890612042c7859513fa038c1f2467b896a0a644ed89d5045e165c0b585b70c8f1d443ac460d940e270401684b506461bcc33985df02d608bc4ed45df8bfe276a2ecc225138d16664f68f171395156e240848505b3149c1a9416b896a120c2428fab13da3c5c72589ca8233014c79f411385ee3c2a06cc7cb0f9e1f3204ecedb050501261188b12807304640898049007600e461a80d50b2a003c04e8c6301b21c8c1eb842d06b205aa06cc03b013a318c25c8039186a165400d800f0ee21dfc2db85b918be03640b5c36f18b5036606a859506ae0d64216845f07ae1c9434a8e7f01e6108c1bd853d010a317449e83bd0f6d027601d8039186a03542ca801b001e036462d8359085a02741eb40d982d61dc401d8039186a03542ca801b06da317c16c8c5714821a3c38d83d501b2102462c84e718c21556259884a85b30c94501416b807600e461a80d50b2a0c9400d800d0d261c8c5208e7f07ae0f5462b816502de10b42038c5f0c76151423980d90812156c62c833f09ce0ee42c541198036046408984c102d616544f48736855f1a4c391889283e7011c0fb416b8232044c26085950072006c00681e70d4e1ab438d875107aa16dc20384090bf231047d48c488233044c2ca84c1003600e406a81188093044c2ca803b0072006c02480d5186a130408cce7d0d5a1d442db85fd1875012608980490b2a00ec01c801b001a046461a8c43098201a40b586a703cd05ae253851b0e361a9433783d5080e0cb45354119822605ac08c84c10b2a1c943b983d50b6e1084778416b8232059e3588736823300ec25385950036036404ec7250d2a027206cc03b001a059c1ea409d81e604e462a40498a36165401d8039003600342938533055e09f406c8c3518c6314406a84b900ce275c0b58efd0486315404e80490d49027601d8039186a006c34788f680931c6c33783d707aa046404e81f3065a3ad436f804881b30abc13e801b007214cc293851b0b2a13042cc81e701aa036435386ad12e625bc6258c370d721a943a8877d1dba3bf42dc85b70aaa183c32e85d90e9e1b7c16c42af80720abc2cc80db01aa30e22ccc4c1001a006c2ca85270a66079c35687510b6e16e432e851b0d4e1a9438d84a707ae0f5423c84070c1a0d0c2cc85df081231ba2efc5df00ce3b74337830b0aaa046404e81f3065a19ec323459998e63274033832d0cdd0abe006801b007200ec2998527094e146c2ca8c3518c6314462980d50972019c0b5824304a6059c1ea87250cee1b54005849f050207cc157820d189d059e203840902cd05ae253851b0d7e)))) (q (q (ReplayFast.packedGroup 6 0x10bc24184810bfe10244a945b186b6113425b8e8486b70894226418b889a05ac50c84b7031628e4017835b0645062e06389c103161ff452e435b8df21ac4747418b82d62864321818b14c218bc226860d096e1d1c33985b08317031c4e0818b0946134c51c864709021214039835a8c87147428f8a450cf628822d8c60d009225d20c5c0c713821a947398a3882d7113c226818b02d616c43218a5d07e628e4352c481090a3b24323c3671489190e1f98a39096a0fa452784d50c1a3cbc31b829b041e152c2a68a290ada146c2cd8f6709f918be24184810b2a165c5278ed3145116c6226844f02d6062c3298605006612042428ec9148a16c452e8e5106ce28e22d8ca61145e17ec259860d00663cbc10785b1030a0aa43df8a4f0b2a11c42a5856d0b6e191c27d45b18c9a11fc0cf81a7090211cc049863b00e228cc18e82e51101113e0b5803303160774226847f033e069c329848107d6060c227855b07ea0a7c391829908e6024c4b7860502260c74313801300e2216444089e916de2b7c5b485950b7614843b586a509b2136c76b8b62889f062c0b581830c9a11fc240847307ee270a1fec65708fe12142c383c082d7062c063816b13810ed62fc85b286571dac50f416b82d60fd44f3418b8c9a062c19586430656062c1da82a507fa30a460b862f13ad0ff61fe86290c5a27b21fecc110c560a7c5b943b58656062c32b8587089a194c1528605076a15cc6148b530bf623d21dac3b508fe12044af844b12c90ed66088c17168e15cc2fd89688657062c06389c114a6297424284811d920dac522418b818e1134326819f034e062c1da829b05420b8c0c48a33145e0c7419543b5818e062c24089c1120e2914797820f0066294c226860d09a2194c53084b3076a0a4c5148a2f0c0a165c2fd83fd0602152c227854c87fb17ec259860d08fe024c43180711c8a288449c876a876b031c0c58a61138200cc529864d033e069c0c48a33012601c451082e507fa0ed451445a387f2279a0c5c29f09a21134326818b1402209c79782a50532083c3208c1716322d1c2a5854d0966165c2fd844f8ada146c7b384fa83170a9414f864d0c82113c1b2844d0ca61204302818b13ce278450989db07de18b42fd89fd085e25820c5c4d10a9a14a40c586810a730434048444f8ab60a7c226864d08fe194c2408bd516d20a943208be50c0a2cd431685fb12ce112c4b043fd94c21134326819f034e194c149818914660b94517831d106d0ed6326847f033e069c24082e90c5a0b5c0c486410b450cae2e785ff1101062e14f81a70c9a0b94226865315ca2e645af82a505322eac3028641161a2ca431682d70bf62462063c44f0ab6031c0c5844f089a0cac1da838314a50ed653085f90cf6288428f860d09620ed41f38a4f0b2a251a195c0c703160cac1f983b48657031c0c5832b149e0fb41dac38114710cae063832b143213541e683fd00760c9a063c44d031612c4227867b0902121406383b507d616c43c38ae512ba2e5428f87470dfa0d541a98013094e3b5c5c38409066a010c4c844f98a7213e23c3c381031516c61c083eb0b622e5235ec6290b650ed6063838107062e62063c3f907ea031c1c18c16818f0fe403f844d10b2194c1fc86030c9a0fd431e844d0cae161c0d8847f033e121440481b108fe067c24280c7076a2fb4314857312d1062e195844f00fe113452e8a9f0d7a12d40c58ba48d7b11342278a5d06562a7c3e68c030f0e01fc240848506a6146c0c58ba500521af43788322831719ec1fa8c1115fe193423f819f034e12041528c290c7a0a7c14c82e516f6062c58f82d70c5a168a3c3c483090a137426d89b08d7b1a942cd8595163e0a7461446a380821e1a2d8c59b0b2a2c3414e8baa8657113c2ad844f0cae11fc2428587065629741bd83c114950cae32b8587089a16c450e86a7004e120c24084850f9a0d541a980630026146c2538ed70d4615cc47288e911ba0e0c5fc832b17711a8e35884b71822300c5e1837f09b62e9435183f90b2a30a22d8c3f50cae161c23f84850782195c2c3807f036211fc0cf8485018e39045f983811721113e22786bd140e16c251fc5950b71281e22683f707ea009c25b8a0706461be43588a1d804e1cca503c027096e25745d582250bf23d740f14a0387822e424f6c29f16f527561e08bcc8b63113c4ea85b10d7a11340cf865314060da4542829f063a2da459a860513d9280e1fa819f14f20a7c18e829f16be16c422686530c0a2ca44f6c3170bf623124eac44f0d7a27541fb8be493d32a944ebc29f170127561b483f507ee2eaa4e5c4dd0082087c0fb49c3853e18fa4dbc4b71d2926c65e18f1715a125be25b84b5096629e41528baa927b14a412749398a421a92415c4dd09b6201e5328f1714fd1af652288071056195c23f84850d7920ae1b18a4a900f0da451c444f889e201a306c483090a137426d8a1d1e2e28fa227c82b0c1a0db422748598bf224f2227c44d17ca21642fc844e90b3194c301444f88fe120c2408939127e24c4706844f020a2162389c483090a137426d8abd1e2e2eba1e7c71307110cae1e7832b0cdd2576241848509ba136c4a4cab71e2e2e1a4a3c6a51e5124f62ff8b589127120c2428ad71e2e2f22415c60d089a120c2408bd5182e01a4259882b11262e6449e8bf91da6) (q (ReplayFast.packedGroup 6 0x253c4ed49e1917209b444b49db899613540f58dfd13af2314139887690f3132c26a81eb10f1271e46282770f5521e6328860510f221dc4c48e55063e21cc0e884230fa127063d5826f113925c667980b71949254e4a9826f04da1e7a4a9c89504ee1e62455c18501211eb646382770f59227e07283e490f309d427b87aa845f08bc4b8831b0c96270443c88c3113e0c5c6b084c70c7e254c6b2489f8636230c6b38d55098e227c43a850d11e20b443f581090559227e6aa831b11861944167860711e121e618d84a30c9621e445584c7099218fc29e88c704da0c5c44f8d570ad20e041b38cbb1d7e356a455c8790636192c6b083170a7a174c46348798636192c3288d671aaa131c31f853d10f2231c286826d11ea227c16282d111561fbc0fd8f4693830c6c325865109aa132c31f86051382230c47988f1138e0c5c3158dfa938f132c6e982cf138707ac43a49c18a7a07ac43c49b784ea1e524d8c4a3094219644af80c10cf602942b549a191a214f446a487990f225f41398ee1118d26264c4879f04e61e5a4cbc78f08461e9a4c4c27504ee21b24bec87904ea1eb24b8c22f12e225f418d89891afe358c18b89970a1a358c6c185fd1189265e117897112fa26246b18317063621b41168c629313132c18d8df9062e19443028dfd118925f626384d51afd25d639f87650af525c670284cb1ad108be177822e92931ea42fdc26b11350bbe2b988d0845f0c6c27a8651045e35a46b183170c1217fc462422f83d613d432884d50c0a192c31f831b0bf625c4177822f1bfa21da117c21d045e3622177c4d509ea194430285fb0c9618fc4a482e505de08bc1188c8892e3251c4b884f704e623124b8c86d10f20bb443545fb9c1237542fd822f10ed25be66e836719b525a60e480c892cf259c6b5836f1979259e1c08367197d2596038808e92bf065c0d180c085df21e4177886b032e055c18e895e85df0bb4177886d1bde20ba4a4c4a3094225224b0c1c90181257e43c882f05e221b24aec2711185251e47988b3128e0bb46f788c292a718ac479494984b60824009824c928f20fc7c388f28d9b0084366493f804e29d249cc027134124c625989708d7b12e435e40618446018248cc027146101262588048922b06ec7c2474f89c61d3a47bc02703c5224e01581e4910312d47934863861e3a6242cc02514811c4e1858a468aaf02842ab443382a210ca094c1290e25212e0178914906f06ec7ab46ef8cda1bba227c0ed089d20ae01a8f3490533e04110822f18c1090e033851f0485209e25f8322904b10d41ac48218be63db2404c4e309ca196a403c45b0ec10ace2ee82b280db01c40368e5c8f9b056422147878ca2192c2d787f68ee706840cc81868e9f148c26284ac8e9313ac1a04723809a06ca389c201057d1c0e13b88b883ef13740fb46cd842a1b2e7c680588d4b3c34105811f1e4919ee24280a7036516162b084ac8a33192c35b41d983b2123a229c071049d0ff62e7860a82eb06ec0ba41f983723d620c5c02b08a5050627a814103160fc40fc80d90ca613d430484f507fa195c23f8483090a13d42c2867b0bfe24c449f851908122fa233dc65709ea16142418b4116a62cec2048571125d05060a08139026e26220a0c0ed033e06b40a0847f0906204440a85cf1c19191e00083228c871c0c3574599803e2f7206cc5990966224c25a867b09ea1b2c366816b01da190c0d68483033e12141f98141103a04dc1f980ed01b1166638988930c8e13d436586cd02d61664321801f026e1a92389c6cb0d9a1c4c32184f502d603b40d68483033e12141f98141026e1c8c78b8bb901b311fc0cf81a709020362391c64309ea1b2c366816b0e2604dc076819f035a05041f9847f034e120456480d9854217540c480d88e2719ec32184f50d961b340b58599026e242a366c483090a201a365c643004212dc74a86cb1126190c11584b7018e1aa43398e4e8d97190c01084f50d96062c1fc867b0eea1be435889b68d97190c1158599004212dc365467b890612144a4459981aa034c366867b0b5a1662368ce7704511b362418481019a03541f2867a8c8f120c24085950b2e19ec76985988c5f035447b45a39cba08322ccc483090a1b42217cfa303c908a601580f2818f137426d87230cf618bc27a86cd02d6168c114818b018e166424a849b164225742ef871307f2224c323876b0ee61c6c35881e500060f5c21783f5104d1c8e27a86cd02d6168c0c584dd09b618bc2ff849509360fc41f7889312ba00bc78f46cd89ba136c2418481090a1b3406a80d30cf63b4c368cb111e2e2aaa366c1ad033e03b40a184db09ba18bc09c865309ea18242ff847f1052120c4108481104a125424d8485121625743a7844b0e26209c76483f30b32224c01286a59dda212a33dc483090a2b1478b8bb48c8f125424d89708c87120c24289971e2e25f2317c483090a2cbc78b8aae8b33120c24285988c1b098c7b945b1895612942a645a38906121441541f9831605ac063848103f2271c48383f907ee2a1453c8365152507e63a485b10b460d6c0c5844d07f212dc1f8895d172a2adc594829d161a166c06d82b105021b3436886b50d5a07e400081e48b47062c1f885b10b460fe45ca45a3890a120c78b85b10316031c2d183f916520fe45c38481120e2e3422683f71732) (ReplayFast.packedGroup 6 0x3a8a15fc12d057d08ee04d8175059608ec46842fb879209bc4cb42798d62078a11dc1d105f612bc107823b0992212c0f186ab0d8e1abc37b838b03a21a642bb84c9062a083c25184a10ad6094c13c83ad016e30c21d6c4c9098e33d44138ce085f739541e5423b83a20c5410781dd095e08ec1c585770ae60eb435386ab0d721b1c17d85cd04a6096c13c8243016e31c217dc2fb19e10e2e2bd8699071515ee17d89710f410eb60f188f7004230ca165c2cb04e90e2e46483ad0f410b1e55386aa83e713840f9427583a223420dac8a104ee1e6a0bac1b502ea080c0ea89b08407027c46841b983720bc43a14191938621d20bcc14f0d3618c20bac175129e06d20bac09b058e088c11081dd094605d44618265113615a475f8c891f023204264836718fd05d60ba809b058e088c11084a304e6270c2b488bb02f23afc34b8461117e0d24640417981360b1c110822304e6287c644417581360b1c11081b502ea230c4758265038a19b444d856911ba05e42e982e90af505e64618265113615a446e8211044223cc1c582e90dde1bac3a086dd014a128432c86570392021c0448179030a06cc1018a0708ae361a0bac211044a088403f8273138623042b4866b11760ea413a82e9032205d405284a10cb2195c0e48087011205e417c81b3040619820c8c9c30ad222ec1d4866b0aa2064213ac273138615a445d83a90cd6084411282210aa2174c0c8c8c7032209d441c46978c961a5a2bdc3190dd61d042bd864b08921a5e2e8863c82eb20e40dd845909121cec34b8175029a0bdc45645d38c96174a36ec83f074620da1c5c265113615a446e866d038a23cc1c5883f05e2116c18c86eb0e8215ee1d184888717099444d856911ba029433681c511e6195c0e480870112080c45383a308ae122439e87450db21bb408d86ef11ca251c2a787c484eb20dc39f8765071506464e1856911760ea433580a50aa219440e480870112080c434853d08ae15ec3b187690db21d04388811b091222f40c8854f04e90b1e0da894f058d19865038f52871714f42bd42c7813e21d2101c6590cae04943e281b31ea6054c1018018836b026c0da82c70ad225743d488dd0636395418f88eb03960eac41f82e90f520bcc17e88b311e63d3441b427593120e2a0dac761058e15a4129895d04ea1e8c435882f0636395418f87a7036a0ea417482f305fa1e744be814d0c1e116c41b86610e721cec36e869705b63b7448a486b9c2625723b0c2c70ad2257418d8e55063e072c17482c704a6257417982fd10ea20bc3cb887110e621ac4be845b106e053430787391d8e1d8436e8edd05b52626194841890e31e5c1d68870905f26dc41742c7858e21d43d48267113525764c4887512ba1ea2517c341015a0972514c2dd055528860f5823e940f013c10549ed845a086462749db80e6023a4ebcd6f198a0da46bb4963989e08746304879815228821c3c669037e0e1a403c64b13b51f961e080c88fbb1944304477f801a2ae204dc09b11a11c0e20e87e48da71e9c13a88728d43108447142c7858e09a413a879885f717342b483c4858f1e5c1378866845f0e4c029834083f30f140e98e6a83a31c0c3d0409b813608bc17481f905e60bf417d8e55063e253c0e882c687931f6c2118898858f0b1c2bb83c90fc215dc1e5813d18b90f266ae83c90d3315a42e6c7a104de225a163c8d50f4222bc41d88cf0c1e201a0fcc09b03f20b1c11f85cd046e0bbe46988b904da0b1417788968b9b358c2648d57041e12bc11b8c550b9a15a40fe8a811ab21c0c02186a08b9b15dc6ae84a3094215ac1c783671ab513de46982d111710e1e7bc8fa106310bbe0fd88a285930b143ee42c78ca21734286860483f321bc117809b03f2275c27b8989058e28e40e786510a2e3584164896310d10b1e4eb8a331ac615cc28b8d6083f319442e6860683db075c25184a11daa27b204fc8b904e621ba04dc4d5099607b404d86510c0a395418f887911e1026e0f682ef058e08bc46184cb09aa135c174865103d60a7c14988750c0a0994478889b0cd2281c2b48dfb1bc234846ca88dd01360c6437781b911d63abc41f409b86ce154437583730e221a640698597005a0e241c380450136027c33c868f0ed61b4c07a83810efe07e414141ed858e08bc0f6894f03d60bf429e897c8d4b1e3c13a87d083db0b1c177822f145e132c26a86510c0a135c0f581ed053e0a4c4eb86a5145228cc51c8f4910d20b24162886c945337841c08cd48d4b270c328860513ae28c451c81cf1e9219643258657027e3bdc3528a2894731f4413987de946328cc5188c8694670b44169886c946304dc6904869914209cc4344a2f83d62622514c1a9023a2886038825c943f14f44634a198fbe09dc3c74a139e8a1eaa4e1c9c304da09cc43349c390da09a444a42ef85de0b1a43cc8eb03a2108c3f542c789961354117865110f218146fc82c711e2270c503c2cf05a6230c40287ea858f132c26a86510c0a38ec71084af03d60b1a165c31f03960242163cdf90596253c14f82931a76372401682c71f7621b2165c65113120c7c0cc81d11bf20a7c1498d3b1b920af401682c710d221dc16587d090f321e426a84cb0ca218146fe88f0936326c44fec1a9018127b606480a70ad527a6784805c93b711ac31e487989961354328860510f2))) (q (ReplayFast.packedGroup 6 0x10436645858b92180a2bdced30555155e2ab88b88ac71da43ef455790760bac457455183d20062164c76905921fb227bc2f705c910ce27b87e0886307ac2a442db906e1b8c16d44239ee211ca20dc52b071e0d4a073ccdf01ce1ddc1c1837f1c210f7666880b719050eb60cc848e875711ac320434788c63d02185cdcd1baa0d9c6e8430788c218f217ec04707590aee266854485670da4697428989b6012213ec04304af0084752420189d60cf2092c19913f90156009800d0402049402a422f9c5a33a20fcc52b06ad04760268340814304740508018838705dc04941bd9e4206a4754419783ae1de20a8c55f0ac9025e2b18096829f13ac11740979052025a088c6370a99028607d813e813f2244135879a812f04440fc87eb012e027c0508f9b05f9044604b8eaf012e028427b81111f36027c0a6c69b117104460fc809f0136226c461857b107e06fc3d481d70aca161447982f10e861bac388848f1cd6117c1d083bb11d2155c46e40a19caa025e3f088d3012e07e404f809b037a108c47588c11132053441e855d11b6028423e87f7037e19a4182864b0aa2194418081970b86220c32088b111ce11240a884330c221cd4372874d0d3a177408886a5114905362ae88db01421fdc0df82d10cd20c1432585c30386229408a814f0c820ba417b831911621bac0a68712829f157446d847d08921194473814f06921a7c34187310db210c415983cd04fa1e1a0e1c7f7051216bc35041bd812e07e404f809b0aa2194421188eb118223bc2ac855d0cd20b440df87f711b611f40de819711620bb418c86e7060e17742ed88a511c604b435241bd88fa23040df82d10cd223bc44c864b0aa220f417883190dd21bac37386d90d8606f445281150bba0acc389830704fa052c0a788b111ce0b9c126807b07be111a0dec0a10c96154432882890d4a0aec08881a103e21c4c12b814d04820b9c458419782ae0bd40e14097929e027c04b81bd032e0bf636e878e837b1b1c4624197884617ea04bc1f90136025c47887ab0fda23b42ae88df07560c7c18d81cb05d221040cb82fd116a23d47a68698812f07e404f809b0aa2194404b88eb0f4e22643f4855d037a0c2c3fb88db08fa0c7c18d8199039620f40cb82fd116223bc0a6865d0c1e1a9445281150bba1f4a04bce130846025a0cbc2f30386065c18e41c38c960b8c14687f6812f199c23b81f9013e026c3f5878f0fb61f242ae81c3012e1fdc3f183ab0e060f741a3873908b212221a3c30b0aa219443878f4f068e0ca433f8111083507e60fc809f13c107e64a781f88a8f148c2a345858baa201a2b3c87304d222622b2c5230a9107e60fc85638ca20bee2e7860683f307e404f8e5512a507e604f89c112a6201417d41d18aca16120dac28d05c5027e2af88d1013e158c2b3809b0ca21b4c256409f83a2026c04f81d7036a123c757846b0abe158c2a485691dfe235429e88b910760bc422e81f908be324c7018163060507e6464865f107506d64a7809f83a2157c2b4879d013e07e450c409f8f3a271c332809b0ace158c25681d1013e157c32884211d5e15243b285c5036a1da440381150f5a1e8c3cf87a50f2a06fc2d782f104fa0c647d082b28f4714f413b81bd117a20e42d7808508ba0a343c188ac8f3b39540e843478c9615440c9814b029e0e243f3834707c6111a3b2c1fb0f4516be325865107ba17142d741d1919e1d942af85690f3a074405287e1039e1f92417c1fb047920a608481448f470a2415d479d8ece158c2b3856901361944256879987ba04ae20b841302560d023cbc8b90586228a3b4c9d1115116b62d684ac8ecb1d9446788050fc21d9e20f88ca8ecb15a404f85670ca20c7c0cc819b063610641a0801303fa3dfa3b1c2fd06351a9614482bc813f157c468809f129e1a9232fc8d50cbe2332352c8051caa1d8c32886a50da716fc30346a58abe1a94369476381363bfa352c55f0d4a108c3b146a58d4a1faa369c6d311d51d8e50988f08ec320a41168f808d8f1eac135889c8d371d8444b45fb8d8e1e9a04dc69b0136157c2fd873e8d37026c34d886e8ec309ac3d04745899a180a2fdc94f0bf51d06112821118d50e8e46783a311911cfe45c873d84ca225a39dc7e10846233a377c2310436088c6a046ed88d23d0236ec7db04d61f7a363c8c104d622622fdc09b0bf61a6e2858a208d33108c47a883710811a5e042883a84cf099c34b879f04ca1e6234bc79704cf1d9c1388267112917ee04d886f0f42157c1338896813717ec04d831b05fa152a221c197088519b60e4867a8cc311bc2a545fb91a217ec04f46318cda3aec37745fb81361344262823e8ba7233c3f0842311a517364a987a90af717ec46141918322270c4618265113515ae4f088d087931f7c3ed826d0fd50bbe4f4812e84770eec78041ed9cd205d66ed8cd7199a0d9c667409b91a207b411d80b302ea083c04d81dd094612bc250894f047e08dc26384c90a1a08bc45c82ef04da225c2b483c918fe32241c08367185a3afc64043c98042078c357868b0dee01740218dd9104e37a21c5c26d113107b611d81750136077406281ed0716253c11f82370992143425188b905de09b46f98ddd112e15a41b38ebf1bd50e2e46783a9119215a40538897019209b41c543ad89c20cda1c5c1d511710b2e0108a090086) (q (ReplayFast.packedGroup 6 0x23c1d088390f9a09ac2d0859d072a1fa428c8416872b023c13585a10f9a11d41d0883d072a1faa135c08f0bae0e843e6826b08ea074441a88070c3612b41a786b7035e0e5c32d44458c3612b41a78444907f3e7c01580d31ddd1f3641c818a8b3f167c2d087cc872f19242058396876f13341db483d8e7216842ce81ab082d023e047883984d60e84208483589520ce4403441188be12321f1c15d0031023e23e8477125209ac0478475074210440c583e303a2201c20583390c3612b41a786b7035e196a403c1d107320e741a781a90ef212b2208c47b08ee10444964519834206a428c8446882309ac1d087eb0822194432583951f2e105a208c3a10fd60ce4135808f0c360e843f58807082211d40d5865a900f0e843f5833904d6023c20b86490bd60e5c35b834f09590e5e0d18397088d1fae20a8413035219441ce426b8fd2201c1d0814908f23c043f5847d08f2249c48d87b50aba1adc33d826b1d6224023f5c7eb126d201e1d0819b1cd51fae1d987b48fd311e423b89348f53068c223444187b61194220471987d62f3a30dc61b0c3e12b238bcabb06611c5625f87ea8e2713942f584ac8dbf148421245719d5a0ffa290c80708611406358872e876f149c25641e188fa11e403585210699062e23d847711c5023e04784af0dbe135c0c587130ae207842b885f912f211f423b80bb04620edc38b85008e27133c26b84af0fd22a722bbcc0107d6296a0c5c6df0992062c50284c9099e0dec60d418b8dbe135c2648a97099e306c251808f0aee05941bb836118122f647e68183030a2ff452b8b770c56062a2bbc6df006a135c2648a97099e306c047847d08ee15dc389808d01660edc38c86b10e6e295c1bb83f518111c4e039836117b11b7e251808f08fa11dc36f88350f522e8c1bd836113ca2e2c7e68b9308621c7438d87150ed61c4c2bb83b68f53134453b84c5173a12bc41c847d08ee15e411287a9076d20e62688a77098a2e7425783b303c308940f086a90ce617e428047a98f520782389c0b309463f345c98713012120de23d847714c520d636f8835173a13145d18377172d1eb601887ac906b1b7c5cb808f06ee2e8c2688a77095e1fa623d84770bf2109439587590af2089428047578c861f8a36fc08f0fd21d5c36f837106e6303a36fc4af09a20dc4548802f08f611dc2fc86df06451d5e1ba8835011e12bc3ab87eb00460dcc4bc84d113691d5e41a883709461d5c2688a8d1f9a0d7454147578892128c1b9835d0ead1b7e36f8424906f27142688373141520d62578fd48fd3023c41a84c50fd20dcc4da47e986e612bc01187eb0fd120d64d7883506e2302241ac4af00461fac5fe847b08ee0fac52b83230fcb1bd439587e48fd30dc43f448339d4e0c8a3f4c37506ba1fa23f5c3231d4e10c23f4c4a30eae13145028c0917b23f345fe4757981e282c5ef8fcd18011c4e0c286a116b910c62ca847908f60f42047c75714be11e423d87e9175200b41ba837106e60d745088c15184e2f8c2938ebf00e63f3460380d507a619dc37a832309862a8c79780330862023c38980928fd31d5c52f89bb1062301c3f58e730fd22842418c47b08ee04dc21387d1100f1c6c39347eb8946133c613837b06ee0d845088c151f9a2f8a3f4c37907ce30523f3c72b0e011f9609b84268fc711f423d8fce8fa71cac21347d188f211ec06a83d28f63066420a47ab80860cc23abc7b114221eac5d487570f560fd45d447b18f562ea41bc83f518291d5e60a83770ffa309a38bc7170ead1eb60c08f348f570dd41b8835d142230547e58be28f531c5c35547a5898622da3d1c7050c631ac450441c5838a18c23cfc3110bd2196a07bc55f01ed19ee03d8a0e881b103433d479d877a0294737878780a61e1a3cdc3010c891e562848503095912462ae849103360e723c7ce3f04191e1e27983408ef317bc20c477785c23dba3a4c55f1cde1d2412f4769894e128c28a476589823e92054c0130152082c73745a58b52169432d474d945639a40548e5c8e9302a4127474189d2082a39cc59f0b3a196a39ac4c50a2117962f285e30959180e2f386028e630ee42ae858a8e270ef405389688e1f103402883428ad3179c20c44ef89de196a100c8090a2105563878516820304641318569040103e608080f9062621fc0d981551dc51c3e11b84e90a211c0e254811c8ddf12843d846ed8686013435b46e38a5e0d4a36ec6490c051b4e282850b1d8505060a0844c81ef143c2c54059816e1a1c02c40f181ee000c07846cd89ce144a1c4c2230d390bbe0218573096208c4177419383260e22361c831106a09b441945c581aa034c6ce45c38b8a170a352c01f0645062e260818a8d4312e44d646678afe199a27bc61909ed1a7e01188268d3b12f447b469b8c2e1bb215fc5f3057d0f3e23e83ce855f0354157469987261d22271c57d09c51a0e0eb84908cd713142a441ef89a207ba32fc0a50181085e10b865f045608546c644ed89da081a2e2c5c504ca09cc48245c38b862212244c66b12ea1222168c86d0fa20b4443b467f824a3aa2334ce6d1455085e6348c5f042e32a2333c4cf0ac919960238cee8cbf35ec10f8d3e8cbb1bbc3a089628c23008402d8ea103cd183e2cb85b88bbb001c48544e389c6176e26285128b8b248413488fe8b87223c136887a8b5f) (ReplayFast.packedGroup 6 0x17e41ea871d0e3619cc195406180c20f9c6a680ef18a5020e064806107ce002c00787370d4e1ab4354871b0ea219cc199851901aa165404180cd065a0f5228cce4d1b810cce25c860c819b12e42ca853b147d032603083e707e6370c0778c7c80c3002c007838300c2371c269832680c30e0c63d838300861fec6a781370665002e1bd836f0706032425380cd00160f9c1f68db11b72371c09b80611b4e010c19987fb1a9d0cce25c861080c3146472f400b819a0ccc00583831b7e04dc1f98dc309721fec0308d4c8017033406484a3094e0dbc1c1800b064e0034077865906820e346d883f31b6903be09b80d5004a010c20486c709360cd407787048cb3369c1f98daa8017033409b80d5019200941b78595127219643fd800a8d8f04dc06a8025008610241ea80ef0e49002e6a48d470a66350c033800a8cb3128c25387fb064e352428cc00d070b0e341a04333819a0dec6db80d5026e24e43fd8d4a8017010c204800b0e4a0f52066c3830192128c63d83e707e631e401c832681930e0c06480cd18f60f9c63c40cd8ff6032406683e707060dbc1f98dc3097204dc0308518819b0e0c1b7837b019219640668db11b7e0d641ab83df070a0e341998da68c231cdc30886af010a1a4c0784333808604dc01284ad09b20ccc38286950d1a016c04280f081930dec1b7838301aa03246d88db906b20d5c2168385071a31ec6d383e1808610241f043d793320f5a064c3f301aa03341bd87fb064e00e40648d4b026e24e2064c3f30ff6033419380390d8e0dbc36489931b6a03246d546c99a9203246a346c781aa0dbc02186c901061b1c6a446c9808636d4363c35906ae1024216838507c31c5c1e940cd86f60dbc1c184d309920c940668019007e0f846da8dbd1b961b241ac835712fe370c21683851b56035420489bc87c30c940668019007e132426b837b06de0e0c1f086590a321cdc35386710d8e0f9c6d88dc51f861932363c4c91b5e37041ab897f070a1d546d2464d9b6225fc6d345198d8e35321f0c325019a006401f84c909a6135c076837b06de0f340418d491a960d641ab897f085a0e1428c408381aa009439b893f01061a9a066c4c909a6135c25784a1004a0dbc1c183e1019a36bc6a48db302bb36d4093c5950bf21d92066c015019a03b41ac8357085a05741c28127068614643ae8dc31b9626946d545199aa2351c6a6851909b61024326871c8ebb1cdc35386ad0d521c6c3a8867307ae37046d2860d8bf2136c30643e187ce0f841ac8db08d9336d44128dc68d8f353c4128d4881df1a5434680ef010a016a32ccdb91b5a20946db464d8dfa0cba306ca150b7511560fd826282f311540bc42cb84560b2a2efc2550485175e12a89ca8b97120c7b045c985e60c6a2dfc5a70521167625285448af306a420a45638b2a03547db450d860213b60e48188878f035448c849714e10dd6061821b12ed06d630e81b486e713b4783858a86c71724305435d8bd218221adc37906ee339a1a5c52706b10c56283850d0959018e1b98062817702ec2b142c989420d0a0d8c4a71ef506be2f482bc827f1fdc2c3409f81862c9410c813f17420c4c0d786c9013e219a0d7c30f1e0a3ec45c4836f13c5027e09f8b250362027c06181af06220c4c44882b105862c243ed81a500fe3d2a04fc65906260c344a9809f0b5625220d8c0c3061e0c44189830d112a228436482b10496092458484ab0f5d027e18883130d8e0b1404f413f827e3d544c08ae0827f0c441898b5b1eaa1b24448830d112a030c4c6821b10ce07c40d5819d164a08dc161829f027e1f6a064c38d06ad02ee18a82c880c70c843bd837506e233ea024c9a906b62a4c1ae816b003e1efc2df844d018e018c1d086570362067c24084850b1603242bc823101761ef402e87c30d0a1a34337875d069601242eb8bd486bb0f1c5cc806306ea0d745004141806e3b3a031cbed06c62e641ad8a930b3a05ac016844d096a0c8c37886f50ea2018c0a085ca80c70d8c5cc86570362120424281f10bbe018c1aa8bd506d20d9c0358a011822183457a45df86c62e641ad8a930b3a05ac01685bf0cde20340238bb88b97305c5a385cb126116761b18b990b3a2f542ef8a010ab60e04608459d968e193452985bf0b3a26a43df822d026a27ba326c35b15260d8c5cc864d054a0a7c32087eb100f160c2a5459d86c62e6401189a886c70d6c3fd8a9285df02dc177435b8b3a0d8c1ad8b990bbe2f5423f84850ffa30441b083c117d916761b1835b173200d42ce835b17320f1e796836286b70d8c1e3835b090212141ae8ec917da2f542c187eb86ce30421adc3c70ada26a4261844d06b6031c4898a08878f26a43df84c3005e0d8c23f848506ba2fb41e380b304463a921aec481090a0d747648bd48f9b128c74145d78ab630421b1ca01036211fc0cf84850182175c5ea836307862fb23dfc483090a0104021881c8baf1204242855b06a60d5460884a3001e0e041938b98885f13042178a3e8b7f035406985be8b97165c2ca85bf96321efc5fc459d8cae39942c345199a02354c6a6847581aa0f5e2ca83d682bb0574075441182b20734231818887c7179c20943978b9616fc25643958fee162a171c4e70679023e047847d08f2249c1d0841105c505860b083e285c711dc23e808f125109ae14d82e2811f))))) (q (q (q (ReplayFast.packedGroup 6 0x27ca35dc4a30902121476483551d061aec5d2838313cd1aee1be837f14191ad628786a98c1608fc15281448d0711843414697872e181a135c2a104d519e622b81c4835f102409b80d5084e1c9c338871b157d032e2cb84b90c56147c2dc876b0d72032c0d745538bce181a276c3db08290f7e028872285f317041ef83fa8387055c17c84ec8003000400380f280df00c403781c2832711442a981928ce7117c24781991ee1199627484c71cea1ce429884ac89df007c4b544eb89d613ba206c40d1501018e1d080628cb300bc3d243878bd60e1a1bac97b06e919360138e7c8c97047c754449187721242047c08f149118960478b8e8c23023c4cf460d811e2fba2efc08f17d517160478b388b67023c5764573811e2a222a2c08f13e914ee0478bf08a67023c5e54523811e2f9a254c08f17e90e1e254879885870b0c1c34519811e2daa28bc1cd08da061a27dc02d01aa1bcc19144f98c3a18843ca44df89c2199226ec7450a990f1e0b683c6896313142a244898c96190222ac6490c81114e04b80d6874b029422a41938e221b941d2834903263cf2141c59b050510ee1e083cb0753029c1cf41bb83760ea42a984888017002c664428381b60b5c14186cf1de90f6623d847907b110b611a820a879f3a4c19143918c92181a1abc5d50c890cce0918414865b15741cc432b8162396a0c4c4a10952140c09f415382a603f40c442ef94520ab215cc96713ad0a1e1c68a2a84f710dc31242638c661512126c5230a4a196a122ceff095a14a472e42298bd23e220e3c5230a523ce207cc1c701f2050a10ec2a10c1508662398435080101d6294807483ef0a1c74341f5880e0f520f9c0970b150756036809282d316841db40d182d2034407a41318ca2162a067c131019e08a20d7c2d70e96091203ac93d049601d4131415d89863a12093c637057504762f3860881af029413140c98bce105a060c52908a501ee1cb860280ef048450340658ffe03c202bc0970b0d011e43787a100ae1f8201ec6970f41002e005838106de366403b807b1b1e00f463b80471b0a0104032407780160e040238d8506de366401e837b1b36364c03b8d8f0a6639a41c880d680ef08742b984dd0962177c12a86bb0d6a19cc36281f509f60b1413d4065843a177c12a86bb0d6a07da023c03d06de0e040058d9906f6366c0778d97008e31da02ac4db1225011e00e82ee807b002c1c0836f1b320dec6cd80471b0a03bc6cb83831b3e3684032803d09d2342c0648055002601ec10480971cb901561c0800b1b42019468580471b0a0dbc6cc837b1b3603bc6cb80c90706367c01e807f00ee013c02a80c103aa073c08e8d93035e1fe208ec7690a2e0ef41ab40778702002c6d080651a16011c6c2836f1b320dec6cd80ef1b2e03241c18d9f007a13a403f82090416033421a8077130a03040928f0f091606bc11740c9804a083c11a8c771a8a364c02180c881df0e343c3405580160e040238d8500ca342c0128da1007e31dc02a820f046a35146c980c9826a016202ac05500160e040238d8500a6365c1b78d990706367c6d0806509d2342c10380cd086a03246ce40eb8a121792066c67b1d620d5202ac00b0702011c6c28053009e0dbc6cc83831b3e0dec6cd8da100ca00f402a807706b206bc3b440778702002c1b78d990706367c1bd8d9b1b4201940238d85007a342c04f8b0d086a367403b838d1b2e03260778c7680ef10f421d84e91cd207e41e18e5d09161e3c32d82b9036500f603f81a30352012c03b8391016a10d40758019007a117c1e1403d809613a40528209046a00f2023c00b07020194685802506f6366c1c18d9f06de36640668077072202d41ab8e69086a129c6c785c5023a019c6cb8047019103361c0800b03e2049c0668d8f06de3664299807b01af398412640cd8702002c06680d71b2d04ee3e98700824f0e0400580cd1b2e0dbc6cc8e691b1e035e2ef82550d761ad40f982191b250336005838100ca342c0128da106f6366c1c18d9f06de36647eb838d1502363c01f801300ce0d5421a85c5019319e435f85de816b01dc1c8835480cb0e0400580651b41020e21d86e280cb0e040058c770702002c1c18d9f07d636741fb8da30b2a0dec6cd836f1b3201946cb8fd7071a139c6c78a810f0e0cf40098d85080e0d5421683d10e4a1b042ef406587060e040058d9f07d60fdc6d18d9d065210240848d93027a17f440883e3102d002e1c180b501920e0c00580b5019a1fec0418a231a2a34041f983e71a2e344c2ca822300c9033661c80c99d5a0fd42648dc4816b020c0058383016a12c468a83f307ce345c0648d12816b12c41fc83f507de371c0648dbe80cb1024021802706f60dbc34e86a70d5e19c438d80650d160cd419883d51366017426f80d7027602d41e740c98812136c2fc85950192001c19a87010ce21bf43a887530e8e13e42d9408380160dec1b78383010603340308db907ea3442066cd0d07ea369a041cdb107ea343a030c97f071a0c9c006800f15960d02005c37b06de002c007806101060c9c2648da91b7625fc6d9408387060dbc1bd800b001e018404180250ff60c9c26980cd02ba25fc6de81271a95057632c81271a8d0336012815d1a91020e193808307ce36946db897f1b5d020e3268db880c3020c3fd80608193165426d84b90812) (q (ReplayFast.packedGroup 6 0x81479b855f014a3d2c765806d00661972102c2070ede081232ec0a9012511462848089039e083c32e845105a70efc16945098112083c24085090a0601dc75445098112083c3b0809b09f33cbc27c44dd9d9a3b3c09284dc84230844111822118cd13e609281ef09bb00dc787429185560bdc14844a5883a1b1432485ca890302244028f130e7d071e03c83548113071c3a24087810e022400c44518b1a3cbc06242f185e21f7a0e3c097038e17a418884dd09021294281850908a1137625281c709f2199437983bf0e7a1e1c26e473d8de6071c1df82bf08fd1bce0e384a509f2161604b858889f314242f483110de512960e38585038e129404d44dd904211fa252c5e9062213720e3c1c7129e22e21b9c47f0bce3e220e3cf9b0ba6071c1df847f05d7179c17d41c7841e0bac1b98f370abe3a7c0e38f2b1c9213e43b242eb9e261cf2054c4a1094602a450384a5049d09fe175827e8207040c0a2410b81fa042c00c42f18fde0bc43e4479591aa0bc441d4767899e15341938617001e0d2a166c8b9059a1f823a2cf9b0ba51566324855888ff1f843b388ce85a73b1420e42cf859e231416687ec859f0b3c16987de8897030c23f4395894e12ac2fa844a826304c43a2839489bb093426e44f98bca13e2365c0210d95039621780e508011e3e3c7896e85bb0c3c16e844f05551e3e1b78dfe8edf128440147699baa332c1c08dcc84971e1c410424984961f3412444e589ca17d23a3c4d71ce517b62a085431d8617b2391c7470e451d96127874909d202a23aecead02891c4e29a84ac8da308dc083c4e90b45028608380a0850b0a14181425b84b608da30ec6510c0d156629a87128aa303fc00c42e78c3a0b9a201c75d08590626074840282bf0a4c173815f02b6154204dc1890b0e026c2ac86d08ebb13ac1a185eb1e311d6e0e481868eab02fc05e81b28bdb17b4216474b8626097c72e804b0e95082e025820a80cb00b403245858bd216123a5c47f0415172e2e585ef09591d1e659813918551ce601989648e670a7c2024723996630b2159c2b31a6917c665a8cb906ce32da1a0c4eb068117b62f885ed095914be297842c80eb01d412f47178a5212b20d6c1ad05551c4666a85f919b11bce126854c85cb0b942ff85fd1c0d1b96760854c8da30e5c302c5e50c09188609b8c8885cb375c2fc8dd2836b0b9431081b48d9f13447cc42b783e2030c27b82b7049a12b2364c247036b07ac0da417b82fe05ec0d9408b80e21e04038808b02fa013c2424111899a0442228c5e508a11826304860b099a1792363c6d11f3d1b167b1841c8d7f130444946bb8a9e1052359c7e708491a16395842486ef0e5c1bb441f9112222c20f87d68d030c5c48644f9861e13e4216441d91a6232c20e88ce8cdf07ac2a64665877a39c2091c311024206ca07cc12301f1196e0e780a50365187e1a7861f0f520e7a112c223044a32b232bc1d31f29194e027804b036518e6115815c897f12fc793460f817e12121efc3df027a04dc68143df98aa04e461a404980920f7a2ebc0490cc913ae02484ea849b012412640f9809203e22dfc0490b7d080602482008b4b01242d245a780921ce22d1c0490f1d156e024879e8a1b012440444fd8092218a27bc0490b4d129602487c4890b012475b40e580920392241c0491ebd022e024808a890301243b7447f80923c32228c0491db1113e0248e74889b0124740444b80923aca217c0491ccd10b6024865a836701240d943798092169444f43778bca181a0e2c04907be0d020d6c2dd050a168a0cfc5fd0fa9050e17881c480d7088c0ae40498ca601ac024860706ed01ae0d6819f028d01260cf81ad00d601241fb814308fe120c2e7822e836b06d4256437788fe120c11743718042089c217435f89d210b20d3c4e90a2505ae0138764827f130430740d9895612942a4406b827e01ac23f848501b20d7c1b28a0302d604fc06c806b08fe12141e0836d06be112a0b5c13f00d611fc24283c106ed04fe24084850ab61aec1a940d980d611fc24280d9171a0dc44ea40d980d611fc24283c106ee2f343fe837913e5031e267854880d7195c0b5858702d6195c2c5806b090a120409f835308fe031c3408b8c818f01ac2428481027e0d4c0b5844d018e15b423f84b5078602cc4ce8023046213f43ad868b00ba010402180d882d701ac2428481027e0d4c0b58f2d0d8a2e345f083710b062f320b5c6bf13e6160c1bc8bcc80d71214240813f06a60d7c1b6836b06ca01ac0b585830d7e3cb45d2416b8cae11442c4406b86ca0db41af813f0892195c2c3844d08fe121435989e717220f0c4c885d714f205ac22784d1006608c405981a70a9a1d8c31c8ae509ee01ac286801f090612143e3833f170e010c02e85570d0a2d7c337829301a62c3231cc0c100e2070c04945d7932208c405980c70ada12dc01085d715ca3dcc3ce8b87008618e22ebc0210e660b2c35385d701b11ace23f84850ffa1a044fb44519722112e3fe89f6827f04fc25384ab1e3211442408457089624ea228c13f094e12ac78c8450835f010c0d7445188fe120449a845112811a0634083c28baf1acc2eb413f8d761afc09f86c517c20d945d246c586fa0dac5c643778d8a0ddc1b58bcc8d8b2f841af8bf2827f128c2558f2d027d1afe35f8a0d06da2f8235fc38306d6) (ReplayFast.packedGroup 6 0x23041c588ea85cb33dc70d83691c510b262228ed2858b0b24193428b91a20ebc4674017802e0a2c49e42c391a6228c45c82c30fc10a6605085d2839f10140bd854f0589051e3f988c68243028403783c88143040c0e780a10356051a050c67f039e051c05181450062048477980a10b86025c0ea40a18cfe028c0a281cf0c96028414c806f046a0a7c43c8f1d0ad50a660518ef3028a08fc14c829f054a3c74305853105ca234a2f8c4eb0685140e03785028b871b4411f405380a600622abc0ad0be114c62ab8f0b09450ed65d885308313062415441c7887a071a101c20306de383a131c64904c50e7e25983b484cb099422c85c2837b034c0de425f887e0d52105cee50416097a057c0af073d17b6169820c80bf1a2c003805e8b0b0c442f6427b8a4a09ea252c4a50ba510362068fa88ab319442ac41b58d9206d20d4c75109e101f60d081a900f90ece09c813d18890eae1d583af0f710eae3d383b311d50b9e76183aa81c7038c35d42798f1209740d182e682c3009c13c415f82c2057a080ca1b01633ac42c240ad820202b4058833e851f1e2414786028b0b16143c384a1145d183e34a80f0840318cc100460390fe0972162c0e5058917c6758867b065502be057820c8ba3112c37784cd076e151c1cf45a9823239ec50d45859d621e1c3c4870304b9158643f8e5c873b3e8c27840ab873a02ac1a544e38bf213c2223c66905b10d76175841684f718d42d4827a80fb01f42a7430b8c92194410242eb8c92194432a820484070da41c08e2e82bf186c2234047808e0c2a07dc049036607140558018808f028c023815f100a01bc0f482eb01f6080c0a64047846e011a175c14502bd0b8e19e833f094e245a0afc30b02be011c28782eb1caa10ca0afc15f0b060bac03782e301721e82171c58300de3d0c04842cf85c60d0c00980af06961ada0afc35d02bd0846369863c82bf161417583b909c601bc0518505046e15840af80bb057e137a0afc21102ea117c236846b1cd20d5437181c70026057c0da8557059d1586175811f80de047a271ce5505d5120e3cb87e086bb143c051430b847a028a108c21106160dfc1c08df68617335c1be8cd282bf057c18142eb814608f428785d2859f0b3c0198768859f0c2c4ed876885230a4415642cd8b82174425642c788d60d5a108cde31bbe0e0c66640e1854e038415640a98152107a101c55f1ed5074e37682e282470b1c0f140cd8c6e152a023c0cd008e1142051c123008f0334108806f008e028c1ae87dd1df618242948e550e96099a051c04700de084406684e30b063954735819b014639741334047819a0b34023814503a600dc0f7404784223954166806f019a0b3c023809704ce162c75783b901221d346168c8106d2080c63f42cd842201bc06684c50b0621f472a8e6b03361582101cee903a71d8443740cd819a048e091821082830f6c2058508819b033402b411f9d5e0242066c11f1dd21324066851309d2120a066c11f09921d74108806f023e13247748e55008e3cb475683271d5e003c06682cf0ff208a42e78284819b39546448c2d04ce0e0c1b78c851902117c066411f8422047c091ce550405047e10882cd1de6051417581d3028e048c0a0811f0e82120e054886e859b08442c283b900de395402382cd18fe32241c0836706fa30b46408c8509060242166c2cd10dd14b664181371a39120e2318ec888ff221c2418f04872f14b41cb43dd80de0f0a175c19b1d19028e29480a2842320a423f82eb0ba502a6054821113d902e605c83dc8b97143425645c78722156a2ddc06f012114c6011805a8a5b14b4298844e8b6b1bd42a8c5f90d0913c62dd84970b69114e087855086f7046473d8e47082610542788a0686b7132436640638ef6018c1ad8e1f06f6338a0c8c06f08a606422cec06f0a9515864ae8e6f04cd14be0ac84670eb50ace2f882b306de0e046954263899a0934131450986a609a6295852e83f307e41344503812e3ce40c844f9862217a412644df91961f8421088d289bb15a423f44a38f2a22e2139c19b073d09a6731842c84cb099413482730d8512067588f05065511ce25384a30a250a1615682850555076e17a81da84cb09944264451898a144c253866a84cb1b0c132884484d31b0c1348842889712ac2ce43e5880a100422f83e488731f3c347408b8fea022a1e3c0bd0c1d01661118058877f149c3b342f988ca0be21dec5610c3d0b4e0f8844a80b3008402c42d180560f1a167c2cf05a10b16200840508ce0f92125cd5d02ba3772104c47308721002051c503014506f62cb84de814703ac34b409b98fe0e04644407b8fee1c4a03bc8d311720b14451406f80de073c03b82d3037a01ba03bc06f0d6a01ea037c7451f3601bc04d80a300ee1d12098c24b057d01de03780770137143c43740778136082409883bd0f0e20041df8076826316342d8813084130824287807a841308f403d42058b9610b2051c47f0b8e180a044c69b11cd01ee037886e80ef11fc2b485e700f606ac126406f841e02240e7820509ba0dd424084e90146396403b806f12bd01de03b81cf0ca6196c10440a98422315410d8d3c814708142848089039e083c3a08f07001a004c0518f371e96024c054887c840b02240e7820f08a21d8427c82051f26048472c8299057908161078089039e))) (q (ReplayFast.packedGroup 6 0x182c0a285fd0fd905ae0b2809082430d9c1b78ce506c2385464b80a1012638040908e1304a23782090c097006607540b58ee1024105ae0cf8c96812700cc0c288ab012602fc05e8071192e025c72e829f1a5a05ac0cfc1351bc105ae18f812081e703cc3fd8c6081e70fd406f80f30ff6341a079c36f02d6067c25084af09ae03cc6b983f31b020f9c6bc859501aa2a541018259080e0c1a12cc035058a0cf4028804d02f61dfc05083ae84070f9c6bc83f31b02007c2fb825881e7067c26b80f307ce35e20cfc36f1ce605aa079c0d5003e04dc204843901e505ae3fd8cc281bf14dc06f8ceb04060b9c06f8ceb070638ac29b820307e633ac6f68e310bfa0f9c0b585951c4d037e0cf809105f2383c1be8e2b01be34cc25d816505790c2e09b84fa857b0194650419f99420be4707837d1c56037c69980b3026e0af206fc3eb1c4e0fdc71885951942008c0cf8dec81bb037c06e8a2485f30be469987fb1aea0fbc71383f51c560fe47188ca10c520dc46f642f985f20b9a184c60f0e5d0be617c816506123e7471843098e6e1abc349898b01e10be617c82e6860f0f544e6872485f3328425e813701220bde05982230d96001c363416788ea059c39242e78ff635d2157c6ad0ea21abc0158595055e0912170c1490c11027e04f83c685bb027c242425f8bde0c2203cc07904bd0b4e0378254859f139c16742cd85c20b72160c04908190af625d85dd07690ade0a6806f0ad5099630b830684c3162c0a4858884ab07a451a4239899e1a42119c4cb0b9508c67708502843f152c1e5846f0079084e64984448187030c62641f3925e14f4499412f896a08c44fc8e57025d06ae09e82270c3d06962c18450833b087c0ae4191871a2c52061c1451a4a02be09e87e0809f20042d8854d0e2e149c0808eb1015d012e0f880c30efe012c027817a82c7058c3fd8149047d058e0378149032211ac3b181f30786058c0a64191832201bc2a1854103a615fc32484fd0ec605320c8c5d503221ccc320419183a615fc2a18541029208e40f882d301863c6416685a5031d060677282610c2a083204fc07f05820694109829f03020af40c8809f09a22c74173854a813f067403f82c1034a084c14f81910c9e18fc04f830d0945027e0ce80311e6a01fc16081a504260a7c04f8b7906ce2d920cec19d0302060c24741a583ba0dd4160815d013d06060c082bd032206ac32a8313061a0fac20b8fa7056d06060d2807f05820bdc109825503020af4189830d0466099212acfb101860b0404f86590d4e1ae4579825509261eb45e841a583220c2c16082bd16e201fc0d28b171826193c3208fb10a962bcc606862b05f10c2e15e8313061a0e2c1868313057a0644327864108ae11640868847109e09b443242f981860c3c189830a85ef0bdc7d8807f058206940c880c30c9e0c3c189829f0c820be45aa8b2315b62c14316830b84aa0b5c47e42f99f62030c188830d06160ac417c825516022b74316868086172c1c4a18ad885f30c4418988fb08ae23e217bcfb115e60a7c5a1894316e10b060c88fa7057a06ac0ce865506260c341f783f5082e123c15bc22f014217320c8c2a50466030c0f88313061a0642119c0c303e208da100c49b092e08cc160408988de02220a8c4cd02a2080212cc1370ac5092e29380c6848b16542db4163862615042a1857f09fa0c2c0568eb11ed2155c301848103fe058c17b847e83a705240f9418f8ae20fea0a4c4c50b06063c735819b014601bc0a4850503a612ac12241d3898a160c0c7848d0afa028c3228505057a12b42a681110839063e0518645031e028c282850f057a160c2be84c504b218f4226824b0bea074c25584a4849701bc26280a304b2063c2878583056e0cb41d382f904963ab427bc1450ba50be640285d28497083c03b824a848b09140a642b7857a131405185050c7a11341858529056e08da12cc4c501460af42be85050a4e12b42d285a704b2160c31e854d040a0be4055441d89ee18ec15340ab859e02ac16c42598a4e3ab4193854d001e0ffc2328358831f15f405185050b0a0af42c184c50c7a15342268529083a063c12c441d8be6143c20e46458ff6192a209c30b082518f629286e481d71314226850d01d6145215ec313061a01bc0a642b7816215f426284e70b520464080870f08160adc15e46158a0a08fa309c3170fbd172e11a81a68b7b010c12bc22304ad05c60b880f08b3b010c27744b789861a9202ac4b700aa224a1eec0430c3d0c56455863b0b39099e21a867a80cb04dc03241918322099a147c5bd062909e66ad83671ac5010602082150c3d048e25e812283df18f40f786150c260c5206ec0dd0ea907be36e863c83d31344262815b847e028a0a8c4c70c6615042be85a70b95044e32287770c7900ee1dc8e70802f134400b815100e9005e26880170076044c14982f7008e1b3c13c4113802e07a401d80470636257200bc4d1051e14a400b855f0a91005e268828f0a5207bc7b5815b002e044c33743c187ba0f0227ec313085a13f476181ff0e910e761ce86be870b139c1c2444388be0f6c339848f0c92110a325c235008d09660378e6b03363b940a6408b84b2022a30fc0211f1d180e056832a8b871e340a6430986721062182c309060a2422298c0910cc20f2a1e4c03503a90ebe11d822e8717) (q (ReplayFast.packedGroup 6 0x4bc5e38191013a030409988cf119a188c1a3409d803a28440248c270ffa2ea425480830ada26ec23e8583184204bc5e3819117c60d9460a831501620c6c15b408389520124613801d14220204298854b012e3ce44a682b681030b4c298401d813a2f8c0248c270952007455187fb17520dfc60a8081178e0a1c1c68013010609aa040c01d154602745f187fb1752012461384d10a4e26ec254847d121e1524610856d025d00760248c27013a2f8c4dd84a901de2c0c7eb8bc7033a2ea4267801d01020b2c4888c20833b02745f184a901de2c0c7eb8bc71376130c0e340ef813a2f8c4dd8049184e12a407784c512fe30845e387a30fc503be033809d17c626ec00e8ba90986088c4dd8049184e12a40778287071a2b540098a81033a308200ec09d17c626ec00e8049184e12a423e847b08ee39945568061001e030c5e3834b1456010c0d7825d180e10fc10984d9026e04ec4ee425d8fa2035433a41af895201845e38049184e2ab406189bb08ee0f9c0d78c06813b0124613847906d22ea455684cf0ff6030c551836d182a0f9c60387d105a21c7c5bf870914760272111c1c7178d02760f08b0280d71c1c0f04049937612a404e822317c601845d4804907022842024c4a9013a088c5f18061175201ac0248aa2844701ac5518367044502765e389bb00d62a8c12e8a11006609f425d836717c60df460a809d1e6909f612e8a1108fa11ec02183310ce21d4c5d48f2d0512308212ec06b15460e04111c7fb1751034e23e847b0f5501ae0698ba900d626ea069c9bb004212f40698a111e5a30841158e9d09523cb4610847d08f211ec33886fb0e3627e45e3806117c614741a6836b001230541e983e7180d034e4dd847d08f6088c5e3804301a60e244dd4223895201841b78be2838f00bc23e847b0446010c0f180d38c860cc2024c4a906fa305401984bb00e6027404680b3017e09745e3838d01a6071c253827f0092153c1a2425d804611f423d804306621c14346805d045a2d5a04ec321095205940c180c3013a0c2c603409b813633340ae8cba8137026c17380b704ba130c1c0827d1bcd0b9e6ab83811ac509766f18dd9097a16f2083c65f020d096e04b826081e7029406b825b04b90276079809c81bb03cc06e42d781e619b20c0c0f303010546079815081d703cc07542c581e6104a160c0f30be103ee07980fa828303cc0a042bd81e60e5a072c0f301c9098e079826283f303cc0fc426981e609a214dc0f30a1108160798204820f03cc083427f81e61d52137c0f3080509ae079834084b303cc329425181e60de20e2c0f3038901260798048849b03cc2eb423181e613aa112c0f30581085e079824c842b03cc2df420381e6169a0fac0f30b45079e079850c83ab03cc22741cf81e610ba0d9c0f30859067e07981b2821703cc0bb810b02fa01220bfc15704d505ae44b87a104de23420a3c27f028d050e22d814282670b4c04840f581e6131c0a481270c6e151c3778525089e1cd2057cc3d1a32051405740f386260c3415b40df80e60e3404683c108220d52069c38d1d7d03460198f7c819f010c270821b0b1d02760bf8073086a3f3405a84ab039d01f60198ec900e608ec046407b80fa10643bc864900f5024e06a83d680bf05b401280d30b2e0b5c04e80f480b70b4c118404d9d5a0ab2022c4bd0e4a1ac40f3404180e23a5a015c02b0d7e3eb402f86ae807f010404984bd007e0fcc1fa80c307ce38dc1f98cad026e03547d683f3044900fe0798093005612f402080df0a3a013439b86af0d5a1aac349868b0ea21d7c02284f10a7e17f401f80b3190e04dc000805a808b18ac02283e7194d011639b86af0d2604dc000868b0056016c05981d4807f024c02080f3007e1cdc3578693019e1ab43a886a70ce200ac25e853d0aea15bc2dc84f10936164c2c8819f01a205ac09b81330842326c4d789ab066a01143ec41d58e6e1abc349819f812222ac0b28c8f02f704dc078404d83ca024a01fc0f3012600d402084bd1ce612841f381d502320d0c01f8013009a01440cf8bfb194e362c0bd8137042a023405986ca83ab01041f380f3012612f40ee8e7b03ca329c09b81d5016608fc72385af1b15075609b81d500563cc20f2c4bd033f0abc39b40f3812612f402083f501e60f9c69b8c49033e39ec0f28edf0b2a1ab43a8877d1156349a0f2cc4903ba02cc11f8e470d4634220cfcc491ce6128452a803503ba04641a1833d1a12004c0268051042a05ec04680a1047e08ec20f40f380820fd4624809300820fd469880df0042010c1f38d370b2a102407986a71e61010606f836b1952010409e8df48083037c1b583671c3a067c1fc8e39012612f40208e2500863e446fa4041808236341fc8e3903ba13cc1f78e3503ca165401081e30c3e1a9c003803f0e3607d41a141e5841e0dec10b419f81be0dac69c819f01be0dac69c80df06d6024c1b78cf91952088c25e82f7005607940eac6af0d2605ae0b580f0833f04e46fa409381be0d9c1b580931c3a1fec6bd41218bfa20b2079c6710e360cc41a483d08127037c1b7836106ce03cc6b68ce51c2a024c70081211a5a14e405080bf192e0c746f08317027a1f7a090c0df06ce0dbc67283611c2a024c70081210e7236440cf829b1b420a0c1f48e18833f037c1b38de101da325c09a8e231bc2) (ReplayFast.packedGroup 6 0x2e145c984310e3a1bf44c287b101822ad423d825906be2e747d7898e80cf020c1c18b9708be020c00e8025172610c439286c1018e2e2c33d8ae31f660b5405a80e907062e5c245847d08f211ec200846d08d603940338955128a217429e83b907760582033c67b15c6106c73d82151616032c14f8b5c804b020c0128383172d00960638b8b08f211dc21a88e7018e2e2c1338ae300ce020c28f8435083602d4074801d0972122c12883eb146e009403c838d07722e140448b9d01d608cc58581bd156903ae41082931dce2c9c32b8553017501e603c829b081e067a074c0c71716020c00e8a7707062e5c0758b9304ce10d45718e8b0d4e1ae47d982d5023e2c2c0748ed310420e340a0411f803a29dc04180c7171603ac5c98383172e3a2c3568751086a11f423c8477027e14f408f895b12963abc1dd886102c302143e1411f886a065a075c027008b011421840c786de020a060c47d08f60bf2041c039010626d2044c47b08ee17e435987e2810700e40418ba301122f0400e847d08f611dc02183310e021cac21284270bf204dc60d892314b5022601c8083174601845ef89b50072020c5d180690072007423e847908f611dc04484af0992135c60d8a9d0bf208ac21287270e561bec3ac834d093213fa044c039011230041b683e7181d022601c88311d5a296a041c0290072007423d8477104e1bd439584250bfa2d4202fc47d08f6020c380808900be2ef2044c47b08ee17e43f184250a422eca041c47b08ee19dc3958431084a17e45fe406b95220f9c546405f8662010c4d7403980d600e4041805f01120da41b289fe811327941b68b9680bf020c01c806b00be031c2a2405f83d201ac02f80390106007423e847901820fac04489e5172601a4218871f0e120d3428d81ae8113020c01c805f00d603041f58369011227ea060ca3706d226fa04ec57f0ac9022600e8083086219dc37a869f12d901ae075801d010627c401c8b8b00be290c1bf8bd300521c5438c405f807203ac041801d013a047c012805f171611ec23b80c080bf007404180eb0072047c1b4806902c211f423c805f0d5a1c2c1a6851b00d5017e0b0811f013a01a423e84790ea2017c386821280bf0da4358805f0a5201ae3268a7709a206ba02fc6c106d20db45cb847700be3a440378197131e02dc22f87a680bf2b8c1b68b9708f219dc23a8b93004a2d74035816d00be29dc41d8b0b1dea134404482d50a96153413d80e9032e085c1a385f30315047e04e816113ca27c408f86ad0e1607844e78529035e1cdc26889c4823f00b408f89eb08f211ec23b867708ea27ec0bd857f032e0d944ff8437036608c4205819d067905ee3a8854b0c4e138a04ec16108f611dc04e89f1140a13142c1890f146a06c44e785f703c2276438581390e5610a204ec17b17162f642c1890f03620dfc2fb8bd316663a4404e8b6682f70da40348b9d0b0611f423c8807121e189c28d81b1069a17dc0d4870a82c3151429980c786d2189201cc0eb0106007423c803902c205ec06385330c1a0db42ef83e70ff6148c0a4857305a23a4428c40c7803a020c01c80eb02c205ec0768e650ff600440638a970b06243c40381b101b206961148290818f1cdc267847d08f21a9c37d80c70b062f640d780690a360d32063c6ad0ea21a9c37d84cf018e152c51a862709e217dc0d88bd903c22be20bdc545140a1fec2c1890f100e06944e281b10c4e083c2fb839c82c3058455689be82c3133c23e84790ff63ab40478a571486285c48781a500d2130428d820f069a0584386403981d6020c00e847b08ee2ab401c8a43137e0db452883e7149a17e436f4039803a020c07581d31cca003c00687fb099e199c01c81c7044205ec541836d152108864cd836d134d05ee50486af0d2608845e9816f02f5088623c86a70d5a1d4437d847d00d2084e1a6849d0aa9071e23e89f1138a25b450486a70ce21bec4fc81e113d6273c2948a35049e153430c826e8073007404180eb0ff6399425983e7007227144fd81c712d900e6267801d08f200e4015847504261c943188a82805712cc546822b026e00aa109c47908ea1c9438f86950d621c2442c8a0903c229cc51d8a6883a712cc2a285330c220db42ef83f507ce1fec04785230ae6071e1578a0881d7007423d84770a4e071c0e98625099e092c11c83bf0ff60c9c30881630ae6003400780eb069628ac30684650aba08ac1378205092222320e9c1d30c1a084c37a87750c21084e23d84770aa1074e29381490cd5071e29381e9035f025c23e847b08ee15242a681970c2e081446b819d8772238a0cbc47d08f211dc46c81918772239a01cc039134504ce2a285df06fe1892097c22111ed047e41380ef9d261f8a060c5b5104d027623d847702da04e4184842880d72b8c5c5806b1cf9020e041804908ee02742a580c10a4e2c544838ebd0a92134475880ef0d06233a077c3bb047e159c47540c1813a020c2a5819708f211ec23b88e30882239a04ec0830092152c04e8b151d620244058c2ff0b990276048808988f211dc044408383a601bc0248477023e0f0475880911c2617ea024c2d308ee012404188eb0f4e09dc099854b05fe2302041c6610265012604b847d08ee232446783b904c1007623e847908ee12a40248c271376007450887fd1752020c2b685831842)))) (q (q (ReplayFast.packedGroup 6 0x11ec23b82a5164e29dc2ff813d141214042154045803a011403ec3f91709011600e804500d30fe43124045803a011403e84c701061c14358807f174601a42c18b8b0113149c7da81270c66079c0b483b7088e0e3c101408381a6263a03fc01d008a2c9c1528a77097a04ba03ec045173a1f8c38286b100f901a600e86ff0e1211f423c8069069a0db428d8111172d01f600e8b9d143a0a9453b406b87960f14237838f040a214a022c3f9003900be3f180d3135d009600e8025137e00bc1fc89e4805f00944df801d00d600944df801d008a27ec23c84c3005e0c8c378871b0fe20a744e9406b854a2712032c2a50039011601289bf007f0fc400e40398b36036c1ec40258072279401289ff007e0df4505403f807e27c42a28527008a00fc4f8852700ca1bc438d87d113f600e44f28545006a27ac1c6828706a6004c1ed833e80cb00fc4f8802513fe00e44f2802d0a8a0df4505852719da01164878a04807f00e44f2802d003a0d9c505803f13fe03d41f48a0513f612d441987d0807f00e41b289e4807300741f689fb01aa1f4439286950f0a25b2012c02512d900d60778880804f14940ea4025803e27942a2801d08f611dc09b84270e561bd435287750976281450585830199007e1f9801d804a007c01f89bf0072282c01a8027003a27ec1f389ff06d627c403089eb005625b200ec025003e00fc4df801d08f201140b389c4808b1fec01a403f804a00e400f8a0b006a007402289fb0b2a0fd421889ff0e3618a43b5839f1246281200fc035003e0f9c01f8065003a20dc39786b1006a009c01c8a0900d601843a38a83153a0dac548406b803a20dc394876d0bf21cac3ac808900722edc5e086bd04022cb2032c01d006a007c1f3803f0112265401a801f07ce009c01c8061134e266c1b589b4807f00fc01380351e5a00e460d8a5718120dac5ec8061177a017e4d7802b88f611dc09b813b01a5007e01f80351e5a007423c805f0056295c5fe801f026e024a015c03f006a007441b87270e361d1c218802b1499017e4d1801d08621c6c3b5801d0b2a00d47968555135d00fe01f8035003a20dc39386710e3610c4032403f804e00d47968039003a306c01f806107de017a032c3ef004e00d4796803908f6268c6008bfd1f5e2ecc03083f5179e0dac5fb404587de00d601a8045131e00e40204045806a011401c8ba3003a00d45cb862900ca1dc43968b2708f611dc2fe813d0851019603584f0808b019400e8045027a0df45a2406580720074022813d16a101064d3837d136900d6013847908f611dc020807d00fe28dc01a80a1131e04dc032882307b6207a032c0a108fa11e41dd845f103100d60328091006901fe1f5807d803a01045c984310e361dac01c8ba309720914035c5fd164d019600e803900822e8c01a818516ba18ac236847908ee239c23488ee808300d400e8065008200c40c183eb1e6a266c5e780230e2901060208067804600b44b94041803a11ec23b88270dea1cac21285fd00ce0104516406792e6007423d8477097e1bd439584250bfa261a032c01d00720194011804106ce1c542bb406580720d9c4da404588f611dc370869e806b009400e89e5006a26fc4b6804188f611dc3f2869e806b009401a89c5004a01041f589fa808300bc01280391416011400e4035804a0fac4fd8025006a0a7c4ef4035803a10c438d876b004a00e43508a0a804f009c0128545007214ec00e80650c4a00d4033852308621c7c38d87090ed61a8428c8041030a16cc0f0882b0a65019e013806507ce1892032c0651fa615ca032c027004a151401c853b003a184401180650e2a148a032c61100ca00cc23c847706ce03442998073086a3f340468ec900fa14ac03780a71e72240c4ad8eb904da247a032c4b902ca060c032808e804f00e429d85df004e0df431240278bbe00e429d801d004a15143148e730992135c30685730c2217e423d84770456109439587290eb21db43c54025804a00e429d80270706177a013c025003a00e429d802707021892013c02707ce148a013c3810c4a0e0c2ef83f5011e07943fd8572804b020c1c08027004a020c1f383ef00ce0e0c5284067803a020c06380250ff6009c1f38067079a01fc03587370d4e19c40308bb708fa11ec3d589a680ff0e0c041406787062f4a013c025018e020c00e8027179e10c439286b107062f4c1fa87fb14861cdc5414027804a020c00e8061004e019c1e0835101820e0c0658bb7003a0ffc491807e819711ec23b846708ca03aa060c3c1077a0b1419286ba80cf110c01c8265010611f423d806711ad01fe0448c0880cf11ec1dc81f2804f11e423d88e100c211f423c87e9004e019c199881880cf11e403087e900fe0eec03383f5082a0ccc0d087910a2e02143e5406788f2202c4094027804e0e0c03340278ff6165421884150332123c1fa80c1142e009c3908a2c818310c439286b108fa11e439b80d514fa0f844bc406797ee0fd45268139167d0096063801d010612e423c847b08ee2e2c07480251726165421887250e3a19dc36086fd00ce0f041c68b8501822ad4065867b12a22b8c4c2851f0486127c12984d909b6081c11a8b9c8197031c5c58067003a020c01283c1071a0e0c5cb80e9087a11941c18b9708f611dc23380cb01d7256442f853d010a255c03787c08197) (q (ReplayFast.packedGroup 6 0xa8c5c98b8b15c62c2c1418b5c8013007400983f9003a0fc45c9829d16162c9c3128009003e00c406d859b00721c9436a8281056203740298ab480270024085801e8013000c03e801c800f001c01f800914ae25cc23d8145145a04f42ff8811023a205a004c973000628f4047801d08fa11e423b84c709ce0514516813d10262054407861b07260ee40ea8008800f001c526806712e600a409e8a2c8013131c00940078006007423d84770056130c00a8025098e212437886f50e361cac21280090bee02cc03780071766004e2738510800f11e423d83d3000e095a004c015005e04f42e2801d004a131c0178015027a00ac00f8031000611e423d847710921bc437a86fb0e361cac21285f700122ecc27380130a220e14540815f03210026001801f08fa11e423d83d307a2002424e834d165a2ccc2738013070900960178015027a00945a54015804a00ac0ee801500de007c0188003003a26bc3088995098e02fc05e84e7039e144c11b814f0b5201b402940158006007c00e89af0c2226542738013070a1a644cd8367136a0524021401380261e040288015006205dc0be80fa805f00ac23d84770dc22122014c47b08ee00a4213402b88f611dc0328a8d12f2008c0148427027a29ba014c47908f61c9c395871b0dea0a541e84025803a00944d1806512f22124378871b00720a744c14025896a007423d847700460c8c37a872b084e04f431c82a514dd000e0148025000600ac25a805f14ad00ae014802500ce000c1e7802e80530074152800302b5009601a8003173a263c015807f146d000e00e802500061684014853b008b0524013c0270e9e0112013c6ef004d01160a8863303a900a600e802902920112013c74f098e1cd401384ac808b131c04e8b1d0087098c0ea87348053009402180291369010e01a8ba3003a131c059806f136a008c06980430e0a1a3402e820f0436069c5674029806a2e8c06986710de21bfc384801f00522f7c0f08afd12ca1ce40188a9d096e296a014c329003e276c01880c114b5000e01280031802000c4d180d30dfe1c24382867d0292148c00f801d01022bc406781e1158601a45e74025806a000c00e80251726263c1f8802b146d009625d837d00060074012806706461bc433880d313460fa44d34025803a0fdc1f88bf68007000c0128029006a28dc015898e806b00742698e73003d00a638e86fd000600741fc8082804b000c23e847908f61f4401c83d307a2001c24d83370e021cac00f847b08ee10940128a371e5a295c2ff8a2c804b00741fc829d1615000e23e847908f600a41e983d100060092014c47d08f61c7433b86fd0dea0cbc19884950c8d00960038497079e0cc200fc0930052007c0638024803f009400f8045006a0dfc52840358112024c014801f00d602140658c09006a2edc1c682e308860b62065c01f06fe0092035c08900520074042814900d5022604480250052024c063c46d018d024e23b88ce808b011400e83f70113007c012836906fe2f4a022c089008a0212046c3ad082901160448029003a133429383f1011a01141ae82c503320e3424783c0808b11ec23b892d00de00a4012847d08f60ee477c8044811b007429382bb0baa0072044c3f70039021600f802507020dfc60740298052021400e83f7011d00a600e80290a460fa40424029804a007c014801d0fa219dc37a83810a761334042863706d214cc7da814919da1832042c01f064204ca035c4c7011101a627485830bb61cd4293828f0961011642d80850f75007e00f8045004a11f423c847b08ee01a4495892d124a0eec3d9808510a6118c0ac81cd030d01a60228069146e007c012801d08fa11e423d8477011a024c5cb816f10a2215c42a83bb07720db41c18b8b17460d3c2668fb50c2e01aa049c08d003e009404980c788fa11e422f8855124e0eec04287b4812701140348a3708f211ec23b893507b62e4c3e8871d0e52024c213408d808a01a451b847908ee023406384671269031e23c84630206204c049c139164d0236034801f004a11f423b8b97011a031c0498928818f01a45cb801f008a009423e8479039a061c0ac892701270e341b68b8a811b01a45cb801f008a009400e847d08f2024c23781cd030e068c0ac892707721744046409380d22e140228773004a007423e847908ee24d4494859f02b20b5c0c387b7039624741388093099a131c26a8ba3173a29dc3ab869c8127097c2224069803e011400e847d08f211ec23b84d300d2024c22480c7019624d4494892d0b3e056422281d1030e0ce413940cb9d5e01a2063c06908921dcc00e847908f6018406381cd030e056449583ed0829031e030806908921dcc23c847b08ee24d4276892c8127011400e83f314a200744d383ed012501a60348024818300ac5e04069803a0fcc1f68069018225cc5288a4d02e602bc0638297144d031e23e847901b60f8451e806106da290a060c16f134e024e4188bf680d311e423d847710ae214c2218854803f011401284770c4a023c034801f0bbe05bc246885680d300741f980250bbe0634180836d070614cc11c853a808b00740348025012600741fc847d08f211dc0228ba3119a233c464846107722682049c025003a0fe40228025172e02361c18ba2808b011423e8477119e23241c6839307360ee410f407f803a) (ReplayFast.packedGroup 6 0x8dc4b0820d04520a1200ec03507961324283809700221fec7568f2d0b9e0aac1c8802707ce16b400e8061024a15a200ec4c90b9e00843fd8ead003a092429a40278ff60f8c2d482368023201c01984c90b06009c19380110ff63ab40d280358ff613240aa40338b060362018c3c50c0e3ac42f485ec805f14540008510803b0aac166801d07fd00a6011855f1e460b8425382170a5213e42f38029041500b60d68302804f009c2e0844a80570bb433c402986c600a4354860b1df608fc11e81f11172235446587e1037e045c15b882f1146120c2f082b50dae1b9c0dc874310760bb40bf88ae80530c6c10e823e800b18041348004804b00947098432804b0ff4011c001014500863fd804c80370b4c79c401583ae03941f2400b8c92179c16040018a1e096c0058001029200541f381450036174c26f84350076122c05a80788037002c287825b002a052403781450ba6137c01d8e551d5e006c04882bf017605d200ac01507de011a005c0010a16002c01080151d5a011a010c6450a16143c0a485050802393411b8145001a003c2e984df007639542358eaf08be39ec09585eb05d60d541068559048e0c0c070400b8a0a096c2878097000a080c00083f30c8a142c0a4820f07ee008401d8e55091611ac757801b0016221c011400b80de024415c8175056604e441f86c701aa0b94012878f052e002a012c83b05e2051c32b8e590729008600083f70a1e13da00ec5350b59006e00a81450041000600e8e4d0036142c79686450a1e0524282820f105200ac1088001031d008e03785c280033ab403782ab0b5a146c012802303be1abc349800103be1abc34980288003321468f8cd3026e0002014c029018632ac67e81350003000402c40298bfa00a462381390fd900a62fe813d102d008e6be8c5f1abe008c3c9402580de15b4012802903be1abc349802d0706048c391845d01e100b601680f102de117466b882d0bfa33fa016c1390c4100a61ef80291b06318c6628aa91ac500a61c18cc7197618a4090402580de15b40618029005a0e0c0128cb0805b32e45548d22805700744148e4d001a0fb428781490ba6137c01d8a81011900963148122803b007400a8046803b10140a2801d0a1e01bc0488ef90ba50076287814900de018c00e80250f1a00ac0ec814c805701bc2e98805029900962878149004a00ac01d85d28053312c1c18c2a804702dc660402180521e1c00a82350a1e0524107806f0042008c0168d62804708d400a820f02921e1c014802107be00bc62a80231aad00be287806f005b0f0472a814d03f602ea011c4bb004600b435286f90d1a26cc1be8d70805b0df46824021805a008401784bd03c61abc349868b006204f40d589b902ba00046944031804212f40f186af0d1600c468d859d1bb100c601084bd03c61abc37b86a506fa347a017c031004205746978e0b0d0e1662016c02d02ba3262016c02d190a0df463f402d897a057464a8c3f112604e441f86af080a31dc349829702e23232014c7870a1e00a4287802b07823954037804b0f0e025c00a823502921414107820d00da00b405d802f1ac600c60ae8de2805f00bc68d8d5718fe376409b84bd07b900be0ae8278805b01bc0258787046a143c28585051d7e3b2473481f9095610d40c0857909c900ae28782350292083c012802b07821e1c72a80bb013500ae01287870a1e00a641084de804b00540a24019915e06dc46a40158212006400a850f0a16052407f810f004a174c01d8ead03d90096287850b029201bc3d080b90ba6137c2c0803b070e110c2b087870262272403d40198a1e042446984331caa1cea00ac5bb0a0a00640c18ef90a1e005200cc17702fa00c40378019004a07dc09680fa804b04040458a1a803305f40bb8259104200642af81f4803300c4410820d00da038c00c401d8292141426380e7012e080c4434015820a08ba004c5d50011000e0018194801311c400e8009002a02c200ec0a3003a025c00fc1630b0d00760a48210802b11c4051800906021e6c00a81eb002e07fc7618640802b028c2388301091211547b282ad054e03f478a8640801311c4180810d038600240e48153010e0d5c2ea805b0ffa11540948188801311c4004401389ba174a004c9610602390a003c54105c1001626382030959000e0028007000600b400489870026268c3e88a6d0c5d004e001801d0b420fa40228040800b0014003847b08ee26bc5a58137045a109c39786950d1a00042774005800e001409b8139130d00160038003005a11ec23b86e119d9000e001801f003a00147ce8b84800b00d44c78035000a29dc0038b27044e004c7cf4005800e03b40a28035000a2e7400f801d054200cc27384c7000e04dc312847d08f211ec23b80151dce207c40d8823071a0cec1ed815e802b00d40038137003a0a845ae8613164d0026003813701da05143f04005800e04dc01a862501da007c00e847d002a29dc01982a109aa00240028b8b071a037c050880e802b2824009c007026e11ec23b86af0e5a109a004c007026e11ec23b80130e15001600f81e115c600140248ba2800b0024003813708fa11e423d84770a3a0d3400284ef0d12004e395842b0bfe2c9a004c01f041e08ac7658a76800f007c00e800700123e7451b4009800e002400f807100e600741f883f9053a))) (q (ReplayFast.packedGroup 5 0x2c15b80f7105e0022007c00100160adc41783a1001e002603b8008801f003c005ce130b9220ec0058e5504b60e843b187a10032233a005c00b1caa233a005c00b090e390418f8e130336025c0b5883b1cba1d8c2e482410021002e72a87631c2620140b583ab119e235441d8eb104820c6c18f82db001622ba008c8d505b622ba004c0091075003e01482b6801b000400f4007829a001c051800d001d001e051800f000220bc15284d1002e07fc0088109001e028c00084ab0c0a025c05d85d9000e115476181b28023028c00b81ff09a21c5c008400f8b9a043c04b8255001d004604b8037029a003e07f8560801b000411f4005800a0ada005c2f303b5002646a88cf028622e2002c009000a025c06b81f101460e9400d80a1129a002c16182e9058d002e14c8009800a002405083728013001405180970012002a002c94f000a0a640068005001e028c04b80d703fa07c479c83a5014201bc0eb8ed50476197c46988d111aa0b0c04f88c91ef20ba425186db0822064c4664005800a003605087e0800b028c04b80051d5e002e0eb80d703fe07f479c80a50cbe0b741e480d100160af411f40058146025c06b81fd1e72029400280950cbe0ff416e806f049a3cb407284050802021c10c8209044a10ea002c00d017e07240cc809701ae3ce400d83fd000a028400981191fae179c21180e6801b0044051809701ae07f4062806d08a60032008c06f0515003e04b80a3074a228a006c3b30a59001e31b800d000e01bc0048091007a1c44469400d8c760524006846b07960f041698ee11d620ada006c63503ce131401784f50c6e112429b846b08ca11c400683eb0c3a154c0a482cf01560e641d18df11bca10244968853125e06ec492400d88ca003431a81e7098a00bc31d86370aa6100476982a8801b131431d86370041002e30385e70bc60052002c023001e00d40028f2d012e004400581d71e66257c08383f30b8d002e2648327006a141c1bb84ab012e004400683c5003a0e4430380310ab6002c443832b041900762e7803480231fec11b400f899200d423985e505f5001601a84c9064e003c1e583c1012e00141ad8473034e0ea42f28359079602843fd8f750151001601a83cb129e141c1e080a7012e00442648327001a1fec7568f2d000a3ac4079812512c20af400e83e701920d0c1778480803b0c9c007800d0ff63ab4089802d0041001601a85070796025c1e0801109920c9c0068f2d003a0d0c1d48027000a253c0f787fb1d5a0ffc019852f0af500ce75683ff0ff6008418182ab051a0b7c1644027806a0f2c4a785070782029c2648327001a1fec7568f2d07e6) (q (ReplayFast.packedGroup 3 0xc1418c86e90dd61b64001814b038a001c03a81f10586046c08e88ca800f00042b6820f05ea06d46e98dcf000e355402a80ae801f1e8445c81c111aa198c29b84a3107600f422e878302f222bc466845f1e750026000800b056e20bc2af800f0f42233c00483b100220f04510804f04790026000858d0b560e84004400f801e055c17a800100160adc0098801002b06d411f40138002015a007c013001e002c15b801507823da40fe88b9119e2354457848105da02b433c80f900490056009800100160adc41780f7117201dc46788d5005622ba009c00b056e0e84009400f80160adc0078011002738cc1d140118002) (ReplayFast.packedGroup 2 0x200144a78001800600040514003801609d2000c00b056e157c006800b056e157c00080090b0e1cc43a688b911aa2004331800f00060ba417688af02ae0052001c00100160adc41788a302061f8408a8483039a1e8439888c9013222e40e0855f0b0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23489 : (runProg 6 (evenMask 217) (s23489,get4 s23489 0) p23489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h42 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u38 := (R (R (R (R (R Z5373 u22 22) u36 36) u86 86) u100 100) u102 102)
  have u106 := (R (R (R (R (R Z5375 u22 22) u36 36) u42 42) u86 86) u100 100)
  have good : Claims4 f s23489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4990,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z951,Z6088,Z951,Z951⟩,⟨(R (R u106 Z2186 106) u108 108),Z6667,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3099,Z7694,Z3099,Z3099⟩⟩,⟨⟨(R u38 Z251 38),Z5245,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6202,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6821 u68 68) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3343⟩,⟨⟨Z496,(R (R Z5468 u36 36) u100 100),Z496,Z496⟩,⟨(R u90 Z1545 90),Z6346,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2673 u36 36),Z7040,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3647⟩,⟨⟨Z714,(R Z5978 u68 68),Z714,Z714⟩,⟨(R u38 Z1943 38),Z6532,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2891,Z7291,Z2891,Z2891⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5045,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z981 24),Z6112,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u44 Z2252 44),Z6707,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),Z7766,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5341 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1332 90),Z6230,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2525 113),(R Z6860 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨(R u79 Z544 79),Z5747,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1712,Z6446,Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R Z7115 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3703⟩,⟨⟨(R u79 Z747 79),(R Z6006 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2030,Z6562,Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z7594,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5086 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,Z6138,Z1023,Z1023⟩,⟨Z2342,(R Z6739 u68 68),Z2342,Z2342⟩,(R Z3226 u128 128)⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z5369 u22 22) u86 86),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1399,Z6270,Z1399,Z1399⟩,⟨(R u49 Z2550 49),Z6913,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z5785 u36 36) u100 100),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6472 u92 92),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2781,Z7185,Z2781,Z2781⟩,Z3762⟩,⟨⟨(R u15 Z766 15),Z6032,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6595,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u106 Z2997 106),Z7620,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4890⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5184,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1179 u88 88),Z6168,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2377,(R Z6761 u68 68),Z2377,Z2377⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5403 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,Z6310,Z1482,Z1482⟩,⟨(R u49 Z2610 49),Z6994,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u79 Z659 79),Z5868,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1927 38),Z6498,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2846 127),(R Z7235 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),Z6060,(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨(R u106 Z2116 106),Z6624,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),(R Z7649 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5008,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u81 81),Z6094,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 Z2191 44),Z6691,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z7732,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z284,(R (R Z5271 u36 36) u100 100),Z284,Z284⟩,⟨(R u90 Z1265 90),Z6207,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2478,(R (R Z6827 u68 68) u92 92),Z2478,Z2478⟩,Z3355⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R (R Z5598 u36 36) u100 100),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6410,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z7065,Z2684,Z2684⟩,Z3665⟩,⟨⟨Z720,(R (R Z5984 u68 68) u92 92),Z720,Z720⟩,⟨Z2001,Z6538,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z7341 u92 92),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,Z6120,Z985,Z985⟩,⟨(R u44 (R Z2265 u42 42) 44),Z6712,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨Z3194,Z7806,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5350 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6242,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u113 Z2531 113),(R Z6878 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u79 Z555 79),(R (R Z5764 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6456 u92 92),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z7128,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3726⟩,⟨⟨(R u79 Z751 79),(R Z6016 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,Z6567,Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z7602,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨Z113,Z5137,Z113,Z113⟩,⟨(R (R Z1070 u81 81) u86 86),Z6143,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2348,(R Z6745 u68 68),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1403,Z6280,Z1403,Z1403⟩,⟨(R u113 Z2570 113),Z6965,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3551⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z5826,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u38 Z1873 38),(R Z6482 u92 92),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7219,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3767⟩,⟨⟨(R u79 Z786 79),Z6038,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2081 u100 100),Z6600,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u90 Z3004 90),Z7630,(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5195 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1189 24),Z6175,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2384,(R Z6775 u68 68),Z2384,Z2384⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5409 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z6318,Z1500,Z1500⟩,⟨(R u113 Z2624 113),Z7012,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩,⟨⟨Z677,Z5872,Z677,Z677⟩,⟨(R u38 Z1931 38),Z6504,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2852 127),Z7246,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3831⟩,⟨⟨(R u90 Z904 90),Z6066,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u106 Z2168 106),Z6632,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),(R Z7659 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4948 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5015 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z971 24),Z6099,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2235,Z6696,Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z7746,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5314 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1287 u81 81),Z6219,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2504 u128 128),(R Z6838 u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3417⟩,⟨⟨Z512,Z5661,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6416,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z7100,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3686⟩,⟨⟨(R u15 Z728 15),(R Z5992 u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2007,Z6544,Z2007,Z2007⟩,⟨(R u49 Z2914 49),Z7450,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z989 24),Z6126,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2317,(R Z6724 u68 68),Z2317,Z2317⟩,⟨Z3201,Z7816,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5359 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6250,Z1343,Z1343⟩,⟨(R u49 Z2542 49),Z6884,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3496⟩,⟨⟨(R u44 Z569 44),(R (R Z5777 u36 36) u100 100),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6462 u92 92),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2744 113),Z7142,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3735⟩,⟨⟨(R u79 Z755 79),(R Z6020 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z2045 38),Z6578,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2965,Z7608,Z2965,Z2965⟩,(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5149 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),Z6155,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u38 Z2356 38),(R Z6749 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1413,Z6288,Z1413,Z1413⟩,⟨(R u113 Z2574 113),(R Z6975 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3559⟩,⟨⟨(R u15 Z634 15),Z5853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1912,(R Z6487 u92 92),Z1912,Z1912⟩,⟨Z2806,Z7224,Z2806,Z2806⟩,Z3774⟩,⟨⟨(R u79 Z790 79),Z6050,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6614,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u106 Z3008 106),(R Z7635 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4921 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5200 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1199 24),Z6190,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2393 106),(R Z6790 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3318⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z5415 u22 22) u86 86),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1516,Z6327,Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z7019,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨Z690,(R Z5958 u68 68),Z690,Z690⟩,⟨(R u38 Z1935 38),Z6518,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2871,Z7261,Z2871,Z2871⟩,Z3848⟩,⟨⟨Z917,Z6071,Z917,Z917⟩,⟨(R u106 Z2172 106),Z6647,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),(R Z7667 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4953⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5031,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z975 24),Z6104,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2240 u108 108),Z6702,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),Z7756,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5323 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1322 90),Z6224,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2514 49),(R Z6846 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u15 Z530 15),Z5707,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1629,Z6436,Z1629,Z1629⟩,⟨(R Z2699 u100 100),(R Z7107 u92 92),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3696⟩,⟨⟨(R u79 Z743 79),(R Z5998 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,Z6556,Z2024,Z2024⟩,⟨(R u49 Z2929 49),Z7589,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5077 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z6132,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2328,(R Z6735 u68 68),Z2328,Z2328⟩,⟨Z3221,Z7850,Z3221,Z3221⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1387,Z6258,Z1387,Z1387⟩,⟨(R u49 Z2546 49),Z6899,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u44 Z581 44),(R (R Z5781 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1808,(R Z6467 u92 92),Z1808,Z1808⟩,⟨Z2755,Z7167,Z2755,Z2755⟩,Z3758⟩,⟨⟨(R u15 Z761 15),(R Z6026 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2064,Z6588,Z2064,Z2064⟩,⟨(R (R Z2990 u26 26) u42 42),Z7614,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R (R Z4865 u36 36) u100 100)⟩⟩,⟨⟨⟨Z162,(R (R Z5155 u36 36) u100 100),Z162,Z162⟩,⟨Z1167,Z6160,Z1167,Z1167⟩,⟨(R u38 Z2363 38),(R Z6755 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5392 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z6298,Z1470,Z1470⟩,⟨Z2594,(R Z6981 u92 92),Z2594,Z2594⟩,Z3575⟩,⟨⟨(R u79 Z648 79),Z5859,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6492 u92 92),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),(R Z7229 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩,⟨⟨(R u79 Z794 79),(R Z6055 u92 92),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2109 u33 33),Z6619,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3023 63),(R Z7643 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5207 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z6196,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6812 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨Z486,Z5439,Z486,Z486⟩,⟨Z1536,Z6339,Z1536,Z1536⟩,⟨(R Z2668 u36 36),Z7031,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3641⟩,⟨⟨Z705,(R Z5963 u68 68),Z705,Z705⟩,⟨(R u38 Z1939 38),Z6526,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u24 Z2878 24),Z7280,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3866⟩,⟨⟨(R Z941 u17 17),Z6078,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 Z2182 106),Z6660,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u44 Z3085 44),(R Z7685 u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4981 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4991,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z960,Z6090,Z960,Z960⟩,⟨(R u106 Z2187 106),Z6668,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7728,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5258 u36 36) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6203,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6822 u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3345⟩,⟨⟨(R u90 Z497 90),Z5499,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1550 u86 86),Z6347,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2678,(R Z7041 u92 92),Z2678,Z2678⟩,Z3649⟩,⟨⟨Z715,(R Z5979 u68 68),Z715,Z715⟩,⟨(R u38 Z1944 38),Z6534,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2897,Z7292,Z2897,Z2897⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5047,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),Z6117,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u44 Z2261 44),Z6708,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3166 127),Z7767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),Z6231,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2526 113),(R Z6862 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R u79 Z545 79),Z5752,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6450 u92 92),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u113 Z2727 113),(R Z7116 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3704⟩,⟨⟨(R u79 Z748 79),(R Z6007 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z2032 38),Z6563,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2947 113),Z7596,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5091,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6139,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2344,(R Z6740 u68 68),Z2344,Z2344⟩,(R Z3227 u128 128)⟩,⟨⟨(R Z401 u68 68),(R (R Z5370 u22 22) u86 86),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1400,Z6271,Z1400,Z1400⟩,⟨(R u49 Z2551 49),Z6914,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z5786 u36 36) u100 100),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6478 u92 92),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2790,Z7189,Z2790,Z2790⟩,Z3763⟩,⟨⟨(R u15 Z767 15),Z6034,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6596,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u90 Z2998 90),Z7622,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4895⟩⟩,⟨⟨⟨Z194,Z5188,Z194,Z194⟩,⟨(R Z1180 u88 88),Z6170,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2378,(R Z6762 u68 68),Z2378,Z2378⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5404 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z6311,Z1496,Z1496⟩,⟨(R u113 Z2621 113),Z6997,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3596⟩,⟨⟨(R u79 Z660 79),Z5869,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1928 38),Z6500,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2847 127),(R Z7236 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3828⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6062,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2121,Z6627,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7650 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4944 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5010,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z967 u81 81),Z6095,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2229,Z6692,Z2229,Z2229⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z7739,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5273 u36 36) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1267 90),Z6210,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2495,(R (R Z6828 u68 68) u92 92),Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u90 Z502 90),Z5606,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2686,Z7097,Z2686,Z2686⟩,Z3666⟩,⟨⟨Z721,(R Z5986 u68 68),Z721,Z721⟩,⟨Z2002,Z6539,Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u128 128),Z7385,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5053,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z6122 u92 92),Z986,Z986⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z6713 u68 68),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3195,Z7812,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5351 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z6244,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u113 Z2534 113),(R Z6880 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩,⟨⟨(R u79 Z556 79),(R (R Z5774 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1783,(R Z6458 u92 92),Z1783,Z1783⟩,⟨(R u113 Z2738 113),Z7129,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3729⟩,⟨⟨(R u79 Z752 79),(R Z6017 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2039,Z6568,Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z7604,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5144,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6144,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u38 Z2350 38),(R Z6746 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1404,Z6282,Z1404,Z1404⟩,⟨(R u113 Z2571 113),(R Z6971 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3553⟩,⟨⟨Z618,Z5829,Z618,Z618⟩,⟨Z1886,(R Z6483 u92 92),Z1886,Z1886⟩,⟨(R (R Z2803 u86 86) u102 102),Z7220,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3769⟩,⟨⟨(R u79 Z787 79),Z6040,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6603,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u106 Z3005 106),Z7631,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4916⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5196 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1190 24),Z6182,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2386 106),(R Z6776 u68 68),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3272 63)⟩,⟨⟨Z455,(R (R Z5412 u22 22) u86 86),Z455,Z455⟩,⟨Z1503,Z6322,Z1503,Z1503⟩,⟨(R u113 Z2632 113),Z7013,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨Z682,(R Z5954 u68 68),Z682,Z682⟩,⟨(R u38 Z1932 38),Z6507,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2855,Z7249,Z2855,Z2855⟩,Z3842⟩,⟨⟨(R u90 Z905 90),Z6067,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u106 Z2169 106),Z6639,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R Z7660 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4949 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5016 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z6100,Z972,Z972⟩,⟨(R Z2236 u108 108),Z6698,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),Z7750,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5315 u22 22) u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1319 90),Z6220,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6841 u68 68),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3418⟩,⟨⟨(R u15 Z517 15),(R (R Z5670 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6418,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u100 100),Z7101,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3688⟩,⟨⟨(R u15 Z732 15),(R Z5994 u68 68),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2009,Z6547,Z2009,Z2009⟩,⟨(R u49 Z2917 49),(R Z7568 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,Z6128,Z990,Z990⟩,⟨Z2319,(R Z6728 u68 68),Z2319,Z2319⟩,⟨Z3208,Z7828,Z3208,Z3208⟩⟩,⟨⟨Z353,(R (R Z5360 u22 22) u86 86),Z353,Z353⟩,⟨Z1364,Z6254,Z1364,Z1364⟩,⟨(R u49 Z2543 49),(R Z6889 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩,⟨⟨(R u44 Z578 44),(R (R Z5778 u36 36) u100 100),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6463 u92 92),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2745 113),Z7149,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3739⟩,⟨⟨(R u79 Z757 79),(R Z6022 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z2046 38),Z6579,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2986 u42 42),Z7609,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z4862 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5151 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z6156,Z1129,Z1129⟩,⟨(R u38 Z2357 38),(R Z6751 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1414,Z6290,Z1414,Z1414⟩,⟨(R u113 Z2575 113),(R Z6978 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3560⟩,⟨⟨(R u79 Z645 79),Z5855,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6488 u92 92),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u63 Z2814 63),Z7226,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩,⟨⟨(R u79 Z791 79),Z6051,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6615,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u90 Z3009 90),(R Z7640 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z4924⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5204 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1200 24),Z6191,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2398 u102 102),(R Z6791 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3320⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z5416 u22 22) u86 86),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1527 90),Z6334,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2636 113),Z7020,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩,⟨⟨Z691,(R Z5959 u68 68),Z691,Z691⟩,⟨(R u38 Z1936 38),Z6520,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u24 Z2872 24),Z7262,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3849⟩,⟨⟨Z936,Z6072,Z936,Z936⟩,⟨(R u106 Z2179 106),Z6648,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),(R Z7671 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨Z35,Z5032,Z35,Z35⟩,⟨(R u24 Z976 24),Z6106,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2241,Z6703,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7757,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z5324 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1323 90),Z6226,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2515 49),(R Z6853 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u15 Z531 15),(R (R Z5712 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z6438,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨Z2700,(R Z7108 u92 92),Z2700,Z2700⟩,Z3697⟩,⟨⟨(R u79 Z744 79),(R Z5999 u68 68),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,Z6558,Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z7590,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1019 u68 68) u88 88),Z6134,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2329,(R (R Z6736 u68 68) u92 92),Z2329,Z2329⟩,⟨Z3223,Z7852,Z3223,Z3223⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z5365 u22 22) u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1389 u92 92),Z6262,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2547 49),(R Z6905 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3519⟩,⟨⟨(R u44 Z583 44),(R (R Z5782 u36 36) u100 100),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1809,(R Z6468 u92 92),Z1809,Z1809⟩,⟨(R u38 Z2761 38),Z7170,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3759⟩,⟨⟨(R u15 Z762 15),(R Z6027 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2065,Z6590,Z2065,Z2065⟩,⟨(R (R Z2991 u26 26) u42 42),Z7615,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4877⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5166,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1168,Z6163,Z1168,Z1168⟩,⟨Z2364,(R Z6756 u68 68),Z2364,Z2364⟩,(R (R u127 Z3263 127) u128 128)⟩,⟨⟨(R u1 Z426 1),(R (R Z5393 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z6302 u92 92),Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6982,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩,⟨⟨(R u79 Z656 79),Z5863,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1923 u97 97),Z6494,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2837 127),(R Z7230 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨Z810,(R Z6056 u92 92),Z810,Z810⟩,⟨(R u106 Z2110 106),Z6620,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),(R Z7644 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5218,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z6198,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6814 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3327⟩,⟨⟨(R u90 Z488 90),Z5442,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1538 90),Z6342,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2669,Z7032,Z2669,Z2669⟩,Z3642⟩,⟨⟨Z706,(R Z5966 u68 68),Z706,Z706⟩,⟨(R u38 Z1940 38),Z6528,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2880,Z7287,Z2880,Z2880⟩,Z3868⟩,⟨⟨Z948,Z6079,Z948,Z948⟩,⟨(R (R u106 Z2183 106) u108 108),Z6662,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3086,(R Z7686 u92 92),Z3086,Z3086⟩,Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5002 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u81 81),Z6091,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6670,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7730,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u38 Z262 38),Z5264,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 Z1262 90),Z6204,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6825 u68 68) u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3351⟩,⟨⟨(R u106 Z498 106),Z5503,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6402 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2680,Z7049,Z2680,Z2680⟩,Z3651⟩,⟨⟨Z717,(R (R Z5982 u68 68) u92 92),Z717,Z717⟩,⟨Z1977,Z6535,Z1977,Z1977⟩,⟨(R Z2906 u128 128),Z7322,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5049,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z983 24),Z6118,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),Z6710,(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨Z3175,Z7791,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5348 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1334 90),Z6232,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2527 113),(R Z6867 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R u79 Z550 79),(R (R Z5762 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1758 106),(R Z6454 u92 92),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2731 113),(R Z7117 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3706⟩,⟨⟨(R u79 Z749 79),(R Z6014 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z2033 38),Z6564,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2952 113),Z7599,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5099,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6140,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2345,(R Z6741 u68 68),Z2345,Z2345⟩,(R Z3229 u128 128)⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z5371 u22 22) u86 86),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1401,Z6272,Z1401,Z1401⟩,⟨(R u113 Z2568 113),Z6915,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3546⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z5823,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R Z1817 u97 97),(R Z6479 u92 92),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2800 u102 102),Z7217,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3764⟩,⟨⟨(R u15 Z768 15),Z6035,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6598,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z7627,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4899⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5191,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1187 24),Z6172,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2380 106),(R Z6763 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5405 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,Z6312,Z1497,Z1497⟩,⟨(R u113 Z2622 113),Z6998,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨Z671,Z5870,Z671,Z671⟩,⟨(R u38 Z1929 38),Z6502,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2849 127),(R Z7237 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6063,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R Z2135 u97 97),Z6628,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3049 127),(R Z7653 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4946 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5011,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u81 81),Z6096,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2230,Z6694,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z295 u102 102),Z5299,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1268 90),Z6211,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6829 u68 68),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3359⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5607,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6412,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2688,Z7098,Z2688,Z2688⟩,Z3670⟩,⟨⟨Z722,(R Z5990 u68 68),Z722,Z722⟩,⟨Z2004,Z6540,Z2004,Z2004⟩,⟨(R (R Z2911 u88 88) u128 128),Z7392,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z987 24),(R Z6123 u92 92),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2295,(R (R Z6719 u68 68) u92 92),Z2295,Z2295⟩,⟨Z3196,Z7813,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5352 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z6246 u92 92),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6882 u68 68),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3493⟩,⟨⟨(R u79 Z557 79),(R (R Z5775 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1785,(R Z6459 u92 92),Z1785,Z1785⟩,⟨(R u113 Z2739 113),Z7134,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3730⟩,⟨⟨(R u79 Z753 79),(R Z6018 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2040,Z6570,Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7605,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6147,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2351,(R Z6747 u68 68),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨Z406,(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),Z406,Z406⟩,⟨Z1411,Z6286,Z1411,Z1411⟩,⟨(R u113 Z2572 113),(R Z6972 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3555⟩,⟨⟨(R u15 Z621 15),Z5833,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1897 u33 33),(R Z6484 u92 92),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7221,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3771⟩,⟨⟨(R u79 Z788 79),Z6042,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨(R u90 Z3006 90),(R Z7633 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z4917⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5197 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1191 24),(R Z6186 u92 92),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2387 106),(R Z6778 u68 68),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3274 63)⟩,⟨⟨Z459,(R (R Z5413 u22 22) u86 86),Z459,Z459⟩,⟨Z1504,Z6323,Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z7014,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨Z688,(R Z5955 u68 68),Z688,Z688⟩,⟨(R u38 Z1933 38),Z6510,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2859,Z7254,Z2859,Z2859⟩,Z3843⟩,⟨⟨(R u90 Z910 90),Z6068,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u106 Z2170 106),Z6640,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),(R Z7664 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4950 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5017 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z6102,Z973,Z973⟩,⟨(R Z2237 u108 108),Z6699,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),Z7751,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5316 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1320 90),Z6222,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2509 49),(R Z6844 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420⟩,⟨⟨(R u15 Z518 15),Z5701,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,Z6426,Z1606,Z1606⟩,⟨(R Z2697 u100 100),Z7103,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3690⟩,⟨⟨(R u15 Z741 15),(R Z5995 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,Z6548,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7575 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z6130,Z1000,Z1000⟩,⟨Z2326,(R Z6731 u68 68),Z2326,Z2326⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨Z354,(R (R Z5361 u22 22) u86 86),Z354,Z354⟩,⟨Z1366,Z6255,Z1366,Z1366⟩,⟨(R u49 Z2544 49),Z6891,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3500⟩,⟨⟨Z579,(R (R Z5779 u36 36) u100 100),Z579,Z579⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6464 u92 92),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2750,Z7150,Z2750,Z2750⟩,Z3741⟩,⟨⟨Z758,(R Z6023 u68 68),Z758,Z758⟩,⟨Z2050,Z6580,Z2050,Z2050⟩,⟨(R (R Z2988 u26 26) u42 42),Z7611,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,(R (R Z4863 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5152 u36 36) u100 100),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1130 24),Z6158,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2358,(R (R Z6752 u68 68) u92 92),Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z6291,Z1447,Z1447⟩,⟨(R u113 Z2576 113),(R Z6979 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3561⟩,⟨⟨(R u79 Z646 79),Z5856,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6490 u92 92),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2824 63),(R Z7227 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3794⟩,⟨⟨(R u79 Z792 79),Z6052,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6616,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7641 u92 92),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z4926⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5205 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1201 24),Z6194,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2401,(R Z6792 u68 68),Z2401,Z2401⟩,Z3323⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z5417 u22 22) u86 86),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1532 90),Z6336,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2647,Z7021,Z2647,Z2647⟩,Z3637⟩,⟨⟨Z695,(R Z5960 u68 68),Z695,Z695⟩,⟨(R u38 Z1937 38),Z6522,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u24 Z2874 24),Z7269,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3854⟩,⟨⟨(R Z939 u17 17),Z6075,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u106 Z2180 106),Z6651,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3068,(R Z7682 u92 92),Z3068,Z3068⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5034,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z977 24),Z6108,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u44 Z2248 44),Z6704,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),Z7763,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z5325 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1324 90),Z6227,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2518 49),(R Z6854 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u79 Z539 79),(R (R Z5713 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6442,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u49 Z2706 49),(R Z7111 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3699⟩,⟨⟨(R u79 Z745 79),(R Z6000 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2028,Z6559,Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z7591,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4787 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5084 u22 22) u86 86),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z6135,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2330,(R Z6737 u68 68),Z2330,Z2330⟩,(R Z3224 u128 128)⟩,⟨⟨Z383,(R (R Z5367 u22 22) u86 86),Z383,Z383⟩,⟨(R Z1390 u92 92),Z6264,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2548 49),Z6907,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3521⟩,⟨⟨(R u44 Z585 44),(R (R Z5783 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6470 u92 92),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u38 Z2767 38),(R Z7176 u92 92),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3760⟩,⟨⟨(R u15 Z763 15),Z6030,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2066,Z6591,Z2066,Z2066⟩,⟨Z2992,Z7617,Z2992,Z2992⟩,Z4880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5178,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1176 u88 88),Z6164,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2368 38),(R Z6757 u68 68),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5394 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z6306,Z1478,Z1478⟩,⟨(R u49 Z2598 49),Z6984,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),Z5864,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1925 38),Z6495,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2840 127),(R Z7231 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩,⟨⟨Z864,Z6058,Z864,Z864⟩,⟨(R u106 Z2112 106),Z6622,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3025 63),(R Z7645 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,Z5236,Z244,Z244⟩,⟨Z1235,Z6199,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6817 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3328⟩,⟨⟨(R u90 Z491 90),Z5453,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1539 90),Z6343,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2670 u36 36),Z7033,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3644⟩,⟨⟨Z708,(R Z5968 u68 68),Z708,Z708⟩,⟨(R u38 Z1941 38),Z6530,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2886,Z7289,Z2886,Z2886⟩,Z3874⟩,⟨⟨Z949,Z6080,Z949,Z949⟩,⟨(R (R u106 Z2184 106) u108 108),Z6663,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u44 Z3087 44),(R Z7687 u92 92),(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z4987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5007,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),Z6092,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2189,Z6671,Z2189,Z2189⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z7731,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z275,Z5266,Z275,Z275⟩,⟨(R u90 Z1264 90),Z6206,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2454,(R (R Z6826 u68 68) u92 92),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R u90 Z499 90),Z5596,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6406,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2682,Z7050,Z2682,Z2682⟩,Z3661⟩,⟨⟨Z719,(R (R Z5983 u68 68) u92 92),Z719,Z719⟩,⟨Z1998,Z6536,Z1998,Z1998⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7339 u92 92),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5050,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,Z6119,Z984,Z984⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),Z6711,(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3177,Z7805,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5349 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 Z1336 90) u92 92),Z6234,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u113 Z2530 113),(R Z6871 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u79 Z551 79),(R (R Z5763 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6455 u92 92),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z7125,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3725⟩,⟨⟨(R u79 Z750 79),(R Z6015 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z2034 38),Z6566,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2953 113),Z7601,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5101,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,Z6142,Z1064,Z1064⟩,⟨Z2347,(R Z6744 u68 68),Z2347,Z2347⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z5372 u22 22) u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1402,Z6278,Z1402,Z1402⟩,⟨(R u113 Z2569 113),Z6916,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3547⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z5824,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1871,(R Z6480 u92 92),Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z7218,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3765⟩,⟨⟨(R u79 Z785 79),Z6036,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2080 u102 102),Z6599,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u106 Z3003 106),Z7629,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4901⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5193 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1188 24),Z6174,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2381 106),(R (R Z6767 u68 68) u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5408 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,Z6314,Z1499,Z1499⟩,⟨(R u113 Z2623 113),Z6999,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩,⟨⟨Z676,Z5871,Z676,Z676⟩,⟨(R u38 Z1930 38),Z6503,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2850 127),Z7245,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6064,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u106 Z2167 106),Z6631,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3050 127),(R Z7658 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4947 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5013 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z6098,Z970,Z970⟩,⟨Z2231,Z6695,Z2231,Z2231⟩,⟨(R u63 Z3128 63),Z7745,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5307,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1280,Z6218,Z1280,Z1280⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6836 u68 68),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3412⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R (R Z5615 u36 36) u100 100),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6414,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2691,Z7099,Z2691,Z2691⟩,Z3680⟩,⟨⟨Z723,(R Z5991 u68 68),Z723,Z723⟩,⟨Z2006,Z6543,Z2006,Z2006⟩,⟨Z2912,Z7413,Z2912,Z2912⟩,(R (R Z4735 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5057 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z988 24),(R Z6124 u92 92),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2300,(R Z6721 u68 68),Z2300,Z2300⟩,⟨Z3197,Z7815,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,(R Z6248 u92 92),Z1341,Z1341⟩,⟨Z2541,(R Z6883 u68 68),Z2541,Z2541⟩,Z3495⟩,⟨⟨Z565,(R (R Z5776 u36 36) u100 100),Z565,Z565⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6460 u92 92),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2743 113),Z7135,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3732⟩,⟨⟨(R u79 Z754 79),(R Z6019 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z2044 38),Z6572,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2961,Z7606,Z2961,Z2961⟩,(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5147,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6148,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2352,(R Z6748 u68 68),Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z6287,Z1412,Z1412⟩,⟨(R u113 Z2573 113),(R Z6974 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3557⟩,⟨⟨(R u15 Z622 15),Z5835,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1911,(R Z6486 u92 92),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u102 102),Z7223,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3773⟩,⟨⟨(R u79 Z789 79),Z6043,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2096,Z6607,Z2096,Z2096⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7634 u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z4920⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5198 u22 22) u36 36) u86 86) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1192 24),(R Z6187 u92 92),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2390,(R Z6784 u68 68),Z2390,Z2390⟩,Z3317⟩,⟨⟨(R Z481 u42 42),(R (R Z5414 u22 22) u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1510,Z6326,Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z7018,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨Z689,(R Z5957 u68 68),Z689,Z689⟩,⟨(R u38 Z1934 38),Z6512,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u24 Z2863 24),Z7255,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3847⟩,⟨⟨(R (R Z913 u81 81) u86 86),Z6070,(R (R Z913 u81 81) u86 86),(R (R Z913 u81 81) u86 86)⟩,⟨(R u106 Z2171 106),Z6643,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),(R Z7665 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4951 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5019 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,Z6103,Z974,Z974⟩,⟨(R Z2238 u108 108),Z6700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),Z7752,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),Z6223,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2511 49),(R Z6845 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u15 Z519 15),Z5704,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u24 Z1617 24),Z6434,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2698 u100 100),Z7106,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3691⟩,⟨⟨(R u79 Z742 79),(R Z5996 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2016,Z6555,Z2016,Z2016⟩,⟨(R u49 Z2921 49),Z7588,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4768 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5073 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z6131,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2327,(R Z6733 u68 68),Z2327,Z2327⟩,⟨Z3220,Z7841,Z3220,Z3220⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5362 u22 22) u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1382,Z6256,Z1382,Z1382⟩,⟨(R u49 Z2545 49),Z6893,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3506⟩,⟨⟨(R u44 Z580 44),(R (R Z5780 u36 36) u100 100),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1791 u33 33),(R Z6466 u92 92),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2753,Z7160,Z2753,Z2753⟩,Z3756⟩,⟨⟨(R u15 Z760 15),(R Z6025 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2055 u36 36),Z6587,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7612,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5153 u36 36) u100 100),Z158,Z158⟩,⟨Z1155,Z6159,Z1155,Z1155⟩,⟨(R u38 Z2362 38),(R Z6753 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z5391 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,Z6292,Z1452,Z1452⟩,⟨(R u113 Z2577 113),(R Z6980 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3572⟩,⟨⟨(R u79 Z647 79),Z5857,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6491 u92 92),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u63 Z2826 63),(R Z7228 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3795⟩,⟨⟨(R u79 Z793 79),(R Z6054 u92 92),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6618,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7642 u92 92),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,(R (R Z4927 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5206 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1202 24),Z6195,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6808 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3324⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5432,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),Z6338,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2665,Z7025,Z2665,Z2665⟩,Z3639⟩,⟨⟨Z702,(R Z5962 u68 68),Z702,Z702⟩,⟨(R u38 Z1938 38),Z6523,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u24 Z2875 24),Z7270,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3861⟩,⟨⟨(R Z940 u17 17),Z6076,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u106 Z2181 106),Z6659,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3071,(R Z7683 u92 92),Z3071,Z3071⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5043,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z6110,Z980,Z980⟩,⟨(R u44 Z2249 44),Z6706,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),Z7764,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z5326 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1331 90),Z6228,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6855 u68 68),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3462⟩,⟨⟨(R u79 Z543 79),Z5743,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z6444,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2707 49),(R Z7114 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3701⟩,⟨⟨(R u79 Z746 79),(R Z6003 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,Z6560,Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z7593,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5085 u22 22) u86 86),Z88,Z88⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z6136,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2339,(R Z6738 u68 68),Z2339,Z2339⟩,(R Z3225 u128 128)⟩,⟨⟨Z394,(R (R Z5368 u22 22) u86 86),Z394,Z394⟩,⟨(R Z1392 u92 92),Z6266,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2549 49),Z6909,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5784 u36 36) u100 100),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6471 u92 92),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2775 u22 22),Z7184,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3761⟩,⟨⟨(R u15 Z764 15),Z6031,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2076,Z6594,Z2076,Z2076⟩,⟨(R u106 Z2994 106),Z7619,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4881⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5179,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1177 u88 88),Z6167,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2375 106),(R Z6760 u68 68),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5395 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z6308,Z1479,Z1479⟩,⟨(R u49 Z2606 49),Z6993,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3591⟩,⟨⟨(R u79 Z658 79),Z5867,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1926 38),Z6496,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2841 127),(R Z7234 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z6059,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R u106 Z2115 106),Z6623,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3035 63),(R Z7648 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5237 u36 36) u100 100),Z247,Z247⟩,⟨Z1248,Z6200,Z1248,Z1248⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6819 u68 68) u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3342⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z5460,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1542,Z6344,Z1542,Z1542⟩,⟨(R Z2671 u36 36),Z7036,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3645⟩,⟨⟨Z712,(R Z5970 u68 68),Z712,Z712⟩,⟨(R u38 Z1942 38),Z6531,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2888,Z7290,Z2888,Z2888⟩,Z3875⟩,⟨⟨Z950,Z6087,Z950,Z950⟩,⟨(R (R u106 Z2185 106) u108 108),Z6664,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u44 Z3091 44),Z7689,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23489 ok23489)
