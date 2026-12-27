import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s33438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 891803991053746214) (lf 57349)) (node (lf 3691307015) (lf 1080962874132037656) (lf 3691307015) (lf 3691307015)) (node (lf 14497161414) (lf 8855401037858544992332) (lf 14497161414) (lf 14497161414)) (node (lf 7584161895) (lf 122610042732624) (lf 7584161895) (lf 7584161895))) (node (node (lf 13624500363) (lf 3506497) (lf 972878680488017976) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 9298023790048298139676) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 107764957872136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 972858889278226440) (lf 16040714415) (lf 16040714415))) (node (node (lf 46730922074131) (lf 3244397) (lf 1098997064119550032) (lf 46730922074131)) (node (lf 8120639541) (lf 7527172397661583638574) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 972858889748545556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 129749620686856) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478164982626875818004) (lf 7379400270195359711248) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 112162668904506) (lf 680003) (lf 680003)) (node (lf 51132995575837) (lf 1004418177973239864) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245805) (lf 8707628896098669903892) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 872488965) (lf 3408153) (lf 7748461266753439596586) (lf 872488965)) (node (lf 162734700691494) (lf 12885426200) (lf 162734700691494) (lf 162734700691494)) (node (lf 129207314768011) (lf 8855419053356566134862) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846266603) (lf 122609640210514) (lf 16846266603) (lf 16846266603))) (node (node (lf 7526974222789667537028) (lf 3162443) (lf 1062950674377801784) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 136349911810076) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843385361) (lf 122610311200776) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 1062942977795899400) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 3252619) (lf 1098999263142936668) (lf 810733704834072708)) (node (lf 32439015923739) (lf 112162266251316) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603545) (lf 882810541465698342) (lf 48934106603545) (lf 48934106603545)) (node (lf 66527500640313) (lf 6789167508031340363788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14832345229) (lf 8043681215233716191248) (lf 14832345229) (lf 14832345229)) (node (lf 8412634141899923931268) (lf 8855355995265201438784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778331) (lf 122608700489796) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 7305793440084505690132) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 7969822200036403380274) (lf 2617368583)) (node (lf 1053944579064422538) (lf 1135019264605519896) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132727140421) (lf 131955757547606) (lf 51132727140421) (lf 51132727140421)) (node (lf 68726792233005) (lf 1099000919121363032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 3277139) (lf 1062957271447371844) (lf 11745222791)) (node (lf 2007221) (lf 900825483422728236) (lf 2007221) (lf 2007221)) (node (lf 120410953375891) (lf 909804096918732812) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867123) (lf 1062950674377408520) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 31337759285257) (lf 3539325) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980074677) (lf 8043645207327418089526) (lf 16980074677) (lf 16980074677)) (node (lf 16644776136) (lf 882798991828877354) (lf 16644776136) (lf 16644776136)) (node (lf 9445854497302812229816) (lf 7453367388276404027404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1826977) (lf 8855401004873196158992) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 918844280784126024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 108858027147334) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1098959680724140052) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4899151881) (lf 3424565) (lf 882806687403638840) (lf 4899151881)) (node (lf 16040452263) (lf 900805692213264412) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 105015709261880) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 765688905285599240) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1812111379) (lf 3178845) (lf 1062958370958999622) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 1117004865827602476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133264076869) (lf 1004393986301149204) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 111056043720712) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 688163) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 1116992771199762486) (lf 1581247) (lf 1581247)) (node (lf 138003407855819) (lf 1004411580500721714) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 1062926485121794060) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362346513) (lf 100059182366744) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874309) (lf 8855419050058031251528) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 1004418179181199434) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 765703203097755686) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 1098969576328790054) (lf 155659)) (node (lf 88859811120685952352403462) (lf 918834384642424856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918146) (lf 136353133035596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642313) (lf 14966128720) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3195205) (lf 1098979471933440056) (lf 42334217707533)) (node (lf 100617462112403) (lf 7600977378459460927516) (lf 100617462112403) (lf 100617462112403)) (node (lf 999912930287337614) (lf 122608834625544) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 765703198936973320) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46730922074117) (lf 3211631) (lf 129749620686928) (lf 46730922074117)) (node (lf 66524816023577) (lf 1135002771931168814) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804250415303) (lf 81370840555540) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 6789068428839538032652) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361557) (lf 900799095143497744) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 117660227125306) (lf 1728707) (lf 1728707)) (node (lf 12839352759550854397980) (lf 1004423675531460664) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980599005) (lf 801722104512135188) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 9002839863767970807850) (lf 4630618117)) (node (lf 1400875) (lf 918844280247222296) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 981902372551442516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 1099000918718709842) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095555379332) (lf 3293515) (lf 7969885260326791331908) (lf 918820095555379332)) (node (lf 12416622771) (lf 11677319212) (lf 12416622771) (lf 12416622771)) (node (lf 12396716465226540187664) (lf 134148203995144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7718199347) (lf 945853783786012680) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 12550824107) (lf 1080962874132299828) (lf 12550824107) (lf 12550824107)) (node (lf 66526426865737) (lf 1004413778718703654) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643491687329514818043960) (lf 9002812825677532119052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270351) (lf 112159850332176) (lf 270351) (lf 270351)) (node (lf 47834057990151) (lf 8855365002464456196160) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827031) (lf 1004421477313478724) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 8117450179329202356244) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 882803388868755506) (lf 11208351879)) (node (lf 1351139264859291660) (lf 138546787287064) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132727140365) (lf 131956025983066) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016824868412175078228012) (lf 1062972122370768988) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1187857) (lf 3490135) (lf 945863680867319876) (lf 1187857)) (node (lf 31339772796967) (lf 12885426220) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970752647314) (lf 1004418175020449804) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867061) (lf 107757508788232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980025501) (lf 9298023804341949300790) (lf 16980025501) (lf 16980025501)) (node (lf 67626072694859) (lf 972882534281707562) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 882782499758440460) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 9298077857433082495048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1089999768121016514) (lf 1004421477447696454) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023615) (lf 9002956945263654748180) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2885787659) (lf 3522871) (lf 882806689014251576) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 95667980976156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 120959097626716) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 891789696731021320) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3514795) (lf 972888576092667978) (lf 10134659219)) (node (lf 35737953558581) (lf 14362001452) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 1004403881905946644) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 120952453726216) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550627475) (lf 14631329882) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 8855419040162426601526) (lf 1581121) (lf 1581121)) (node (lf 9224371956933029675210) (lf 972875382422962226) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 8707854071681992327180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105563922071696) (lf 5637505048) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729259970569) (lf 9298239987019668127816) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 990902975072010314) (lf 7986815079) (lf 7986815079)) (node (lf 17248952513) (lf 9002812839971183280166) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 1062940778773151782) (lf 1138821)) (node (lf 126456052433063) (lf 1080963973643681816) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385788735498) (lf 963883575726997582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820872) (lf 134148203995216) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 9002956965054864048184) (lf 81000834017453136196747268)) (node (lf 837769598330101906) (lf 113260167282716) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 62127843434573) (lf 6375997448) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242088) (lf 990883183660941320) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 83418980840614172431630340) (lf 3457393) (lf 990907373722501202) (lf 83418980840614172431630340)) (node (lf 136902151184567) (lf 7527091336166825705524) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1098959680724262932) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 6272640659568023879692) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805813397) (lf 810727103401459728) (lf 10805813397) (lf 10805813397)) (node (lf 97926090784102505085681668) (lf 138550948364346) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 121510733389981) (lf 1062950674377465912) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050861) (lf 7453313349478921994260) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 1080973869248479256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132727140427) (lf 1117012562409111636) (lf 51132727140427) (lf 51132727140427)) (node (lf 9224444023324234301610) (lf 118760074444888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3211601) (lf 909834882237677636) (lf 5301723143)) (node (lf 16443154611) (lf 864791188308672556) (lf 16443154611) (lf 16443154611)) (node (lf 63228026216531) (lf 860278797688422412) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1098976173398310920) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 16845856939) (lf 136351522422836) (lf 16845856939) (lf 16845856939)) (node (lf 12691900403601495457864) (lf 1004423674323501094) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775554745) (lf 828739302619283468) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778267) (lf 8043708236831480463376) (lf 778267) (lf 778267)) (node (lf 98531217821732469624815622) (lf 117660629778496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 107759119622212) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 891794097059708948) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 97863514849330) (lf 13356032135)) (node (lf 11142328850567594852390) (lf 1135026961187029016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928551661581) (lf 136355548954736) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 129749620686943) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389073414974177288) (lf 3227993) (lf 990899677141106756) (lf 10035389073414974177288)) (node (lf 101717107957927) (lf 109956800512044) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610195) (lf 990868890211549196) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389332) (lf 107759119400968) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84628054252200188107210760) (lf 12080021539) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138551351525532) (lf 9298059833138968330294) (lf 138551351525532) (lf 138551351525532)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 909804095912099852) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564815) (lf 864776894657298456) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 981894675970031688) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 122608834904134) (lf 7047258181) (lf 7047258181)) (node (lf 2105473) (lf 9003001981259928535060) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597722763) (lf 3473723) (lf 7969885253729721565240) (lf 9597722763)) (node (lf 16174817425) (lf 7527091322972686172188) (lf 16174817425) (lf 16174817425)) (node (lf 1062970472097464460) (lf 134153237332063) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 76972793364488) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3260771) (lf 1062960569982451786) (lf 12013723795)) (node (lf 35737953558553) (lf 16912449580) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327672045589) (lf 1004411578487455764) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 990907372917112840) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14698373275) (lf 819734300642705424) (lf 14698373275) (lf 14698373275)) (node (lf 1441222253865320480) (lf 9150666024534118629430) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9224371956382669815962) (lf 1062972119552196658) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558109) (lf 7231871355800711905300) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 15369412741) (lf 136347495268376) (lf 15369412741) (lf 15369412741)) (node (lf 57730333745161) (lf 963882476215369804) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1062960569982378058) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 7969822193439333613606) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 7231952432688632627242) (lf 1204359)) (node (lf 3825524745) (lf 12482723864) (lf 3825524745) (lf 3825524745)) (node (lf 129207314784459) (lf 8043744299713359953998) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 1004421478253002834) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3260743) (lf 9002983986652628320312) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 117658213859356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 62127843434513) (lf 118760074313736) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188991568) (lf 891806189405683720) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 810733704834072708) (lf 3178869) (lf 1062968266563846232) (lf 810733704834072708)) (node (lf 136351858475188) (lf 7527136372163099492404) (lf 136351858475188) (lf 136351858475188)) (node (lf 9076798002144061472918) (lf 1004400584578973734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 7453232280287582666764) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14832378013) (lf 102264245534736) (lf 14832378013) (lf 14832378013)) (node (lf 125907840344261) (lf 8855337980866691924032) (lf 125907840344261) (lf 125907840344261)) (node (lf 121510666272924) (lf 1004411581708681284) (lf 121510666272924) (lf 121510666272924)) (node (lf 16980549853) (lf 8117396136133673811988) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1105927) (lf 3473695) (lf 972870984980430890) (lf 1105927)) (node (lf 102266259726474) (lf 981896874993221656) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928551710789) (lf 1117024657037197396) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662957) (lf 1062968266563772504) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11745239183) (lf 3342673) (lf 945863679390908484) (lf 11745239183)) (node (lf 16443187381) (lf 12214255660) (lf 16443187381) (lf 16443187381)) (node (lf 102158438002440724053245970) (lf 1004403881369075724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 945857082320945160) (lf 16846315699) (lf 16846315699))) (node (node (lf 963870385950048390) (lf 3416479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953542837) (lf 8855274924974350483510) (lf 12953542837) (lf 12953542837)) (node (lf 14564376776) (lf 1098983323579875366) (lf 14564376776) (lf 14564376776)) (node (lf 136905641107641) (lf 828739304229896204) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319067) (lf 1116971880478834704) (lf 1319067) (lf 1319067)) (node (lf 127008023060679) (lf 136352327729216) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 1098986069003329604) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 972858889278717972) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1677795333) (lf 3162419) (lf 1098976173398753330) (lf 1677795333)) (node (lf 11745452199) (lf 1117024657037197336) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 105012756471820) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1099008059235991647) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956877) (lf 3440987) (lf 1098986069003403332) (lf 9731956877)) (node (lf 135801968418983) (lf 1117002666804314156) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995624981) (lf 1062972117002059788) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 972886377069330440) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6107144219) (lf 13826023502) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 9150503894947532996662) (lf 532543) (lf 532543)) (node (lf 121510733439131) (lf 1062972119015325738) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 945832893065330700) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830097) (lf 1080949679992307736) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 1135017065582329928) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 1099000917913403462) (lf 16443613413) (lf 16443613413)) (node (lf 8658034801) (lf 6789167522324991524902) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11476787339) (lf 3375425) (lf 8117477220718175928376) (lf 11476787339)) (node (lf 131954281660560) (lf 102265050841116) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523139655) (lf 122605478772744) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 882786895388639240) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3211625) (lf 1098993765584617552) (lf 14161436819)) (node (lf 66524279136281) (lf 7527091332868290822190) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106587207) (lf 122605479264276) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1098997064119549960) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 79170474541072) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526433) (lf 7527172404258653405242) (lf 12953526433) (lf 12953526433)) (node (lf 51133398294557) (lf 891813887665029176) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227619436) (lf 9002758786880050085908) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15302295684) (lf 864790088797028376) (lf 15302295684) (lf 15302295684)) (node (lf 118760746303684) (lf 1117004865827668044) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781927) (lf 115455096930384) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 882796791798988838) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 8707755006783841157158) (lf 90117)) (node (lf 6912663591) (lf 1135006070465789976) (lf 6912663591) (lf 6912663591)) (node (lf 14497161412) (lf 119860458373196) (lf 14497161412) (lf 14497161412)) (node (lf 8121032807) (lf 120952655151184) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 3522881) (lf 990893079265935416) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 7527172387765978988572) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 107758515421192) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 81370839941128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004465171) (lf 3260781) (lf 120953259130960) (lf 29139004465171)) (node (lf 66524279119897) (lf 109962840309806) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748167) (lf 1004421474092253204) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 134148204068872) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164982626875817996) (lf 702640712344371216) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1614019) (lf 113262180548666) (lf 1614019) (lf 1614019)) (node (lf 68725718556701) (lf 972878680487878712) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599029) (lf 9002776801278559600660) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 7969822195638356869162) (lf 1409359877)) (node (lf 162734700544008) (lf 1080969471201902616) (lf 162734700544008) (lf 162734700544008)) (node (lf 8634058124478226456770) (lf 131955220676686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 1062964968028889170) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 3195211) (lf 1098979471933636664) (lf 918813498284261508)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226540220488) (lf 6980100104) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7852679251) (lf 828760191729549320) (lf 7852679251) (lf 7852679251))) (node (node (lf 98966516703364) (lf 3375481) (lf 1099008059235991656) (lf 98966516703364)) (node (lf 67623924949035) (lf 9298077846437966217268) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526426882121) (lf 882796792805621798) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 765688909446594572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117288054694580748428) (lf 109960827043856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 9150503900445091135552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 882786896194338836) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 828760194950823986) (lf 4764852231)) (node (lf 59926403964941) (lf 13825064984) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 136353804124246) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 120953259155548) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892706439) (lf 3424597) (lf 1098986069003206724) (lf 13892706439)) (node (lf 16443154581) (lf 918839882200645676) (lf 16443154581) (lf 16443154581)) (node (lf 1089990970954113218) (lf 76972189941772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306159701) (lf 1098979471933243400) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 48929945329673) (lf 3359103) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953493661) (lf 105565330604086) (lf 12953493661) (lf 12953493661)) (node (lf 1794139) (lf 1004410480452206634) (lf 1794139) (lf 1794139)) (node (lf 1121531563521802424) (lf 882782498147827724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 112163608428616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 945864779774967878) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7969939277134040809492) (lf 2056383) (lf 2056383)))) (node (node (node (lf 79791760533807327459983364) (lf 3359031) (lf 7748515317645549535288) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 85767544471580) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 122608700391487) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 801717702841434120) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3422724115) (lf 3244381) (lf 972886378143219782) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 13825065004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672078421) (lf 1004396185324437524) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028021) (lf 1062960569982205960) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537361547) (lf 688195) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1135007169977679926) (lf 1564859) (lf 1564859)) (node (lf 120410684874907) (lf 1004413779524010034) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 1098955282677628940) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813393) (lf 105557411594264) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876165) (lf 972888583004946506) (lf 1876165) (lf 1876165)) (node (lf 17249050817) (lf 8707628905994274553894) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 9002956955159259398182) (lf 286739)) (node (lf 100617059360903) (lf 100061195714584) (lf 100617059360903) (lf 100617059360903)) (node (lf 99739700883462732043010058) (lf 138552156323916) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098345) (lf 129749620490303) (lf 8121098345) (lf 8121098345))) (node (node (lf 42334217805837) (lf 3227973) (lf 7969939296925250109496) (lf 42334217805837)) (node (lf 133602945179827) (lf 918820091528314908) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998050958) (lf 111057050353672) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856913489) (lf 828753594659684360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 3285391) (lf 134148204068944) (lf 46732801155093)) (node (lf 8120639513) (lf 119858445107246) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 122605479460884) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 666609716033650700) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361549) (lf 79170474704912) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 12839492372788972978204) (lf 101162049593400) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304224719085) (lf 8707664924895688933396) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 7305793452179133595690) (lf 4630683653)) (node (lf 32438747504683) (lf 109956800512024) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 14362001492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 990910678095855704) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3490125) (lf 891820485338775620) (lf 3154255887)) (node (lf 1482931) (lf 98961684070444) (lf 1482931) (lf 1482931)) (node (lf 12396716465226405969936) (lf 134155384815624) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577896691) (lf 972875381952888840) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 3473785) (lf 5838659603) (lf 5838659603)) (node (lf 12550824091) (lf 117659824472116) (lf 12550824091) (lf 12550824091)) (node (lf 48933972287513) (lf 1004418176765280294) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445145505848) (lf 7231952416195958210572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 778273) (lf 9150503874056812068880) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 12885590080) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1827023) (lf 990899676537126980) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 882786897804951572) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 882803390479368242) (lf 13355835527)) (node (lf 164933992292364) (lf 14362001432) (lf 164933992292364) (lf 164933992292364)) (node (lf 59928820162573) (lf 136354072559706) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623227781164) (lf 1098999263142838335) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44531361898505) (lf 3539287) (lf 9002956971651933814852) (lf 44531361898505)) (node (lf 65424767508531) (lf 1116998268757737516) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929206034056095482002) (lf 972882532268441612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 945863679390810120) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054144109948558278664) (lf 3506559) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565599989916) (lf 7527172402059630149686) (lf 105565599989916) (lf 105565599989916)) (node (lf 50033349713947) (lf 972870984376451114) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 8707745985290935238668) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237135) (lf 138548129792016) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 972858890352525332) (lf 1958111) (lf 1958111)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 8707746009480191049784) (lf 5033271307)) (node (lf 12953444497) (lf 98966515908636) (lf 12953444497) (lf 12953444497)) (node (lf 1062970472097464516) (lf 14966128703) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 909804095508938760) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3162467) (lf 990902974870585418) (lf 10403094675)) (node (lf 3825655861) (lf 14630469676) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610133) (lf 882786897200971796) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513076) (lf 6979977224) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698111123) (lf 702640708586242064) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047669792) (lf 131953610063926) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8191345281055680184474) (lf 1004423675128807474) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 1062926485121990668) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 319523) (lf 119852807585816) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 9298276015816687157320) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274567) (lf 1004423676739420234) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 7231952430489609371686) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 6789203553321033809962) (lf 1204357)) (node (lf 126455515504774) (lf 1116992771199516696) (lf 126455515504774) (lf 126455515504774)) (node (lf 120410416455883) (lf 981897974504915022) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 134155384815696) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3162439) (lf 8117540271112959230008) (lf 86321394720907)) (node (lf 1089973376620331187) (lf 981870486714220572) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 44535523155985) (lf 14965932040) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 1062940778772611080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 9003002015344788996178) (lf 83418980840616371454885892)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798002144061571270) (lf 1099000914557960212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9150697582724241866934) (lf 6789149493632830849036) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506840682645) (lf 98965710602256) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139103053766813) (lf 1062972119954849848) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 828743700665794580) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1220741) (lf 3522845) (lf 891806191687614506) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 1117002666804314136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162635) (lf 16107044948) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 118754235899992) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3244369) (lf 8117477227315245695044) (lf 5301985295)) (node (lf 134702322573461) (lf 900819985864507436) (lf 134702322573461) (lf 134702322573461)) (node (lf 50033618214931) (lf 747674510333100044) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 882806686598234120) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 3219847) (lf 12282159239) (lf 12282159239)) (node (lf 16845856923) (lf 138550545711156) (lf 16845856923) (lf 16845856923)) (node (lf 12691760790363645214744) (lf 105014501376038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136905775325369) (lf 7748461250260765179916) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 188431) (lf 113259361976336) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 119859653066816) (lf 118211393167559) (lf 118211393167559)) (node (lf 942183) (lf 122608700686404) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 9002902902068126203924) (lf 2105595) (lf 2105595)))) (node (node (node (lf 891803995751956615) (lf 3359023) (lf 1062947375842721842) (lf 891803995751956615)) (node (lf 11142328850567594852366) (lf 16107044888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468941) (lf 138554572243056) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 129757338239080) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389081661512728588) (lf 3277145) (lf 8707854102468317904964) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 981894675969933356) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 76972794044428) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582258228) (lf 1062957271447273480) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 84628054252200188107194376) (lf 12080144436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138550948823196) (lf 7600977392753112088630) (lf 138550948823196) (lf 138550948823196)) (node (lf 104576584825608357357895706) (lf 93465468461098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 8117477196528920117260) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826959) (lf 900805692213133336) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 13422461000) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 1062930883168501780) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10403029131) (lf 3506491) (lf 891813888269008952) (lf 10403029131)) (node (lf 12886327440) (lf 8855256896282189807644) (lf 12886327440) (lf 12886327440)) (node (lf 8707854107422429315212) (lf 76972189384712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1062926485121237000) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3309923) (lf 990907372917112912) (lf 14161207443)) (node (lf 66524816023607) (lf 1117024657037197356) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327135043605) (lf 909808494965243924) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748852) (lf 1098993765584617480) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8043618171440365453450) (lf 864770297587499024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581241) (lf 9298276005921082507318) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 1099000916571226162) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 747678907372978196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1474692) (lf 138546786959384) (lf 1474692) (lf 1474692)) (node (lf 99135754527527676485877768) (lf 981896874993287244) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 828753597881057318) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 7305739408983605051434) (lf 1204363)) (node (lf 7046897703) (lf 900825483422728216) (lf 7046897703) (lf 7046897703)) (node (lf 120410282221707) (lf 117661569302606) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449960523) (lf 990907373118521426) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787525) (lf 3293511) (lf 990893080071340088) (lf 112709673787525)) (node (lf 1482805) (lf 119857237147676) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 118753631862792) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194349) (lf 93463857414152) (lf 16175194349) (lf 16175194349))) (node (node (lf 85771907383428) (lf 3195253) (lf 1098997064119681112) (lf 85771907383428)) (node (lf 136352328261814) (lf 105565196386356) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798001593970114710) (lf 828753595129593894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 747674509326467084) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312397) (lf 7527136352371890192400) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342661) (lf 9150485886046581620800) (lf 112713432342661) (lf 112713432342661)) (node (lf 138553297944732) (lf 909834883244310596) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980484317) (lf 828743702276407316) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1062942977796407338) (lf 1006706695)) (node (lf 128655344124075) (lf 13690830872) (lf 128655344124075) (lf 128655344124075)) (node (lf 42336231399437) (lf 1135039055815114836) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1062972122102333528) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892722831) (lf 3162451) (lf 972885277557784644) (lf 13892722831)) (node (lf 12416622741) (lf 1116992771199516716) (lf 12416622741) (lf 12416622741)) (node (lf 102158438020455122562727954) (lf 882782499154460684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 972878680487821320) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953542813) (lf 7379562420672666271798) (lf 12953542813) (lf 12953542813)) (node (lf 16644776150) (lf 1099000915765919782) (lf 16644776150) (lf 16644776150)) (node (lf 141303956054201) (lf 8707691942095406694412) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1319063) (lf 1134986279256752144) (lf 1319063) (lf 1319063)) (node (lf 118210990497927) (lf 138551351017536) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 990873288056635412) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677860873) (lf 3227955) (lf 9003074055346641010738) (lf 1677860873)) (node (lf 11745452175) (lf 1135039055815114776) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 122605479125012) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 1099008066416705644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805715085) (lf 3473755) (lf 9003074065242245660740) (lf 10805715085)) (node (lf 135801968320663) (lf 1135017065582231596) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 1098955282677751820) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 108858631045128) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107127827) (lf 1080977167783411747) (lf 6107127827) (lf 6107127827)) (node (lf 516155) (lf 9298077847537477845046) (lf 516155) (lf 516155)) (node (lf 138003542139083) (lf 1099000916034355242) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 972854491232206860) (lf 16846315739) (lf 16846315739))) (node (node (lf 4362346525) (lf 1116978477548142616) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 8043744296414825070664) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 111057050402890) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 7231889380094826070054) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13624270987) (lf 3408193) (lf 909828286778523704) (lf 13624270987)) (node (lf 131954281660560) (lf 105563585773596) (lf 131954281660560) (lf 131954281660560)) (node (lf 44535523139599) (lf 122606686879752) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943791) (lf 891794094777597960) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3260777) (lf 990910671452045392) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 100067235512366) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 945837291984273428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 120953259130888) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 9663873040) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 8043681238323460374586) (lf 565315) (lf 565315)) (node (lf 51133398229021) (lf 1004411580903374904) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619420) (lf 6567806583544469602324) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15302295684) (lf 900818886352863256) (lf 15302295684) (lf 15302295684)) (node (lf 118760746303684) (lf 1135019264605585484) (lf 118760746303684) (lf 118760746303684)) (node (lf 15503777959) (lf 122609640030288) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7748515307749944885286) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3178765) (lf 91266445082662) (lf 90119)) (node (lf 30239724199943) (lf 864791188308672536) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 122610311200848) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957921293) (lf 3547567) (lf 101162049732664) (lf 24740957921293)) (node (lf 92487031319406406267060242) (lf 109961632350236) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532684431) (lf 122608700391432) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1062930883167813640) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 3309933) (lf 1062970465587003472) (lf 29139004497941)) (node (lf 4362543129) (lf 8855337970971087274030) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415315) (lf 990873288258060308) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 1099008059235991560) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164980977407000588) (lf 8043483056850111528976) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 12482936890) (lf 1630403) (lf 1630403)) (node (lf 68725718491165) (lf 972882535221231672) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180253) (lf 6789203541226405904404) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 828755796904312874) (lf 4630585349)) (node (lf 1333122668064718856) (lf 1116998268757737496) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 8043708269824413548682) (lf 136353267253326) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095555379338) (lf 3244363) (lf 9003074058645175894072) (lf 918820095555379338)) (node (lf 1387172460663054356) (lf 900815587817930796) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 12396576851988690042896) (lf 14966128648) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 882803388063301640) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 113261777895476) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48934106505241) (lf 1004410480183771174) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950943288) (lf 6789203536828359393292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270363) (lf 918813494458548240) (lf 270363) (lf 270363)) (node (lf 1026932878448541828) (lf 9298077853035035983936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 7748515297854340235284) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3522857) (lf 8707691962986127622194) (lf 4764917767)) (node (lf 164929764409356) (lf 688152) (lf 164929764409356) (lf 164929764409356)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 122610311299164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892968591) (lf 3359063) (lf 7969939303522319876164) (lf 13892968591)) (node (lf 16443154581) (lf 105558753935404) (lf 16443154581) (lf 16443154581)) (node (lf 981902380672499858) (lf 122604942393356) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867109) (lf 891820483057057800) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48932092846101) (lf 3383707) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980123829) (lf 8855301946572114755638) (lf 16980123829) (lf 16980123829)) (node (lf 51133398278219) (lf 93464864358442) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315055288) (lf 7969876222341210996748) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269903) (lf 8855419019271705673744) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 1004418178912763974) (lf 1990891) (lf 1990891)) (node (lf 2023663) (lf 8117513229723985657876) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1138699) (lf 3424567) (lf 7969876246530466807864) (lf 1138699)) (node (lf 131403384971431) (lf 10469343260) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 107764958093380) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135039063399366860) (lf 828739301008310280) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5570207763) (lf 3277149) (lf 1062958370959196230) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 688172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133264076821) (lf 1004400583371014164) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205941) (lf 115454224498696) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12550643867) (lf 1597524) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 117659958689846) (lf 1564855) (lf 1564855)) (node (lf 138003407855771) (lf 97862910869554) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 972854492306014220) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12953329821) (lf 109955994976280) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745221) (lf 136352864600136) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 972888576562495562) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 6789203551122010554406) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 972868785957175334) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 981884780365135896) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 9150666036628746534988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161865) (lf 129749620613200) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 8117513249515194957880) (lf 81000833945388945089052676)) (node (lf 102816485367955) (lf 7896125283639350624284) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998018190) (lf 122609103093768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 91264834125832) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801187861) (lf 3375473) (lf 1099008059235991632) (lf 46732801187861)) (node (lf 106115288719541) (lf 7084369478396991160372) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1062930883168428052) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 9664036880) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 131953878499386) (lf 46734412161093) (lf 46734412161093)) (node (lf 12839492372788570325020) (lf 101162049855544) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 141304224719069) (lf 7231952420594004721684) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 882798990822244394) (lf 10000375941)) (node (lf 32438613270539) (lf 981894675969933336) (lf 32438613270539) (lf 32438613270539)) (node (lf 1679437) (lf 1080981565829988436) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 990910671653404760) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3490127) (lf 8707755023276515573828) (lf 5301739535)) (node (lf 16443154611) (lf 12080021548) (lf 16443154611) (lf 16443154611)) (node (lf 1728595) (lf 666609717040283660) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 97863514603528) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3506553) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 119858847760436) (lf 16845856947) (lf 16845856947)) (node (lf 66526426865689) (lf 972868785353195558) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955257345633878072) (lf 7305739392490930634764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 221207) (lf 927820693713305616) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 1116998268757901376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843877) (lf 1004423676336767044) (lf 843877) (lf 843877)) (node (lf 974943) (lf 8707745989688981749780) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 8707746006181656166450) (lf 11208417415)) (node (lf 1433647) (lf 14630469656) (lf 1433647) (lf 1433647)) (node (lf 59929625468997) (lf 138553095848026) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091627) (lf 1098999263142862940) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361882121) (lf 3178841) (lf 972885278631592004) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 1135012667535654956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076883) (lf 972854491702034444) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329300565) (lf 972885277557686280) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138551351525556) (lf 900819986669961270) (lf 138551351525556) (lf 138551351525556)) (node (lf 104576584825608357357961290) (lf 1004421475568648234) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 9002893890470824935436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564823) (lf 85764859985944) (lf 1564823) (lf 1564823)) (node (lf 44535120453701) (lf 8855365006862502707272) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1004423676470984774) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 8707836061681529323540) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2885804043) (lf 3391803) (lf 9002893914660080746552) (lf 2885804043)) (node (lf 16174817455) (lf 8855247889082935050268) (lf 16174817455) (lf 16174817455)) (node (lf 990904631520952460) (lf 12818645087) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 76971182751752) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3195235) (lf 111057654382666) (lf 12013707411)) (node (lf 31339772813337) (lf 16107044908) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327672045637) (lf 1004410478975811604) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863540) (lf 129749620490248) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12550627467) (lf 79167790186512) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253865320504) (lf 136351656640566) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9224371956933029675162) (lf 97863514972210) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019293) (lf 9003074034455920082956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 352291) (lf 360472) (lf 352291) (lf 352291)) (node (lf 48933703852041) (lf 927853679062138956) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 111057654505546) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7453313359374526644262) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3490065) (lf 8707664936990316838954) (lf 1597573)) (node (lf 126456052375686) (lf 1135007169977434136) (lf 126456052375686) (lf 126456052375686)) (node (lf 129206509478091) (lf 13825114190) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449976939) (lf 972892981051457618) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 3211591) (lf 972878681561825336) (lf 112709673787531)) (node (lf 1089971177462849682) (lf 10469670940) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62127843434569) (lf 115455096930312) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323242064) (lf 828755793682972680) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 99516339626131) (lf 3506545) (lf 1062964968028962898) (lf 99516339626131)) (node (lf 105565532897460) (lf 102266661453876) (lf 105565532897460) (lf 105565532897460)) (node (lf 8191327264458147414166) (lf 860280998456541222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 10805813389) (lf 7084369458605781860368) (lf 10805813389) (lf 10805813389)) (node (lf 97926681115941660810297348) (lf 900825484228100160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139103053652125) (lf 1099000916973879352) (lf 139103053652125) (lf 139103053652125)) (node (lf 139104664527069) (lf 7748461254658811691028) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 909820590197129258) (lf 13221666949)) (node (lf 102816082649227) (lf 1135017065582231576) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388921869) (lf 16643981396) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722712109) (lf 122610042863704) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9731956875) (lf 3260753) (lf 909834883848290372) (lf 9731956875)) (node (lf 1515701) (lf 918834384642424876) (lf 1515701) (lf 1515701)) (node (lf 102158438020456222141603906) (lf 1004393985764278284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 909828284765110280) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 3375485) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 7527109351664846848054) (lf 138001260109995) (lf 138001260109995)) (node (lf 136903762043081) (lf 1062940778773078054) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283609) (lf 7969822179145682452492) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778263) (lf 9664364560) (lf 778263) (lf 778263)) (node (lf 127007486189767) (lf 8855419045659984740416) (lf 127007486189767) (lf 127007486189767)) (node (lf 942187) (lf 1062957271447494724) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 9002920916466635718676) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13745036271623) (lf 3408175) (lf 1098976173398556722) (lf 13745036271623)) (node (lf 11142328850567594819598) (lf 16643981336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 138555109113976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 134148204068959) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389081661512728584) (lf 3359067) (lf 9003002007648207601732) (lf 10035389081661512728584)) (node (lf 135802102669479) (lf 13422362668) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 122604942589964) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 1098986069003108360) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 138551351476380) (lf 918834385179476022) (lf 138551351476380) (lf 138551351476380)) (node (lf 121510733439179) (lf 122606955855914) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 909804097522712588) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627507527822) (lf 918820090991050776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852103) (lf 1080973869248577608) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1062972120894373958) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 1098959680724336660) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11476770955) (lf 3522875) (lf 909828285167910968) (lf 11476770955)) (node (lf 16107700398) (lf 9150404801462079504412) (lf 16107700398) (lf 16107700398)) (node (lf 1062970472097415308) (lf 122604941836296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 1098955282677071880) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3342691) (lf 115455700910160) (lf 12013756563)) (node (lf 3825655833) (lf 1135043453861691436) (lf 3825655833) (lf 3825655833)) (node (lf 102762974708232082422267924) (lf 1004413777510744084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147507) (lf 118754235842568) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286173) (lf 900799095143333904) (lf 1286173) (lf 1286173)) (node (lf 1581217) (lf 105565599039546) (lf 1581217) (lf 1581217)) (node (lf 51133398294605) (lf 882806688410271800) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 7748380189865518874644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1867956) (lf 900815587817930776) (lf 1867956) (lf 1867956)) (node (lf 99135754527527676485861384) (lf 13690896460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 1098989367538212938) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 8707691956389057855526) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 873778601320824964) (lf 3326229) (lf 7453313361573549899818) (lf 873778601320824964)) (node (lf 7046750217) (lf 918839882200645656) (lf 7046750217) (lf 7046750217)) (node (lf 129207314800843) (lf 8855401038958056620110) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 1004423677276291154) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479126669) (lf 3342663) (lf 8707854095871248138296) (lf 112710479126669)) (node (lf 31339638579221) (lf 9150566931048665137180) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 122610042732552) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248952557) (lf 972870983906312200) (lf 17248952557) (lf 17248952557))) (node (node (lf 98966516703378) (lf 3277173) (lf 9003074076237361938520) (lf 98966516703378)) (node (lf 136352328261812) (lf 109963242962996) (lf 136352328261812) (lf 136352328261812)) (node (lf 1777753) (lf 860288695038050342) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 747674510937079820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 105562780467216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 9298059838636526469184) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 138553297830044) (lf 1004413780731969604) (lf 138553297830044) (lf 138553297830044)) (node (lf 9445872513900345131228) (lf 8707691946493453205524) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 128654538793098) (lf 1080976068271767576) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132458688525) (lf 119861129461846) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930605) (lf 1098997069152944216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 3195219) (lf 990899676335702084) (lf 11745222795)) (node (lf 16443187381) (lf 1135007169977434156) (lf 16443187381) (lf 16443187381)) (node (lf 102158438020456222074355730) (lf 891789698409218060) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 990893079265738760) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143619751945) (lf 3473789) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980123835) (lf 7527136373262611120182) (lf 16980123835) (lf 16980123835)) (node (lf 136354006221000) (lf 828755794152849450) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284696) (lf 9002839847275296391180) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1319055) (lf 8043744265628499492880) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 9150666030031676768320) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 81370840432660) (lf 2056439) (lf 2056439)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 7305793459875714990136) (lf 40133852274697)) (node (lf 16040452267) (lf 1135043453861691416) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629963) (lf 105013293342740) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416036) (lf 666609712007053320) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 87970662170764) (lf 3490139) (lf 972886377069412422) (lf 87970662170764)) (node (lf 7010591510958326464662) (lf 112155823800364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 1099000914021089292) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320629) (lf 1062958370958917640) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6107127819) (lf 117653516222499) (lf 6107127819) (lf 6107127819)) (node (lf 516151) (lf 113261912113206) (lf 516151) (lf 516151)) (node (lf 121510733373595) (lf 882803389875388466) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 990868890010124300) (lf 16846315707) (lf 16846315707))) (node (node (lf 2214797329) (lf 1134992876326060056) (lf 2214797329) (lf 2214797329)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941733) (lf 122609103142986) (lf 1941733) (lf 1941733)) (node (lf 8657969217) (lf 7305676356389798494246) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11476885643) (lf 3440961) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 16107700368) (lf 8855301932278463594524) (lf 16107700368) (lf 16107700368)) (node (lf 100949364644900102929465358) (lf 101159298072584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 81369229328392) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3309929) (lf 118754235842640) (lf 1220629)) (node (lf 35737953542169) (lf 102266258800686) (lf 35737953542169) (lf 35737953542169)) (node (lf 103366625961301253300994070) (lf 1004418175557320724) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 1062970465587003400) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 1116971880478343184) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581699) (lf 109963645616186) (lf 581699) (lf 581699)) (node (lf 68725718605853) (lf 101160438980664) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227553884) (lf 6789167512429386874900) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1368103) (lf 918833285130780696) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 8043744298613848326220) (lf 13490503876) (lf 13490503876)) (node (lf 1108016365720617126) (lf 118760074313808) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326211) (lf 8707745999584586399782) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 1062940778772955174) (lf 155655)) (node (lf 56628540137479) (lf 900819985864507416) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979639883) (lf 131955086458956) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642341) (lf 6980100176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 3178821) (lf 1062950674377605176) (lf 42333143965709)) (node (lf 102816619602099) (lf 8855337961075482624028) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998051014) (lf 108858027065352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 1098959680723648520) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 3342701) (lf 1098999263142838352) (lf 46731190542357)) (node (lf 8120705081) (lf 11677630510) (lf 8120705081) (lf 8120705081)) (node (lf 119311441748119) (lf 1004423673115541524) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 6567707499954620760076) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164982626875768844) (lf 85771570872336) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663171) (lf 1135009369000935482) (lf 1663171) (lf 1663171)) (node (lf 12839492372788973043788) (lf 1004421476508172344) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980599021) (lf 801722102901522452) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 8707691958588081111082) (lf 1409392645)) (node (lf 162734700691464) (lf 1135012667535654936) (lf 162734700691464) (lf 162734700691464)) (node (lf 8634004080183119200394) (lf 138552290541646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1098993765584724050) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095354028164) (lf 3260747) (lf 891820483728162884) (lf 918820095354028164)) (node (lf 12416622771) (lf 918829986595848236) (lf 12416622771) (lf 12416622771)) (node (lf 101553901283135817486237712) (lf 129749620613128) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8255332403) (lf 97861903990792) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 3424633) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 12080283700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426882073) (lf 1004411579695415334) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 801717704855011340) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270359) (lf 7896125277042280857616) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 1827035) (lf 972885278027612228) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 7969876226739257507860) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 164933992292394) (lf 136347495596056) (lf 164933992292394) (lf 164933992292394)) (node (lf 59929625501773) (lf 9150666042126304673878) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824881924623630434348) (lf 1062970465587028060) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7600842263877932630150) (lf 3424599) (lf 8117513256112264724548) (lf 7600842263877932630150)) (node (lf 1499191) (lf 981890277923356716) (lf 1499191) (lf 1499191)) (node (lf 1089988771729391762) (lf 945832893937762316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867093) (lf 909834881834975240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 48932092846089) (lf 3408255) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980123805) (lf 9150449851752004452406) (lf 16980123805) (lf 16980123805)) (node (lf 67626206978123) (lf 1004418177033715754) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180837560) (lf 8117450174931155845132) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 9150503904843137646664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 972886377539240006) (lf 1990851) (lf 1990851)) (node (lf 2023647) (lf 945837292588253204) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006739467) (lf 3506487) (lf 8117450199120411656248) (lf 1006739467)) (node (lf 131403384971407) (lf 7527055294175667142684) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 118760074371160) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 882782497342062600) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3318163) (lf 1098987168515031110) (lf 5570453523)) (node (lf 1515577) (lf 136347495596076) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 828743701672427540) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461493) (lf 118753162035208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 119858981978166) (lf 1564847) (lf 1564847)) (node (lf 138003407790235) (lf 972882534818578482) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 990868890815528972) (lf 2072701) (lf 2072701))) (node (node (lf 12953329809) (lf 112155286667288) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 1004421477716131914) (lf 7449944167) (lf 7449944167)) (node (lf 17249018049) (lf 801731998506172454) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 990883184466690086) (lf 1106053)) (node (lf 100067236438150) (lf 12214255640) (lf 100067236438150) (lf 100067236438150)) (node (lf 99740291233316286277107722) (lf 9298276018015710412876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121032777) (lf 129757338239056) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 945857083797553208) (lf 81000834017446539126980612)) (node (lf 133603213631667) (lf 112160655638556) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 5369225224) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 972868784883023880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 9002984000946279481426) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 7379517383576880857140) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804116164759) (lf 1062972117538930708) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345243) (lf 6715425569931664982032) (lf 14832345243) (lf 14832345243)) (node (lf 97926681115943860034904130) (lf 136351925076026) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139103053766861) (lf 122607895380024) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224653533) (lf 7305739396888977145876) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1155205) (lf 3473693) (lf 882798992432857130) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 13422362648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 14630469716) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 1004423677678944344) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723147) (lf 3178833) (lf 9002902928456405270596) (lf 5301723147)) (node (lf 12148170901) (lf 837769590141796396) (lf 12148170901) (lf 12148170901)) (node (lf 50033618231379) (lf 1004384090159480844) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1062947375842476040) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3539321) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 131953475846196) (lf 12550758555) (lf 12550758555)) (node (lf 66526426767385) (lf 1004421475300212774) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905775554777) (lf 7453313345080875483148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 221199) (lf 7896134284241535614992) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 1135012667535818816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876645) (lf 107764958167108) (lf 876645) (lf 876645)) (node (lf 909407) (lf 9002893894868871446548) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 9002893911361545863218) (lf 13355901063)) (node (lf 61026049777679) (lf 1080983764853276696) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458639373) (lf 9150666044325327929434) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057873101) (lf 1099000919389798492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10035172900632860393480) (lf 3211609) (lf 9002983993249698086980) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 918844280247222316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 1004421473555382284) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 990899676335603720) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252196339615170568) (lf 107214463991860) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1135012671697354908) (lf 9150485880549023481910) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 104575551798932480008470554) (lf 990885382885965866) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 891789699013197836) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826967) (lf 819740897712504856) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 963880277192114248) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 108858631249990) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 9002983966861419020308) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 5033517067) (lf 3440955) (lf 891813886658396216) (lf 5033517067)) (node (lf 16174669969) (lf 7084369465202851627036) (lf 16174669969) (lf 16174669969)) (node (lf 1062962225558880396) (lf 129755190755423) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110620845065368920025317422) (lf 972854491231649800) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 3228003) (lf 1062960569982255178) (lf 14161191059)) (node (lf 4362543159) (lf 16643981356) (lf 4362543159) (lf 4362543159)) (node (lf 51132995510293) (lf 891794096455729172) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498612) (lf 134148203872264) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14698111115) (lf 810727101253746704) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 138550679928886) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224371956933029609626) (lf 122607492726834) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558125) (lf 6789149498030877360148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 417827) (lf 131948911886360) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 113263388508236) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 122609103339594) (lf 7449927719) (lf 7449927719)) (node (lf 3195139) (lf 828753596270444582) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 9002812842170206535722) (lf 1138823)) (node (lf 1035927981531652230) (lf 900822184887795736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455051) (lf 1080977167783460942) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 972892974609006674) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093899) (lf 3227975) (lf 8707836081472738623544) (lf 112710479093899)) (node (lf 1089973376486105234) (lf 1080949679992766492) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 44535523123217) (lf 122609640030216) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323209296) (lf 882798990016725000) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 99516339626117) (lf 3539313) (lf 1098993765584797778) (lf 99516339626117)) (node (lf 1116998273120780468) (lf 7379562419573154644020) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798002144061571222) (lf 860285396503117862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 7305658327697637818380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506840682637) (lf 7527091316375616405520) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138553297944780) (lf 891820484734795844) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980549869) (lf 7969822183543728963604) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1613957) (lf 3440927) (lf 93465468338218) (lf 1613957)) (node (lf 129205167055019) (lf 112155823800344) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458688581) (lf 16912449620) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478765) (lf 1062968272133914712) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956871) (lf 3293521) (lf 8707773037675025088580) (lf 9731956871)) (node (lf 12416622741) (lf 981884780365135916) (lf 12416622741) (lf 12416622741)) (node (lf 102157552558725185994768402) (lf 765688908842614796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 101160438923272) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 3391869) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 102266795671606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 1062972118746890278) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283577) (lf 8117396131735627300876) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 86441664369572614215221262) (lf 1080943082922999824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 131954281152576) (lf 113812943986823) (lf 113812943986823)) (node (lf 106994141370981130044981282) (lf 1062972120760156228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 945837291111841812) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1677795335) (lf 3457327) (lf 972875383026942002) (lf 1677795335)) (node (lf 91277957943849737030778894) (lf 16912449560) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793849541) (lf 9298276037806919712880) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091597) (lf 134155384815720) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10035389081661512712200) (lf 3391835) (lf 1062957271447568452) (lf 10035389081661512712200)) (node (lf 100617327796375) (lf 1080973869248479276) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045651) (lf 1062926485121916940) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 108857020432392) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959660571) (lf 1135019264605519907) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 1062942977796333610) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8707773006888699510796) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830105) (lf 10469212184) (lf 2214830105) (lf 2214830105)) (node (lf 57729796874311) (lf 1117002666804412488) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1098987168514957382) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 9003074038853966594068) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13624254603) (lf 3350935) (lf 7969903268128231079992) (lf 13624254603)) (node (lf 16107552912) (lf 9297978754052024352796) (lf 16107552912) (lf 16107552912)) (node (lf 1695823) (lf 81370235961352) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 828743699054886920) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3178857) (lf 1062964968028782672) (lf 14161240211)) (node (lf 8120639543) (lf 98967723868206) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 81370236452884) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 1062968266563715080) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 918813493921251344) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105537) (lf 9150449853951027707962) (lf 2105537) (lf 2105537)) (node (lf 68725718605909) (lf 1004410481391730744) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 8707610881700160389140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1867908) (lf 11677319192) (lf 1867908) (lf 1867908)) (node (lf 119310502125765) (lf 1080976068271833164) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 9002839861568947552294) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 828755795293700138) (lf 1089541)) (node (lf 7046897673) (lf 981890277923356696) (lf 7046897673) (lf 7046897673)) (node (lf 120410416439435) (lf 119860592590926) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 115455701016658) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3424585) (lf 9003002001051137835064) (lf 702640716170477700)) (node (lf 64325255864371) (lf 131951865233436) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843418129) (lf 120952655151112) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 93465468026888) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 98966046916740) (lf 3309941) (lf 1062970465587101788) (lf 98966046916740)) (node (lf 1531963) (lf 918833285667848244) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1004403883113906214) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 8707610877302113878028) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14832345237) (lf 7527172381168909221904) (lf 14832345237) (lf 14832345237)) (node (lf 918844288368394372) (lf 112163071557696) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1826911) (lf 107758515519556) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 9002839851673342902292) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 828760193340211250) (lf 4764803079)) (node (lf 128655344099466) (lf 1117004865827602456) (lf 128655344099466) (lf 128655344099466)) (node (lf 59928551710733) (lf 8855419057754612645974) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1098997064119607384) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706443) (lf 3227987) (lf 107759119499332) (lf 13892706443)) (node (lf 1482901) (lf 12482723884) (lf 1482901) (lf 1482901)) (node (lf 133605361377491) (lf 1004411577950584844) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 101162049536008) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188949) (lf 3506557) (lf 31338296188949) (lf 31338296188949)) (node (lf 12550840477) (lf 864791189650931766) (lf 12550840477) (lf 12550840477)) (node (lf 136354006221000) (lf 1004403883382341674) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153058410315284664) (lf 7305793435686459179020) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564833) (lf 117657408552976) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 9298239982621621616704) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876163) (lf 1004413780866187334) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 1062930883168305172) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4899086345) (lf 3326259) (lf 7453367412465659838520) (lf 4899086345)) (node (lf 11745419407) (lf 810733698323677212) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 105015306608690) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218402152652) (lf 747674506507681800) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 3539291) (lf 108858631127110) (lf 1204243)) (node (lf 9076653869361651925158) (lf 13690830892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135158293) (lf 860278798225293332) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576181) (lf 1098987168514752520) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107389979) (lf 117653516222531) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 12214501430) (lf 516143) (lf 516143)) (node (lf 138003542139035) (lf 1004410480989077554) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 76972793921548) (lf 16846250203) (lf 16846250203))) (node (node (lf 4362346521) (lf 98959536521240) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852101) (lf 119860189937736) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 945866978798223434) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 765703201487142950) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13624369291) (lf 3473729) (lf 9002920936257845018680) (lf 13624369291)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 122607894986760) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 945837291111350280) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496403) (lf 3178861) (lf 1062968266563715152) (lf 15944596496403)) (node (lf 3825639449) (lf 9150449847353957941294) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 972882532805312532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1098999263142838280) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127537679366701088780) (lf 6641530507245635469328) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 8855337977568157040698) (lf 614467) (lf 614467)) (node (lf 68725718556749) (lf 101161445752888) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020102025498824900700) (lf 7969759133148945661972) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 3691372583) (lf 12080021528) (lf 3691372583) (lf 3691372583)) (node (lf 118760746303684) (lf 117661435084876) (lf 118760746303684) (lf 118760746303684)) (node (lf 66528037642343) (lf 118753631862864) (lf 66528037642343) (lf 66528037642343)) (node (lf 3416479) (lf 9002893904764476096550) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p33438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1784375481b91ce206a8ebc02f03e5475618586d4a3a700bc0fd51d18bb21e5c37551cf8f321bb28e6c37b089e05ec8b887f52397224440ec877103947263df87b31dff177434f4ef1806e07da767cef11dfe136c76751c78b82170c3b251c58b7616f43b2513b8bf644ea8e1c10d03014706335835f0156094a8dfc7d706dd46f616291a4a3770dec22185d5072546ae03491aaa373216440c51b7a2f21f7c3e751b5870a16ac2d483c8a367050c275811090b324c442c51b1a36218f431f8c0aa3632b7c31d8af0a35f0aec8d2c03303f1468e05d80dca343172436d865aa33f03e426542cd86ba0b328cac0250726018c3a3c747111146360128392a3130e1402580c50791461e0288261042543ee85d844d21f53d6e85d84511eb5460603b842498271304609517d8b52199400e816103a9214e4a28852a2f706fc0e880dc905724e441551798eaa1d4c2e440a98c4e1a0a052c0a5002202a28bac077084d43be87790c1220a42c2877d0ef087610e47b050efa1de11447a85167835e034a882c43f08723d0a245c5ab018a122a845c077085141de7648eed08a239b25eccbd92182113c7b04bd9889a114c7a14bd59eba441422890bc967b00bc0fb490186ba07fc335825503660b3a462c3630ec2211e33887ce903f169c1b187630f9d20062db91a50c911fd615084f301c6044a3f6c30505ea2cf23a3c9331001150e84a8ebb0fea150c83b837f0bc2172c2f185dd20ca425c1f484390726221c3f688eb0e8e207c10e8ff1108e240483885eb118a4682480c5bf0b72014420183c6918b16ec2dc81ed03de408c820825904760a1c1084847a13216fc2de86a3233e463240fcebb0bc641941f487f50a8641dc1bf85cb0bba425c21c8393110e1fb4423881f043a3fc240fc1f3001e177484b86170b7207cc1098013005e093412c91951e6a408c035917d045d1d1e75d85e320ca0fa43fa854320ee0dfc2e585dd212e10e41c988870fda22ec42386170bc242642de85b91b0a361c27b8747103e231414b8295063e04dc388851905c601448c0902300de46548d18232918b0aac3a3481f81be467c07c908b09b612e23a3cebb0bc641941f487f50a8641dc1bf85cb0bba425c21c8393110e1fb447585e1213216e46c29041230607bc35291a10bd617b4838913b1fe11d0e3a387b50e851fd601287f48a87150c1bd87f48fef1f843ce45438a861fd62f190648a8745d475d85e12132172c2df85bb07160fa48c3888b111a1fd43fb8901123a45e42a19093103e10a421690810bba425c23a87750d1e00bc32185b523321b5a40fc5430bc242648bc8ebb07d20e2c2ee90932132425c3ba908108061a3c5ec8bd50fc21d5c3ce47f1918a251440f45438bc242648bc91751d760fa48c388890fe222c444387ed11760e2c8c485430aaa459c8458f970d4612ec06f80e7208246bc84084031782110c8bd51af8b2200cc1578120a31345d475d85bf0b7610a4215842d08ba117c23b909721023cd4066868f094d45e627984ed09b63e5c849908b01de45e28c3c5cb0b7e16ec1c98395085a13b426d9187085145d675d85e12132172c00d80771e6a00842f1906506f60fa48d79175072a46248bc9092a35f45ec44587f5100e3aec03b8f350102408c8be8065235642028d6c77508a619228d5c0210896033404751a99126221a8c4c44f086e46228bcc5bf0b7a136c8bc519583da07bc8ca9022a34f16dc8d2c8ff126223aa8d1c24d042546861bf86170b6d467e35186a5211603e4820519d8eea13c436b519b8c32090c3225199853607ca8cbc32f03a946568c09040a3270e4c32491919116463e4908900a31b131c845518b8b7608f28bbd177108d462683b80771e69461e8498555211546163fb891d0dad460e388813705c146062de82ab22ff0ca414b517d848645ee2ee9096a2f3422c2aa84c8914322848bbc931110d45d61bd91711f2e006c008838f072613b401490931e6a45ce0ce811aa2e3175c01584f3072d45be2e385bd22db11941d2516b89be039408951698e2204dc28b51678a86155484583810d46039425d5165914224c4402516382521be48b0c1510e56457e41388e9125945761ae81270df60b3c3958863128a248a091c7570ad9047609180130239456e03a809e8c970e1c8ad46478c9616bc323515b8c5e0204213515985820ad47cf40eb80ea096411e40e981d603a40ea515790b224c448c448b8d02122a1cfc383073d4556027801ca2a716ac245489b91ce226a8a0d141108d454649888a0a29f0e0c1d248938fda224a42dc38310b545364988846a2970dcc18e48c18fee23028a4c463074923e63f888f8a28f0afc0f948958fe222528a2c2bb03e5450e4528921117d0e8e1c183a2a28324c447f483f926620fa454c5e30bba435a42dc5df07491ffe3ff882b02f91fee3fd88a89093216c49088489027244c409513f83c602640d14665826204d400e46618cca16ec330412f826604bc00e513d8eae059c2b6513b80a2085289cc5a70826122a89bc86b128a24d21b8c35906e11bce04280ce8ddb1bcc2de86eca26b1ac414a5133a266419c21d9078a26710f4227905ea26344c483e845120bd44c621f843b20d544be1e883e907ca3b62896c49517dd44ae24e848f136544a624d84911795449e625851f18794496018845b0749) (ReplayFast.packedGroup 6 0x15428d9c09d034546b6447883aa35711d423784130b3546867428f9d043e3f4a3fcc7f9107546760db88f4a32b034c34a8817902e245a8c9c675091946362eb921e8b6f242c2db51638cea1a7a8aec3b30a31449e4358324a20b03e435d8296a19f17648d04bd986f6464a5eac51f224d2d1e1bd9194940b149c8b1494d9f4e433a4a5c5a1240d252601191b2928f0be48ae49458ba646724a1c5d3235924e65ec8bd4926f1684909493388a24772423c02523c91d563aa8846874b0e1c1d2493186be47c2494ca05168d24861ac91be92270dec8ed48e986f64632473c02b2399237612191aa910b10cc88247f580561fd2129c35f04a508ce0f68232845f07b4117441186fe10421d5c37d07550ec61be83b0859f0d74167425586be0952206c37f0819095e1af825684a30d7c128428583de0a12141c1ef05050dbe1ac836e86db0d641b6436b86b20daa1c9c37b07250e3e1bd838e872f0dec1cb44b9870212e21d6c37d07590ebe1be83ae896b0e0425a44bd870212f225bc381096d153e2d0854e8aa716842a9447d8b4a11f22a6c5a10a9920de4428836910722144414875910a21d2434c88510d121164428844902f221440b41b791d206da418c8e9106122ae47488aa915b23a4456487791d2237240ac8e91029209e4748826801b21dc006480b90ee202a401c8771005217e43b885e8ff3239c3fc48b791ce22da404c8e710112446489891090af244c42b485192262142421c9131085230e49488c290c324a443048c79252231a44fc929113d247649c893691af24e446b486d927221b2427c939109d23c64a288f091ab251446a486b928a21aa431c94510c5242e485891c91cb242c47248d39216234a471c92111c522ce49088b2914b248445248079242201a337c9330cdd233e49988ce916324cc45848eb926223aa3f5c9310fd522ee49888ba8f6325343d84909928e1ec247ac94b0f6123ce4a487b091e3250c3d8466f921219ba2dbc8f10b6d23be47785b691db23b42db48eb91d616da41ec8f50b6d20ee47985b6836f20ec0db4839907206da41bc83d036d1ff641b81b6801b1ff400647f98ff200323f9c7f300191fbe3f7800c8fd71fac0065227806a453a192c35b06490c9e1ad83268aa316842a844fb8b4613ea27fc5a309fd13f62d184fc8a03168c280512d893644b2205c37f0815103e1bf840e88130dfc20444bb870212ea7e1c3831f85048e2d38122a2db0e0c8b6520587064812900c389240146061c39180a33f1aec8cf508b870e422a8b8c37b22e145d61c39174a2df00c48b7513d8b2644f28a2c033228909a61b38268a24b0e1c89243a187060e822b4c5a70ad10e761c1839c88570e1c2154425870e1092211c387084512262d58488890f16ac243448d8b56123216fc36505bd0b8e1b282e285cb0d9417244c38712130a19bc363066d132e1c484ca898b0e2426243c7870a0f1a28dc5a90a3514662d485188a2f16a428b42dd86ca0b72170c36505c10f261c283c8878b0e141e243c1870a0f021e1c3850785109e1c3842688530e1c21444c987121322289c5a90a2514562d48514a27319d489c45718b4e15c22b6c5a70ad915ae2d3856a8adf169c2b740c1870a0302912c5dd167947f61c491fca37b17848de51698b5245a28c1c3652305216e01a885aa373038c14091b90225488e0cf811c904724a441146f383b2021437981af02f9461e2fd9186906b20d40db522180560e52420c9291081232647488c890cb24a4432521f8daa48761ca921b911e247a7ffc0e324053dc67b88ffea433096c8fac0790479452640d891ea18b17e439f4fc38bb645222dfc64d0ca61722091c16f0245030602885fb079102f606080bd00390e561bd8394802b00542df81f69f4f3e9c26884eb09ce3e927d3cfc309be136c7d34fc39f8613cc8624f759eea0c148fa4ffb860a0bbc4e74f7594360bd459d44c78712131a7b8cf711eea13cc7fd4f7189be136c7b852178b7207da863c4df218d485627984df219120ce4428832a427057c3a884af0aa1147e296851f1495484633986710b91249e4948926940b0c2c17b83071409483e12c823a9de3178c778511390b2221a867cfaf219e134c86550d59fa2435426e9112a41b1ed43de879ca4070dec015811123960e52263c6bb098d2d1e5a39202a01716a438683b90a313ffe7bc900b09ba3ffa905cd131c5213746dd44c781f2131a4dcca4700b626e2904c5791895481e0ac84af0a9d45b6018916c874b115c1d24b47860a0bd45a35205806e0e92901ca1305de2892893d127095e310a900c0ef099147fe2d4853aa3fb169c2d484c2a3f717e42fa87ce850307bc14051f9871203bc26348478fc2211a8fbc389098d47d650382ef143547ce2ee81f6a3e302ac12a51ef8c5e020411f4805900a08c2104c1eb007a08228f6c67f0cf617221c8c37b072108c60f6806904612a0e4cf8a83010a2b3a8f5d1eb219a0f7485451d9848647628f5c3e907a6438a8f4c52f17b9479e293852517c93c36786814702863c22786cf3502823c328f2c3e90ba20e52859c449088a10d48594805a29a20128f1ce951efa050c8114119806604628f0c7bd0f661d128efc7d50ef5477601491db8baa0e5a8ecc4510baa18641bd81ed00d200a41189177072d223e473888e83f3178c01b81f88dd7)) (q (ReplayFast.packedGroup 6 0xeba9a7c5e316794d36482880926694d2e35785c8a663032405047478e8e0e5240dd33110354d1e44d883aa6630d941b39331268d4d262e08662a68f0d941b3820f268b003c0fb53438bb21ba42e2865aa68316e42e0865ea67f457c0a6533d87fa14f299dc5d90f2a1ba299cc90b0da94cde2aa84c29fff13cc7ff533580d2023a120c62f01020902999c8c911e94cc62dc8210a65f1864475532d8c3a1032995c00f229d4c662e782a126314ca64608898a6331a9498c5327a2562f2c24989a2a64b17ec0288216a647188c84553218e2a15021d5c5eb07554c7e2aa908aa63b1e6c0d08350a63705ec54a53198e3613ac36a4d398bbe45b2699c867104e0532690c467229d34761b1836106a10a661b1836501f21aec14c4d178c46196a68ac031229d337e23383a096ef2ef417c8b4490374c5c40d4b0d8bc207da57fc36306ce4c1240dd3191a3a2c341b187bb0f920d9c1b082c11a724c6c40d8d330e7e1c745bb8aff04563454658c23b047216ec00881f6903734cc6588b0d057e337c01382c11a720aac68b93191a3a0a6c2e7881b09e6348298dcb0d058234e498c8d1d06ca4c6c98e8d330e3a0bbc55d531da63234741b2836115960bdc558531b961a0b0498c87bb0f921cfa98cc2b5161934867788d20a62f1f343dd836706c209d4912869ea4e30d8c1b3927090371a9407193170502217442c881b1232044418486d4a62f0bcc1789314a3ab1a9407193170502217442c881b12324754088531785ea0bdc98ac11122921b52989c19b06954c462ee91d2a61f01a404853098d5e1e54378530786c60d841a6530580ea08e2981c5db08c60e721d8c3dd0bd600fc1d853018a0647e208fc0ef023d2c5e58789fb05e22c5a586d28f25fe345c0fc8d21261e4c0c1b283611a724c1466f9309005613cc9838b0d0d4a0a0442e88591036246408886d506124c02983d2ff0542345a982cd3906c60d941b092b9260e345c14f8d1d260a0c5a987cd330ba207e4690530386ca0d8418a9302a61b1a9436a530986c60d9406f80e30522345a981d30306c24c2468e530b8d5e4802984c2ef05ea27e2983cd3906ca0d84699930516620c5c38e8d1ca60b1eec1b287c906c20c5439f5303a5fe345c1b28361260634e414f9300a6074bfc68b836506c246f466f829d26030c5468e52ff86c60d9414982910b7a004c0fd52fd90c621e2919c1e124654bee5f18bcb0932268a35ac6b90d694be63a7877ca5ef1fac40c8110a5eb070c2b852f3a2a6123420e924ea5e301ec038846ea5df1d1c1c8515583aa4b748aa52ed82ae1d3c19252eb8dfe04b416752e9845649ca144c12f003a0a2417052e3a5c646c457652e78afa15e461b52e585f2049c37d82cea5c746c46298641180d47a68f490a10e3e448a8f4c71b0e4242928f3c5270a5a30aa291d1e714aa28bc2918a4aa3cf479c8f48c42a3cb182c8f24b7b8e9e2dea970c63d0efd4b7e09b851aa5bb03dc07981d495eb18fc31d8af4a5b727cc31d89eea5b318fc52d52d79392124c61252d586c605940ea528b818619d494552d382ce10642b75295847a19e494a52d198a2272424c8c24a59f1a04062848ca59b486c36842cd825a0b32965c2af23494b26193886d10f54b1e03a884d8c4a08f2129c66b04560924426885110a621fc12981a9246d154e3a88552a58b2724628849f18114b0e35886eea58305642bc91c2a2cf076440a883122cd20e641c80d2a3b7476c0be52bf8c5a08fa95ec74d0ef94aae9558180a577177432e52b981da0a42954c1370a3121a643487b0a38308ac8e092a9064d0b3637f82cca56f106c0b7856ea56b104c959c7b30f6e4ac62b792af838a454a5c5c74f0e9a2e2a956d25103054aae4188872a55321b442a525382ae1d3c9298182a54f208c3fe52a5a4a21dea951c02d013d4a860e2856ea53f202c448529da45a0e4a94dc0311f854a661d98486a52f208c43e836ea52b18bc8a9523d8eae48f2949c82b03054a4632b869ea51f17840fa528d83e607d4008918aa5170edc246528987660fe20bfc10702fd4a1e257854ca50b0dc40c188311101058e04c917c82c305840b1801ca5071abc8fc48178c1a017c349881701ad20e64098838a503192493fc80b120d49f638487ce88fb19b423e46b58d6a1f3a93dc66d04a549e60148090a4ef02ac3359194a4eb08a48e0527382ae1d3c19352718c4a08ea937c7d724db0dc43be926b923a21ea456c8ad11e949a64799267918e1402932c1672479498e1b79261a426054292fc12f05c5497640b80d2a4b71d8c2b852598dfe04b42805257805a0282919c3712466034a92ac8d51051494e3be9251906625022a9c15f0aa5493e1da85c8a2cf459c0c1524d8bb60e72925c12902a149263eb8370a45348a40a552478bba07d2922c1670add490e2fd83c6a483071406e523f82b215f43a68552a47b104c2b752078826122a486c90d10a621ac9038252a47705c43b1856e8f470ecc2444699820e0602349c6990f461a4a91cc1db246f1f741b852358cee1a7a919c815110148c61b8824b10a221fa917c077014d245e4418916a45b1fac443522b830248a64158820a427209c4405207835e0c9a8f8c1590e9a12bc2a851e58cd21a5a8eec37306a90956336825481ab035440b8696a3b7035c409882ea39b230444651bf8e9a) (ReplayFast.packedGroup 6 0x1ee43e3851d14a21cf41c7888d12164f446c7871f0a96066c08c454b8daa2cc435282af1add057e72b85d701621ee43e38397111a242c9f586a70d4621d407293df0da21b5414d81050a96057c28e873d1869152e72b8e450eea2a549da8e5282bf1d9c0588397110e22ec25c81291122202c1bd8c6b0b3e169c2d585970b36057c2a581a11bde33540358c1512c2023420380af0fd623ac0ee87fd07521bf4933454ba7b24f720afc54b02be37bc9ec845d08be355472991d919a94f7e0588e570d4e1a8c2eb8397110e22ec43a80e527be12e29eec45d08be35547298cd504864c3a43ac0b10b5221d438a91ff23ce38d243acd0b1cae1a9c35185d7072e223448586d10daa0a6c43a92231c89046614d829f023121d63ba93b31ca51a9e9f58e570bae0e5c446890b110e216444880b118d616a42cf85a71c420e248cf8d6f27ba1a9440e85d706f60a843fa80e30dae1b540eb81590d4e0a0c140857d0aa2049c46c88df10ca21d441b92e5008249ca9efc7150a4e4f7a502c30b14094fee21c8617117e2304452888d081e000c48953f98b7608fa5eac4f309b62f5468553f78b4e11940d08598a30b461444653498b724d229fac29b2621452615085a708d24a6c9f285970b3236cc3b381750bae1b5c8a487f4a7e7033423c89b09527020c0e081c90b4e03f40bd81a30a8a136454953f188c64fbe2ed9226a7db10ec1cb53eb8b4e30ba9f2c5a90b4e13cc26f8db31c423f0c00984c4a7bb4ef468549438486250a9bcd37911214f6e16186f0a7b3169c2d593d7810218bc21553d38d620a5a9e5c457084928e63cc859a90331d9c2cd44c7802e027a058d3c701624f5c710410f895e2932058ca3927a64ef468580b119aa119452293cb1b6502c62d391fd0b8a16ac2d484c5003610ac6f7837f0b8600648da8dd1277a342c3578e57098e35bc15081ef01be4f4c05887670b3605d4013806b021e20643f5803f19494f5e9ee84af14894eee3b393ba97ab4ef47104a5187ce329251cc0b10ece4f4c2d38596816302c49eb93d3278e16a42d385990b2e294451c8a37095e38848fe84c7277a1abc6b78d0b1cae0a841a489fc94a3169c2cc8e53149236cc2128def087e068466a44258b4e16ac2128423002216ec8a74a49a79a10e46f740b1a7ae4f4c3e587b90b5629246858e090d3e29149e58db308ca290c0e981c114a6126406e897a815f02bc05887ea94934f1c2d393bd1c422f5452884af14912f569de8e2117aa4f4c2ca811d0dc64f625eac5a90b4e14ec71a8bd514894f669de8e210f7216a43e38e57056e363c39f853b1c6a134438f8a46a7af4f4c3cd8a56a7a74f4c72285a727b229329dac1c103924ed498881a2a7a7295c9e987c10f724f5c9dc879ca7af4f9468593db1c8a07040e485e123a633540d193d6a7d316a42d385ab07820f0c2e0801708554f9e194834aa7cb4f6c3e087b9276a46f43ce53e3889e0e5a9edc2b527a54f568a486d6a7a739149ed93d306924f529efd1ff1c694f562d389d7149a15e452253d3a7aa4f6c72b8d8f13fe0a8c9e98d0aa7b739149ed93dd8b4e29329eace450b4e4f544ff93dd27be4f864eb8a4d0afa295a9efc5a90dc61b7c8fe853b1c4238d42668a44a7bb4f544ff8e450b4e0d2452693db94ae4f662bb8a44a7ab39149ec829b0bc24f5414d85e123494f6614d89d70bc2474c66a817b234a342a9ebc17b13ad046608c8d6ea7ab07040e491d3034549ee059927aa7a71f043dc86bf276a1e729e8c02b228a342a9e7c8cf11114f362d385ab23024ebc66a84511ca54f2e27984dd1cae4efc71053c98fba0db29e3c5a9149549ae935877aa78b03bc26553c38a4e2caa63acc7519a94ef62d485a7277904660768118a7831cfc8ff53bf8d5e47f29dec0ef098931d663a93b919714eee0cf859aa77317749dbc2b503e931d610f8c74997f1c548ff4cb5997e030465a53b58bba46929d9c5dd27630afc8d253af8b4e16ac9d6c62308454eae330865d0c4611b2936c7d70e9a49b2353c6a70e9e0a0a921c05124854ea63f28744a48306e4920535380d610f49a948498506212411853a7917620629d2c73d27471f1434f51a7a34e4e3a9d0c329047d4e7e38d8530a73b188c9ac539b8c4a198a9ccc25910994e5e38685c8a72b170c10a53938c46109a9c8c62f08514e3e225868f0c894e36035843f011d4e2e008823ca71315049c093878fca1f3a9c2c59702ce16729c1c1670ae14e062a087050a714dee035861726f54dfe2f583dd007e0eba9a8c5eb07ba4d42118c619048608c29bec2d104294dee21f840ca6f32074088537788a20e4a96fc71125bd4b0e20183c085670acc96153758036029a1a7c2c306c60d840cf834ea6e71554900531d86c60d8498e51cf85721ce48e7528583b64a129b8c0e726e10d3e3cc834ea6e31aa425d536f8bb21bc29b6c6230cc54c262ec9308a63f220c497485f88be4c7a41ec28310be20f29b5c7db06dd4da62268912808307ac036804100194d9e016936581de046a9b1c5c50dd1247e48f888f22e14d8621680a6a5ff0aac97f42b186c60d9435882b105254ae61b18365055e4ae29afc0130036028a9aec6190c894d6e00b80a2a6b31e6c33153578b7a17143315173805a45ca9aac71d0da94c8e2309322928718644a153538a8a103a9a8c03f08f2))) (q (q (ReplayFast.packedGroup 6 0x173430b868f26f62f344ad8c21183a228c8a887fb073223e447f883b182e184432186a109621b0c38a876723fa1ba47e443a58b562fba0afccf1016216ac2d483a482031a3c603404587d231e2005c0b10b5216ac4c2800b1a0e33d4080815f008a33c41d2c0c119c2087463c40459a26341c67684ed0b9e00a49f1888722a210f4035851d008a102c23c8cf8808b12cc27685cf00524f8c446890b110e224c1bf8c5b0b52167c2d385450a8e33f41c4919f19ca07bc35283a50e2e1c64475861b080e23d446487f309f613fc1e88045075d12ce2d485ab0bda17ac67080c119e10e9635286d10daa1dd414f8d0f277233a20afcd131a0e33b427680b10f721f1c681873d0e3630d2080cd1301621ee43e381011a061cf438d89568203040467e85450106074c0e085a719f2057c63c80dd07de12ea0afccf90106074c0e085a70b560fdc6788c7901ba4fca080c38300d60dfc2d485a7233e33948fe84c503de170c06f8019236a31e46788cf9004211e401f87ef112a4dfa005c9850106074c0e085ab0202002c9de83a5096621d44d683f701ba26bc4c2810100160e942598875135a268426b815e935b16a429c415f9c26020c0e981c107ee376406e8cab08f203340af49a1930a04044d883a490eb4ef43dc87c70b4e1cf443a89a10a8a133461849a19c52255e2718c3490eb169c7208e1909ae2fda259c101130a0e949de8cbf096512ee06689a08967169c2598e411c52133465044b381621c6c70c84d713610ea61d4871d0e36361a1d4ce410e4236521d2d3bd1bc237dc26b8ddd0106074c0e083a4801704044c2808301621f043dc8875277a002c1bd85d10052113c1d484b31bc237dc26a86a3072e221c25d88eb03de358c652879d08e637cc3ba8956897716a42d585ed0bd634a40608dbe896702c42e893bd135a12cc25d49ad889e00a426a935311420e5a25dd3bd192d0ea69de83a91bc2185c9d98e248967087c8a28d808753261408088750016113c26a808314a104ae25983a90fd5002e9de80b11b3a36ec6d285cf0d46135c095871d1aee1dc400586171b6e17748d7400b8a8a0dfc9a988a70ff6230441d800b09751dc62d485ab0bda17ac3b5cd2501823662095cdbb277a3694058851d00d610f42e789ad1abe135c2a286a306fe318c2cf8bed096a12ec005812b180a4d4c45387fb121620ec36885e70bd217ac3b5877124d1301630b8ca51b6d26b626b8545135a2fb645f88a5081e185c9d98db690eb04044c280b10f721f1c39e88751b3a36ec6d4871b09c62fb42a293bd1b492fb62d38c3090eb1f1c4c287b90e7a040405885d1005230149f1888711262fb443a871b1a16087464e4d0b816233546f38c9d26fe11e47004cd58b5216ac69780c11b912fb60588e41180a37dc3e387b90e7a21d43908d9519aa2fb42de91ae99ab169c7148ca18a8a30ba602c4ed09c23902600c5a90b5634ec0608dd890eb21d46fb8e4109c24ef42d38e2917ef15146184bed8b52169c9e2487589da30d2080c98502011bf62d483cb0a7d040608080211941040672793bd1c3a1a8c05885cf1bd601ac08086fd19aa4fbc6d684db087616a42d385ab17e22fcc5f683970966101c43a88868dfb4ef470e80b10f961ee42d485a71c9210fc702869f0d1e301460084af17ed040672780b1010611c49de8e1d1bd6020c0e981c10b56342c6d680350bb60e8c70286fd1c5e0fdc06e81008dfb134437e4d0b81060e2c2364cd583de35ac652c5dd259532362d485ab0bda17ac69880c11b9926168de898490eb45441bf840d0fd623ac01c83a910e931ae041846c97ab189432e4a5188da2fd237ece050b5216ac52886fd1b9929462d485ab018234c410e8ca09493202c04649b18a8a4faa1d2c0dd074a3232080cca1020237324d7cdfb192e37140668479136526169df808303a607040e485a71a0e33d40d18cfd0a8a26bc4d88c7919f203740668984936333d468393bf19fa1514041808503a607042d380dd138526be2a285a715d526b62a2937092c323e430848758bca46d46e647fd986a16a48f347f38b5216ac60d4101819a11e40af89ac8163040405891bd1a1517c62d48c2a816302c42f88e350286329237ec4f908f230422f8c101016216a429d8ca50e7205046c7454b857a07d208cc0470be20eba080c5a90b4e395c080842d023236cc9e685d7149237bc72984370876391466a8bd50b32165c0ba819d0ece342c01593f50a9638841c4919f23fa35bc35091488a971a8c9ea916a82333824080842d0232335421a844b1bde4ebc7294119820210b42d385ab230237bc21984311ca64a6c7224101823236cc2a593f71c8a040472b87c10f721a9c729879d0eea30da353c0310bb634822a5cca519aa04646d9810103a6070470480dd074b03344da41098b52169c26291fd0032170c8da41018706395c05885a90b4e152c685810909be13ac27881011c4238d4722919f23fa131429c93e51ade16f48b7801307ee394c0f783a519aa38246e88ca51bde0df401f806b08f21fcc452937a8a97395c0e985a903824ef471084d709a2391471a853927ee0fdc66a8e0901ba374465280cd02be11e49e58dee82bf16a42d385ab135e12bc4d841199cae2f540af811927a2363a08cc1191c6a1ee43e382e7278104660af802b1a1600a466a8e570bae) (ReplayFast.packedGroup 6 0x26862758230930b17ac2f693bf12b6134c266800b191a34e43f749619ac2030468c48ff8bda17ac47f880092b716a42d58d2b01823712482cef10ee123fe10f88f98b5216ac64480c118f523be3dc85a90f8e232639f853a915b0b44403c373062920062d485ab1af6030468f47ef8b5216ac65a47c180ea08f23b9c73923fd1db69e189fe8bff176c0188cde8753169c2d5845b230108c62ff8231050b00bc2124231816208c4674821f18f108c62ff82310b4e067414284690b310a1611885ff033a169c2cc91bd016217fc11891450eda0a143dc87c70e7e47fc3dc87c70e7e17fc1188465005e02c42d485ab07522f941fc921725851db63e587b90d3e119405887c71b6e35dc6d0868f237a1cfc6dd871d18a11c5e47b86108dfb11e45e646eb87b60f446d445ff801632bc8a285fe8d1b0fdc1d145ff997231d466c80b10f721f1c8de873f0bfe1a3c66245ffa37a3374058871d18ea1f2c3dc869f277a33242d485a7189e311c2578c388bd307b42e6932e8463151c11844b3857e475a23ec295066d0e9694b814c858b37cc2a28e248463341c1188d0f058a344c3ba87c10f721e740058caf005e0e94212c2b503e50e9668980b10f721f1c674873f0e3a3152162c00b195e0aee0178b0c8463002c9d99225195d011607386a91079002e2d385ab00160114311842b01db00448f940918036004408d4045801602c415d80ed04624f6467185cd279633b40148451008a02441c9423181da002c9ec8ce30576341c1188d13128624144048cf911ba31e2118c0b1057603b404187cb03a61ee40e093bf19fa1a7c67c8c7901ba1a3c06687ee81db02c415d85cd00164f6430d82c5277a03b423e80b100160aec30d82c501da0e949de93d9046210942678d46884b4f648de8d5b0b9a00a41f280330e36466490f423181620aec2e6802908a2002c30d82c5074a0f941c9888b231e22444058887229a0dec076851d0ae61ee42cf87c70b4e07b403482430c3246f42ff8231011e2f64987864511d61cf41ad831f1716055c0ec86870d1a17a40c088330f6103b61d293bd0b9a4f642da86a1096600a422883e50726221c8a684250d461aa48de8d731ab603b41578231063e0a5a212c5cd005211441c9888b231e4f646a38243271e37ea1d2d3bd27b2109425986eb074a351a375d3d90d4646f41d28d5a89674ef46d286a30e2e36ea212d3bd0b9a4f64212847d9a861dc46d281ed048618641c091a71b4110969ec83a51a9a32fc21243a588a200a42e683a501231864121806908a200a404844258b9a12cc9de8d4706f6169c26d8933111a242c9dd86d0858b186c05885cd27b20b142128d511a860dec9de8d4709aa24cc446890b0dd61a8c23e46eba7b212ce8de8d5a88fb1dd436844258c3602c49de8425096602c430d93bd084a1bf42e6847d0dd61a848de8e2909aa1aa48ec8d73063e03b415782968dfb02c42f685eb237a3002375c45100520dec30c824303da23bc4758801100e221c9878583126511f68de8e4e884b18640f685cd084a0dec3908c8d1c3a136c35191ad1265109630c824303da17346d2877108fa36b2162c61b016217349ec8425277a46f41628d431b4a1dc46d68dbb03da090c30c847d8702114c3ba86a310010b1638a93d9080a1bf41628d5b0e3a451469f42c588a200a412188c9058a1864121806908a200a42e6859f0b4e16ac5ec85ff07261dcc3b686f5110e2244445914d1016463c118822f261e4cd49c7864506b615f40558687183e22b423e42c58e2a393c37e82c50dd52326121845100524ef438a87211c3a1bf435185fe884b4f6405884250e3635346d48e2f0e430dec2768943232224ca212d3d9016210946a68da91c82090c0148451058a1bac1e583d127d23722375c6190e2a17345ec85ff0ece1a84375442581621c842128e4f1b1217848d7442581624f648de84248bff18640f685cd06f60e4c443888b11d6463c2ff8644884b114c2e68dbb1ab600a41f28393048618644488bd91016232498742bb8162343c15d85cf12b50aee058800b1a1e4ef471293d91ab223e447f85a70b560aec21186130b7610946db802912c2221c1ca84db12b525861c081ed11d61aa49658d708577343c15d802912c10aee21680b10016343c47c82bb0726258630d8db68577343c9de8e25111a242c15d84570bc639248de81f9235e396c14d8d930d46135c9aa42bb9a1e0aec6db495ba37a396a15dd3bd1c4a23e48de8e5b0d46136c4ab829b0576487c38e8d9292af00cc0f948ff8b5216ac2f685eb0e3123e61e593e91baa0f5c70748f59122202c99a48c98b4e15f4575487589322b8a3f7c5a90b4e1fba41dc479023102462d380909033258444447fb87d223a23f9c19f056e0472048c8911116202c8c780910c9205d440c47ef936e271425789c08e3337540608d368e2f067c2d38a388c370afc2f191a48017002c2a3c033228d12ee778846e896746f46dd440d8c4a08fa1d2c393050b0fa41f08c9282bf4a7c1c9400b801602c467a84b300d6057c1d28ced0ba200a421d83d10726221c449885922a233e423c83af02321034003803919c216d4309861d19c60964907820f063e0b1c142832919c912c61b9827c880f169c3cc8596874b0dfc05884b30f961ee42d485a70b5633e421a847907ae0e942318d0f0d3e)) (q (ReplayFast.packedGroup 6 0x29a65cd2e525fa0dba65ac32f047d32be31d8acc995706840524ca587ba0fa48564ca18e3a447264bc01b013d298e0858a6299271bec3954c8da35a45c2644c45f22e909961328682990b01d40514c7b81e20a5263cc6a501c60a0a1c0c0e3021101161c0804498eb0a8c8ea4bd98baa2f62600c7091801318e2e79354979b1f5497048f98baa2f32400c8f91001152e28f854a98b700a49f64c5580524f8a627c57923e1252e2bc894a982f090c60b4c478b224b4a621c1db249130e62c7923c98631644932493386f624ca423c37b108d30b605d91929853169c89e4c21869a30761aa8165066d1fee2e887fa982f01a430c822e980b155421441218066067c15f81209803171c332801d077614625fbc417017e12225f6c71125512f3621c838e95272a4c5ef49b993724bea5c5c1670ad92a4e4e18497183d29463e287bf0d7a48424e2c04f078527060e181bb034526e64dc84970942308a4dcc9b3092a271a4dbc627085526c62c884c8935b17cc1e2404b809607524b0d12b1352125c5f7495b92b6271c24d89a892b7128424e8c06929f2e9c24b8b9691ff078c05b81d491df23fc4a788f907ba23ba4a7c8ff10023b241eb8ed091ff253c47c88ff11dd253e4008ec491ff23e41f790a691df23bc85f48f987c60fa41e990de91df0fbc1ec90aa9003200477583d11dad20061f083cd1db51fbe35a82968b5716ac05d81d48dd7077c0a64605870a17ec8bc45f191c622fa2d6c5a31885152e52a8521188513e633c85c8880f1ac437443ff80fe157421443a980ea08fa162c7b70f7e1e72140c7df0e7908c60f1809d2345043e2f1920482131a94140400b821207040e483ff0a960b141188ccf001603f408783a90346002c98d8e2e87531f2c3dc85ab2796101c2318de71c761a7c27c8e0084630b142a593bf02121f2c3dc85ab075208c46648e1d00164f2c2038463021e3784712869f1bf613e623c868f182d08c608484f90b5208c40878c2a875304241d484cd09f217c21d4c573058a4efc0e081c91992002c0bd80fd021e068c54a42c58a96177c9df85ad021234e468a83a90f961ee42d485ab08ce1a7c1628e051c3a37ac724868f08f213e460e42c58f961ee434f85ab0dd60b143f78de10c0a37ea3f7c5a909f213342a28c2d0d1e3772375c6eb0f961ee434f85a71c4a37ec3478c488dd716a42d384f9099a30a22d6c54b1a720ea49df83ff0212169c2d58de71c5e38642a286a7135a38ec700868f08f230822a5c231021e0ffc08486eb074e0fe45e943ff8b5a17841ff8c85043e152c6bb47738bc20b040fa476b8bb247443cb85c50cb916b6084838b0b59181634784791845043e08786050ed603f42d485a70ee6200427984e9241634ec72084c50fde47f2400c5a90b4e34946dd8da509d613148fe8da90fdf004c00c85c30b7a26c40fd4773839e16a43e385a70ee634946d28389233e13148fe82e100324e523b9c4f309d223bc720476b8c0a4efc38c8d81043e325a38cc5e10a951816087810909ba134c6d485ad874e16a41fe8538821f178c08783ff858207e2087c037074604241d38401120a23ba084c23107fe172c2e8876b0b5a042408745ad87fe17443b580370b9e30042e687190b9608c4353914f13723f0c3f784591b9a36fc9df8a9312b50ffe11885ad07fe043c47f876a821f08c43b98cd51a4e23e43dc85a90f8e169c3028801028214ec9e3873f277e043c4ad46058ee633540fc82bd1802137c4ad91fd0b8626da1ffcef10b5a08c447c876b07d2181466a83ff028628aa302c8f907d216b4693823100461ee42d487c70a761c544e08c010e7e181414d82a9243e1a944b046058c0a0a8445689608c0b487c4a786048b5b08c42d485ab0b5a30042f0810914a2003c01b83c307962712528c2310b5a30042f0810911f226e43b583e9138b27148ff89c191f21ce44e049c591f233540a18403145526e647c83a307ee33543fec14314890426084895b0ee6137466a87fd0ed516b6084895b0462137c1c286050212256c2d585a9018223e410f88010b5a46d42dc93b68b5b0e0447c85ad0b4e16ac007801723e61c644dc85bb0bc610ac3b58d29108e185c44388eb03de258415481f293730ad40fd49858bc61ff601b868c8e3316a42d587188ed716a42d5876a8ee713ac26987fc8ee3066c95146058b52169c35186a512b6467c4b0460387960e8a2d6c5ed0bd623e4302829b0b5a17943b9851d130a0fc4301823103f2008c0a18771072a224440189b9236a0ffc51549b98462008c3dc87c7001e00e40fd80630bc2032439e89b885a30b4414a801926f91dce11885eb0bda1dcc60089c50c0a0a6c2f282a112c2294400781f294a346d49be8d2692c316a42d589608ee717ac2f68cd50ee627162f585ed1383087c40049b783f216a42d384c5003226c610a830f0a75241615a81f88c0b24142f585ed0462181447fc4f309ba1ff64d88c008c0b23fc2f585ed0ffa33543028c010e7247fc66a4605846200ac30249af80560e54443885901c60a0497292028c0b16b42d986050c06487a3fec7fd0bd617b44d78c010e3614743e387b90e7a261452347fd8f8e14743dc89af0e7a26143fe49b1a77e256a4d7c985164e0ae447f49ad8f961ee434f49a19116463c32149858bd617b44d08c01277e26144ad84cf0ee1) (q (ReplayFast.packedGroup 6 0x1edc3e29205167a0ad42f083450e7e1504155852905be4912924c529248b24a42a146df8dce1b7c9084fc59f8a2f0a802d245043e08648025245a10a48f610e8feea46f2e4c1828a28a43f42147f7821d1d6d485e18d82a7152d483e8308eb707d242127f8cff1212a087475d520b8dc60a02902c26123cf0d1413a51d58c1e1834606519f9f560f8c7414aab95563a5c74f83e11d352aae55583ef23a940068f38c348d7700ac279918c81f31aec07c408f8c32090c0349281011d393e01f803d2001364e6c98e4e9c431efc3db8e20a0bb2edc5cf849b172d1a563ee863f233e1a524edcd8107c20f5c82e49cf939e276a901d203181121c6438885724f5480e51d852d17e9457e3ed915f06dd273e18489cea32f077c5174fc5a2522f8a7d4cd93232e1f6c1b84e0f9f8a136c7d44d3f972e34fc5db4de18f7e1f146f045299c1e28bc522852914a9479e8f38a44a3ff1f7434a51fd980e0e3461951f196d60bc45294251845609428f5c3d31e9d47561f1902ea3a31f7434851c38f6e1f148dac6e30e7d46be3718740a34f104c24451a58fba1a448cfc917246d147e8f3851f1489467604a809b025d46660dd81cb01b9465e6c9923718a113ee37c84faa30318243484d9383be076c4eb4a758e9e055c53a45518e9a05642be855094eb364c3be49db94ea0bc44ed517f8afa4af28b7cc51184a12545f251498a3a45228b5c43b20e934de2f98d36a2bf4c7c394428b8516460a882d10525bd1a662c186989bf737ec939500ba01617225ddc7db177545263d08522a28f124c611513d8c3e196a695cd2b003944de0ca81e894bf19e41d98a5e81f303e42644ce18df60bcc670494f929e2672707ce0f0a5e14b45e950e9a17643fc21c90e89dcf00a430c8bd89cb73b9c72d9080a26315a40b94d958f7e1f146ca512f945e290c2478a3a84af02cc12b49cf93a20bcc4e74bbb8fa62eea895ca2f092a290a695c7cd0f9603c4695511da1423ce42289068a1e31f741b750e18bb60ff286ec50307f942b62f983c8a0df0ecc29d48698b4621a27e1c0bb09113b7e3ed8bb69db712445484ce18fb633825bbc0b700a5284650882f314452dc65b88b769c4b01347124ed99db63b7c1f783d71db13b7e77a83d921c53b6e77390dd07ba43f2762cee721760fa487e4e5b82823ee272bc01b052d394e2f983c08f4336a43d04e4f9442075c53d4e49976e2e9c2488b9e9c4b1f343df87cb0f6e3892722c627084d39063e687cb1c7701cc03881d49c6b1f343e58def23ea465a717c629047938a603e81d49c4b47ec10b4e2185821e7270ec2ab066d38664eb810d13fd384e0078017014d383e61a852b17c938265d38b9f091e2e5a702c0a70036046a700c2ab06a937de1848df69bf744dc97c4df78a5a342a6f9c017078937be314823a9bd74cfc3954de7805e456a6f0c6df0d7937761c491ec9bb34b0c1fc4d3383fe34ca685c10703be160c490887d1102208c4188d0a9bab049c37d8d729ba308a419b4dcd8b2a195c1624dc985c20b7c09982128e5b2bbc3968ae4808b07bc0224dc582ae470a6dfc61f0cb9342e685814c989f168c627874d11af235c4844dbb8b0636de9768157255536ce30f865e89f319f427c4ae78fa61b1c3934abd85e22af21d2c2fd07492b465688ad913e214ac5734ad19b6614bc2968ad09b67279429489e8874b077c1d24a5f94be4b7a1d2c105074936b6016811a9b530e241c2851294bf0e2435d85c893bf0a2c17049cd94be277c4f4810d13991e8633285188e5b14b44f647298e5a1e843944da5818e07526d0c58f0add356e28c8d5b0a2536768fb85709647303c3658b229b3343f485d83d121b936562b881c30a35364e928818099eb04a467a4d8f8d9e2cc23bfc57f0d9e1dfa6a1c08b1a85362656a8ae3091e2b7a6c0d08520de0f4483048698e9e21a26bdc5e30bc2436a6bbc593248935ce99f87269ae30ca411d4d6f810e2982594c4ad0a352aae81b83e920592a5e09b82e494db33941fe412d825a13fa531ca9714c629b254bc105020e2ca2531c10b152d297e5558a6314bd2aae082810715550c4e3db87c506261cfa6b5c3110e7d358e7368f5f07d23d0a6b0c33d068a0a5a434c35d0dfe21a49754d5f895e13fa5b8c30905e22dc2693c12705f2349c6494d5b826213226acc56f0ad205ac8fb4d339a664baa6aad2130dd5140637c85009aa3247449245b78b6e1b5a6a6c0c107f9351e1fe85350181337e8f58cde9a8704140a94d3f892a2e9a69dc6fb05f21caa69bc3b30d0534c6953814c9a5f077c0829297029d34ae07a81d49a5312545714d27a2be0542692d1311e763cac21c8f2e9a4305448af87269a3f04dc1714d19924e1c8a689ceed22120f748704d0f9e02435c1e990e499ab43c47b5843b21ad069e07a8cd4830f235c43d418582b24ab495e4153830a06940c3414f82a6069c0a74d0b835a0602683c30b1445340e19f80a699fb013410a4cf9855a45fa67ac1df24c533160398cc499e318f45d24bc98c7a18fc5e44ced8b1e1e72674c171066d3396028821299c70ae439c831c85a701341694cb98fb6077c65c4ce186de4c7c3954cdf9dea44bc7664cdd9dbe3c0c1e88ed499b3013c28583c699ab0cac14b4ccf8fa6332637d81272339131e00784c6998b062c04f42d385a6085265fc0730316) (ReplayFast.packedGroup 6 0x39629f6c42d088202940ce8e4ca7d70fbc72a53e98c2e103a9f2c49916494c9e9938bc2908b211449753e38db61b8427c53df86ca1c1c3e74a0583ba016c502539181024e429eec05127b940be382873ea05740ac81783dd1d2d35be0448d6ea7bb17ec1e253d98e1a146295fc331257d363e3638d8e97f71adc35987ce97f31c243e786b70a351b265fd8b1f0d922fe24cfca2900b6267a255c4ab27a322cc44553cd8d5a1aac3e753cb8bc21bc26c3c759066d09563a685770eed02ce05982549b0b361c6c281d4a78f07fc49847f1820e14840a687f109fd4f16415887b06d54f0e38187010b914f063f285bf0e021b6c39f538d8e0a4d4e1d9915d039612328b2d38d22ca4dea280c1290a4e1402909c0c50d024d4c2454d5ba42643c23a9c7570ea61ef429a82810dc2356c1dc9178a77f1f7c3ce53bd87664b3a9ddc7ab0d2d4ed63cd81a2a75f1b6c140537fa6fe194c59e939581764e3e0f180dca6ff19d49bec7e10d3d4dd638285189a5f0bf469753718c4610aa729c3c11ca64d9e2fb87cea6c716ec21553558bc60e8a88bc4d509da445a9a9d1ef04d14cfe0f083709aa335443bc532f8bb24d8c32e4ee79dce4362996c5b90b8219728afc30722bd4c6e0ec808503094bf601a839ea5f7188432e50b78f7e1ecc34f5073870a42da6c0c30505de283a4edcd8113b641a41e6907284cb18a413252e5833a4d9a76fc7d91dbd277e38589de9af717746bd4d778eae35da68fc7111a3d33962fd8ce4988f1d7c6235155870a4552095c37d025520f60f7883ca5c31a0433a8274a5530c145614b4f969e0bdc1838b3a969f2d3c1778b9a948f0c141838a46a1df0c145224e49a552392285bc5f30b91221687783db910a0f6a5d1d2e1216e2e8a970c3070616287295ed2bd25a74b4c221844b1e554b4e798845120c14b2e121901ea57b421c83584451e754a763219191071d4a6e3058aeea45f10cc82f48f591ea0e4a86fc44f08823cc285bc305147d429e22f922e9eaf0894420887c87b70f6c21a8445216d0f6e7a5842f1ead0f3e1e790a707b642fa1e7c3e5079e437a932c3cf07ca0f7c86f484390862092922c3b317d948764a68fa709d2133c7e4512da25a301c247d12d091e308a0a8c15124260daa8ffc7bf0f8a146c0e1856ca387161c7a8c8e3111510de21b8f508af715ec617456380fe158c0b94ee7a22e13747ea4def8bae00ac279921d0db1202603b8461014d191e6f78809056a09c433b86730c8e3b9c3e2920b0a521f1490592449dcf1f1495592049c433bc42014def856a47fc323c80906fe0ad4138869b257a19dc90291c312520f2c3428767068237bc7108799243e3bc415f82ab24ca3b9c94d929d08962374121880b120e191a95ec7c50cee19cc955c2ab1b914aa618292a7860e2952922c7c505560b7c4948ff0a40b17d410851e796860bd4510491fa3ce43c2132c5f504c9202648f82b523860d14778837f0ece1f149028275248a0934064925124f6202475b8ebf1d660f84773511d8c2e186480e4d2995aa34a45764e899d3e086c744484b9ce2086c72f4809a536008494e8c170486212c404933508a2447410e8feaa53b3f6410e9024a5373c4c10e8f389dcf3adc7328e951d66112c1218ee6a52f4a04780821b1d254a0610f8219202149ee7608ff5043a4282932cf3b210e3b048138ff520d63e7482290a5004207b4034803d06f6111407185d72539491612e8274910b221422584431e8113f609484fc94db140c07d491fa48a247c1a287c514da482c1bf920524a24992933c21d212949962948ff0923f1f14922920b123d49468cc9250a48b29b415a91ffa3861502873ce6907a239c2800c3e907a6439a2a5c54b2001479e48b91fe94db3bc45364e4180de4cb2536ca6d0805048e09193929bc313b426a8ef294db187c1a282750cfe1a048f980151de2177400785c907fa42b428182ab1bc1247e8f3837f240a46643e2826b06361b7e15382e486ff49141bf80c91c82036406d82711de20ff41c286df0f7e1f143e687cb07fa100c339867714da19d434283cb0ece0a6c3db83490f3a0d0493390ad0a06142c29a81d5242e0b8c4948b3d005e0afc15585cb197e10b4934927b1d8639dc73f891f24c949ee4748889116212ac8025269a0d246b67f5821d1d653e567c68f9f09b63e527d4c4650f39390634d837e91f317d4109437f86fe2cf2373c02523190dfe1bf92450732043a1bfc5bb0f6e1efc3738e410f3a0d1413a86811912036c90280d906820ea41a485cb248a0f2c04187c5056a0afc155840307fa1cfc16f851d24ce42b449485031f523afc73f8eb51d2a3b0c7608e8b1d723acc2f6837f0c2e23e40f686a323593ea64948fa91f3608747b74fa99b2624a4848900517563ea443d8ae516be30d4619884f04961a3c6705091a4d213cc26e9090a4d341b426f9062a4cf1f343e580170032013c70981d50b1e05ca932c6d71d531a8c3528ea89cff499473c8e7f09b63a1a932d26509e6137477952659daa137c7655263a7f64dc2928c2e3125144c600993749c83036c06c924523ce1a041a486590bb6100c1fe85bb22ea1f343df87cb1c2642b4285850303aa3904053801306821e6c89852498d461b5a8afc60b22bd49163db87c5248a09c4137867305560b0459e82b51b921cfc2a09248a48b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5e2f583ab0e36224c38b5419894a4fb60668ca6a5fb16842c88bde9cab4bf472a8db0a66333ac01690a69cab133497e93ed283217746da844b197616ec2198d9b10be368c21680771caa068445e88b12016169434784a9005e4cc2a0cc5dd27da4bf4266900b0b4a36d4a0c941d115e128ca0fc68f1b6150560d084b50142137ca0a541d8b76454445d88c31b36217c72a8da2a8334bf465d941908de402c6d885a51b6a1a3c25188b9101616ec64188dd1a82020411e8259043a348aa0cd2fd1b6a133480585a52832129445791511186366c45c880b11764fb42dd85a10b46320c46e8d41010230146d186a3096a12f426f80df024233aaa0dc5a30e3614c427584d119d64dcc6d15419a5fa50429f6d2fd27da36c2a0ac02d19d54fb697e8dab099a4fb42239414a82f135c2788da3260233aa9f6cdab201616f49f694158bba36d2a09c8950756365aa08c0cd19054ffe230807701454fb62d2868f0be2128c6d188af116a224c47283ab1c9a365c27884e319d64c046d352fd899a402c2de85cb25fa4fb42ee93ff0056504422084ed28160e3c443940f117612d2a08c5bd0b96391c68284432812502c45788b11c5a224c44483ab071e372c26d93011c354ffe2ee900b0b7a172c8e693ff281e0e4c8dd84411c8d503e4438889112622c41d594091c8e388c6e9844109da38e428184c30b4a168c5f8846b1823104c60854098b4a110c34784a2a7ff168c273871b27fe0e525f8c5a317e14fb697e84cd201616f42e585a527da1114014940b239a0e4c44388891126454445883ab1bea128c34785dd1c46374c6f88e390aaa140c26153ed899a402c2e593ed09b6473425a8025118222341c784430bba329a9f6c5dd27d9501644b8893114a221c205800307254fb6266900b25fa50242b985bb27da110c217928aa7db15cc2e585a50b4650141d5940b27da13cc8b888891162128c3478e231c72374ca06c5031855502e2d184e70e360e3c9ffd3cf0a614fb62de85cb0b4a4fb41c7888911624ffaa02c5bb0b9616942d08897112622cc452888709460e4c347800308164a2a9f6c5bd0b4a4fb49ffc4a30d1e388c6868e392602374a9f6c5bd0b76172c2d285a1115e22c48a888890ff60e4c001840b27fe4fb4a028ddf260236f2a02c5bb280950262de85cb0b4a177466b84430d1e128c45788b1112622241d59171071e139ca03c4db27f9501642f8c94a8074b9467954018f3619826fac5a50b4237d297ed2fd09994ffe679885f19f54ff66638cad197a4c0466652fda016172c65193fd1c86110427688e9111a239472692fca7fb172c8058025239a387c2de93f5240234249fdc4f327e54fd62d285a10aaa37b421788e9110e22248a888b11186102c25284a31ca201ac064868519a611a405285930cc14fce2d08c2ea7db139c2768e2d1c2e4dcc6f24e4d8b4239329f5c3ad1b9d4d860ba9364a39b136c8e652fd8bba39428e6c395239a12d2945ce4719ae37c442f8e22896b16842d186a3096945ce2d284a527a20e3a805d00b07c60f84651500b9b6239661f78c829cab1a8c2d085a3097a037c072917319d517c62d085a30d46135c72a85f1096939562d0877509ae161a66dc5a10b46136c3518cdb122539363ba85869b7313b42798dcb25ca33ba66dd1cd096913362668e4d1b72111422193f519b539362668e3f885a043a299c5a30286134c2998c711a2322ec4664ca980e201dc8a944cd899a3bc46dc48c38b4a168430b8408875716942d183aa899b1334688802b1186169472a85d10726222445884a3094a1a3c72c85dd1952033459e8cda9c4f140c5e74df580d6102a6ebc17b0b1131c62d085a301ca12da594c40b0c07454447044cd9caa4fb46dc9361099a37d463888af0b4a375c72c868f1652180c2514dd7a7da36e49b084cd1bea31c445785a50bb61a9c3018cdb094a03346544c718b4a16848a884090816185c0358e590d4e336a301d3ed1b7200d43014b29a7da178c6dc44cda7da36e426684f588ae043a266d36127da36e401a83830b4a168472693f31cb213d497e914f079616f472a868f094622bc4498c711c7e2ca45f99201099a389a638c5a307ee32a41d88dd6965339342d28e3f17ea2fbc60384cd2516107c71380ef003913d69f98e4d27da36e401a83830b4a168c27a841b0832104c60a8c1b0cca2ca471f84cd1c4e12fc6008bcb07d63952600c3830732402a594ce5926c24fb46dc85a50b4639543478b2907960fdc2518ca91bae22bc44983b0965316945e588c3a7d632a227ad3f31cb239349f68db9006a0e0c07e8c710b4a16842cf81ab0f4a168c61e8c1f185e105c3328c010a3a39543478c490cea1a7c3da87e10fd231345d9858306e22a6c43e81890322230c0ea84f509022ca2600c0351c7e133471380ef240216f460083a2a7ef00fc1d653f3a7da36e401a85db08b2453a9b0d3f326c237d29f9d3ed1b7210cc21893f2a6c34fdc9b08cdaa7ef4fb46dc844b08924fce72c93f11c994d8621693ed1b7201dc9b0819d1c9a111c9f78e58a6c34fb46dc803526c14fb665493eb0b4a4fb49f98cdb088a129445888890ff639529f9c02527da4fac2d293f3094a22c444491bb27eb489472c53f3806611042178e4d1bea067485353eda7d6169406480cd19b64fb472a87fb111222c425192250d1e) (ReplayFast.packedGroup 6 0x4e646d384ed1c594e662e783eb2816138c6d54c8b885a173c64583eb2816389e65d8d9b1bea228c4588bf31905234621685cf08d2118471383eb281636ac271802f11a1389e2e785a50b42369c6f28e2d07c213b49f9838f2476221c8a8840b00de01942068d4a91a3173c2d283eb28164e7c6cd8dab119a23448a888b311c601bc25294211a820324a1f4d358d1a202421684cd0b9e34d46d38ccd07c245cc0668c9a9a6b202422e86230d1a10b426685cf1caa16942d083eb28164e7c6d588d11166238c65bc4a30b0e1a14659c7670cb9322e6d38ccd1bca0f84544468d901210b49f68d3508ce118c22c868d199a37946fa88a311622fcc64d468d9caa13347138cb3115e224c8a8868d1bea33442788cb68d1b168c6f48c8b09e20ec46798dbd006a1a32659ce551c4e1334a1b84f11966228c44a8cb717e631dc01a83a307960fdc1d58c86996f168c6398cad076200d43468cbc996716942d0943d198231cc205806f00ca32dc9cc821d196550de6688bf3193d389e72a84cd1c4e12d445e88bf116222944719437287b2fcc6fa8c8aa86f169463983ef286d389e2d285a3287a331c63983ef1c4e32f41d58899112e239445988a5286f128c3429436a87b168ca1e8df51bbe322c1f78bf3115e224c1d88e271b7950f645388a311ca22c45f98c95193e16842c4817502f631dc01a936497e716945f94d5791ca162269acd5719ae34d49f68e39101210b426685a50b46329c1f780cd094a22bc44988bb076212d46e98e231c4f0fdc7134bf387de2fca6abd3ed1c7239542d180311aae228c44a83a3194e0fdc1d88dd29aaf2024232845b085a37c40378d570b4a16842048613283316942d083a90f8248ec2458c1e9a6b4fb471c8809085a39542d285a1194e0fbca0c8cd70062116c1d18df107ee374c1d58897114a102403786131aae03ac10e8d34a83339549f68e39194e0fbc404842d099a169406684a5115e224c8a883ab1bea374c6f883f708ae0e8c723803509e234329f6c809085a13342d283eb287a4fb42718e4708ca115c66b8df11bea228c4589418a7db2024a1e83eb085a13342d285a1273e233446891511166238c25280c927da335c018845b08ca37c4723806f0b12355ca1fc17522b550f6216846708c611641f584cd0b4a50f42718cd11bd237d445188b1094a033464f543d87d6395426685a5273e233446891511166238c25284a30d0a50dc6fa80cd191550de2d285a119a233042c384090ece184c32e543591662342a19ce2d1c364e7c688cd110969503e1d98c2aa80f169460a53fb9a0a13ac716539d89c613c468053598c461722991c4010739493e459889697e703342524bf18892335a404c10f286613342e785a10b46493c4048bf3088a00a4a058a89239a0e4c71c8df11c46221c5f888931c8e0eac2aa8dd30a062ff25f9d433249e202472a8b3d19ad2fc62e7940b0b4215cc276838f17e2503c25f8bf2a51710147118e47251615542e2920127f634326d9c89507552a260148df511420e4a404c4cd1caa2a242228441085e36cc4048de926b24c8c2d2879b19561984064868509514c8e2e788af116a22c444988bb11a622241d59299096a4e7c1ca802b28694a6627384f309b650d2404c6230cbe198c01788089b6733049ce8cd0951b1a6c3e74a899caa13342d285a315be4c8ca1b84a509460324342865f1b66184c2e28623287a0294a03808515062a2494c8a8ca87b16846bb8c02a80f173ca0585a50b42330420488a322a2225444383ab22e2501c1c754378b9e502c2d285a1115e22c4449915111120eac1c988e922e20e3c00f8003005213b426d840b286a197ca018c731013202403b917526fe028aa01ccc11bd2500c6ef54358b8a188c6ef8dbd1bca4c046795323899a173ca058e550b4a168433186610c2617143118685094622bc458889322a222241d5840922e20e3c6de8de519e6136c9808ddea49f50cc6da9435249e32ec6328e55099a16842cf85a3286e22bc45a889322a222ec47283ab1b2e0e14a1e84350892366c6d586230cbe198c34d869d0f0a1f3c2fb93230b9150f66fa8d9b0c46198c3b385a127661e6c6758dab09e2161aa1bce552822169425484a50d0a10d432f86231b354c8e35086b517f635746d180e70979493e6328e550b3e50dc32f86630fc250f4a1f867528820e1c9918c2917f6493c1fe54419aee50e4243543f8b4a16848ba8d77183d50f634285a5014a032425488af22a209bc9638d4100de366ca1dc02f101101be2d285a100de1874208543798ca16942d0859f0c261704310861f0c4618946cd8d4100de1044451889511620eac6cb9437014a384c06484a9094a1a1421886611b5603643c7840322a61f3c28483c8a86f50e46cd8d77286d50e62d285a10b4630f41d98c1ea86f16943308685094612a421880c9195636aaa1acdb5286650d49128cbaa72f197c33186750fc21d5c3e78709272d50d672a85a115aa2f7c5e18435011611246cd8a851b56188c2c98662a86739541e583e107de0e7464154318a0614e2631c2a318c550be71983ed19450e7e01b839e8c07230c3018e4c9cab178c72a542d8b4a10cc46184a3285722c445154298b4a168c60d85ad284f19d4a12c7e50d3d508e3f287050e7950862d09420a73f168c9cf542189c61622a0ec19f1a19)) (q (ReplayFast.packedGroup 6 0x15740ea8197005e028238bcd9b0c661c5c644847f0b4630ac62094290d3e1b1c3f08c448e2f16942d184a9083a306a254c5a10b4630f2251c5030aaa30142e284c28817102434781a10192169420588bd11623964254440b896a137c99840df8d86161c252828b099a000c20485a10b461c5c65d885f1b36128c45788bb0816368c35184b5097a068426f80df1b5a33aa205c5030815128e204868f0b4a3964251485f88121a3c72c942c8e2f1b0c25284cd0006102434785a50e2e128c45c880b190623746a0821d1a46202612c8ce48e2f1b0c2668003081239622c3c5870d87129414583f71caa1ade01b83a28b0f133400184091b56396426680030812111c3478e550b4a128c45a88e51c9a13c49d88cea894b133400184090d1e169425285870d6e36ac6cb84470756493c25146b780061a3c2c384a5099a39542d285b3094622bc45a889311ca32cc6e58e4d09e2186c67745b3885a111c225914f00623342252c4a50b0f0f5c1f78c86894b133400184090d1e50b42528d9709ea36f2252c0030d1e50b426684090b9e16941be85eb0756226444b8893112a230445988f7094612a4308842d08960324252810f1b46366c65d8077282912962e7810f1b3632ec2aa885f01f24fcc3098d5d0d8607bc476428b899a000c204868f0b9e39542d2828b094a50b435b85b30e2e17ac1d58897113623f4459861109461c6c22585871b4d1c5e6cb8dbd08ae4c8a35bc4a50d1e169422384a3115e22d444988e5196639342718dc68b67173c71687171b9512961eb83eb1b8d0a2e266800308121a3c2d285a305161adc2d984a5088e17c470b83eb0e36138c25194350a611ade2d18da71b460fac38d84d11a2214c22d9c28b0b660fbc1f58c9a8b67000c3478e55099a1694a1685b31c2e379422b92271a02137c25a88bd1162128c254844b019233340d0803100ee02822d9c0030d1e50b472a84cd0b6613ac2688cfb1bbe115c91345b3899a1c6c001868f0b9e4e7c46988cf11f6246c30885b30daa1a3614d81f8894b38b470d83eb09a250ca145c4cd0006102434785cf0b4a12941f5871b285a1a3425188b5116e234c47e86110bda3bc49cf84eb09c6366c6d58ceb1a46506c2aa922301de44ec3f9828b09891a36001868f094a0faca1684cd0e3610242e78e55088e112c71f8d9b1b5632ec2aa885f0b8a506c90088d3119e33ac47d891b09d6184498c85b31aba00bc63181fb055235d22c3d16d19991296266800308123bc46d344098d1e173c1f08443281250b4a0588af1162224c4448cb322e20e3c8dd88e909da136c0148c732806326c1c784db11d2102464a838f09da23a42818c9f081716842d1845f0aaa2ff2204c4db1b72370a001c4cd0b9e2024216868d000636d41f0940b1c72102427684f309b6391c6868e23094a140c6e983ab1126102c4438df1072600a494544a581de13142aa92e508dd10262e78db507c210b4a058e390b460e3c4438893117632cc25a8dd3281a388a001c68d1012234400185871cb2202400184690d1a23442c38dab08c2366c21684cd0b4a16845f984a50c26171420494172826228a252c68d101223440018587099a11a46d58bf309ae368c2788ceb01de10b42308d9b1caa1694a0c8d4100de228c44a88b1196612942518d9701921a14a0b85030cba1adc2628d77256e4a8a5f9c809085a1a3400188d10b0e11842348e55099a2fcc6d58d9b0b4a1684a0c8d4100de229c45188e5116232da5f9c4691b5611846cd842d0b4a168430985c50c42102445388a31182239444a88b1096a162465984a51b4605d46cb80c90a0632f22c3c46108d210b426685cf1caa16942d083e117e60e3c8b98887111a22240648893117623944588cb3096a128c3428c111bd236f46ef85890b0e140c0ba87670cba4bec2e28cbd89864adc645c02f013d30461f085a5099a173c5f9838f111222c42518685111a239444391511caa1684204806f0c26506432e8d4f0ece161a5f9c3e10b9e13b427984db1bd2341470d840b1966372c98085c52832327c6a788e9114201ba205c5a50b425012001c8d10d1a202421684cd0b9e16942d08bf308da322c71383e1197a30441d58897112622944438393000600a42058cc0997b13342e7842d07c2136c65e851d0b4a0e9c2818cf30d0a128c4588889072623a40148c7299e713342e7842d07c2136c65e84f31caa33cc5448cad27fa03bc2e284c50b1e1972679c4cd09e6395494c8cf30cba331e077858f098932f66638a891bbd322e404868d17e610b46458e2699670f5c1d54c8b90122fcc468842d099a173c2d183e1071e221c44988bb075612d46088c8b281a331a645c3e1071e2224458888722a250f2608ccbd151236f25f9c8d10d1a20242668c8b17e613341f085cf085a0e3c44488b108ba50dc21683e10b4a13342e7838f111222c42518685111a23943118e550b4232cc2c34bf3899a202434688d119161174311842d1caa16942d18cbb1b564e646cb8c8317e622bc45d84b51b46140c60893f2a73316942d083d70756226444b88e5116632da645c45d085a322c72c842d08ba322c6d584d71b4613c467580ef197616942d19411094a22bc44983ab1b2e140c2628d358826306a645c5cf07c213b4668802907262224458943691a31a34404842d099a2344645845d1a6a) (q (ReplayFast.packedGroup 6 0x23de0b5816f03720e1447b801c915f19d43df81ab171a2a7c27c88af14a5251e3df81ab130e266427c897b115f1af408388ae925b395402a8181071214e428184bf09f2121a47dc1fb2862209e24384890f7e4a820fdc5690ad61efc957418191ba000c72a84cd0b4a168c60d81fb184e1b1c61285350302209a459d211271106062b985a50b46306c26688dd03f6309c3638c25148614d45e5851d116616445488107030122de0b8925a830306c40d581b50302018491448b38b4a168c60d84cd11ba07ec61386c7184a14d402a80031caa2fbc252c39d117107ee2d288dd00aa000c72a84cd1aee1d5c252858f17de22dc2b881fb02d616945488a431166041c6cd8ceb086a046c0168cba916f16942668e550006015446e84a50b1e2fbc6bb8a91116e290c45981071b3633ac21a92e5197512962d28d771522168c2d28c1b0a3a290c08388270a6a309436584a5164a0c241a28ba691bb168461785a5182a395402a88bd11ba121c1c2889a91bb19d43df87c51caa015445e88dd17a6259461984f90936128425f8bf5136a36542b886bd01760efc0dc816f1a5623de04d91a291bb16942d08c15185e25941d9889b1b2a234625f84f8917b168c61548b99bda10bc6d848b780aa000c72a914f0062334c21a8dec916b0f2c00184cd074236c49fa8ca29167110426d8445085e13cca0148af84fe36da44dc48722a6140c1de81c510be15c244ccd95090d217e3ad875f0b911b0e33a9152881318ec72340558812015400184cd1c861b0c6d8844109da2fd2361c0031caa1b0c02a80031c86102472a84cd08922fd48a784f1006a3422361d12519a510262d285a30812104c60d86c30812104c02a80031caa13342d288270a6a3092361c409082601540018e55099a1b0c413c5a5075a3052361ce430b4a305436386cb09da135c2788c270d862c92252c7ad035606d43d28dea881301540018e430b42102462584cd094a2f7c61786c70d9613b426b84f1189a2cb4361cdb11c3e34241cd834926c9129620484a4891f373c1e68db088331eb40d587a506121cac98f90f08813015425480031caa13342d08535185e0eb672184ed09e2037e6d88d09014300d41d140558b42168c02a80a1187a16942d18d348143000c72a84cd01be02842aa8e1f0742373c1e585a50b460ff465181fb007e12d499483ac87430f2c1fb8ca31b62387c01281938bae473206fc0550b4a16842d180df03262ff460c8bdb0936127461f8c2d13790a2e2d285a317fe306c5ee849b093a310461689be8327015406f85551caa0e7400184cd0b46387c6e78db109b60f345e740df80aa168c5ff8055070e16942d180a10ab6037c60d8bdd08fe064c145849b18810a2e72a859f0a6e4f0c9c34193800631b206fc5c1083a0f02050c4a900ab000c72a84cd0142037c02a8193084610a4008807b05160e846d8428b8b4214d41d99193185e300c2cb8c4b091a3124365849f1386191c596419380aa000c20c405581be02840c9840900fe10a422f842d099a175c00185a50b42168c526828b07c623a49208bdf110e270ca1c889300aa4faa145c5a101be29340c984090386147400184cd035606d43d2828b0a0603dc61784c909e6052c413892d091e14d462586cb113234ec59682e713be2d9a247c5a100061b0a0c9c0df070e395426685a50b42167c0dd81bd037e307c2478717091a1424a1c83bd185e13cc26d8cfb0326217a44cc7ad035606d43d2916090bf166c8db85408e2f1f1423f851a891f037c2d285a1183e06f4281848d0cea31242478c030b32127c0f189c2891f000c06f85a50b42307c0de8503091a133424785350d872f7c1e68dce891f16846178c4b0d8e1b2c6268b2d0b2a191c1a281e88813037c2d285a1183e0a2c281840903a21f34246440981be0a2c07c85070a0602842b9851d099a16842cf81ab036a075403d8c05185e13cc2048bdf0a6a293462586c7189a165454d848f029a0b9c2c3c2f923062d9a247c1b1035648aa204c3cd07c6321a145c0df0006133414593f281bf133400180df0aaa0a2c20484cd1caa000c05080df091e0e1c2cf8bf5088611142c393971ca1161e62c931d18dd12961e585408813133400180a101be123c8ba8409088a334a247c5550b4a104c1458c1481bf000c06f841988ae36c206fc5550006395426680df03f636c2205cc651caa167c0168cbb08964e5c6da41fba44e387c26f8d0881bf155406f417f855607ea06fc0031caa037c29a840a81bf169460a851d00061e9461a85410766291496f92cf16be2c1c0ff8946814318ac31186270142155420c841d280e037c204844b088615cc72a85a50b3e05fc29a8bcb073a123c632938882ff147400184cd0b4a167c0d881ab036a1e9461286c7184e30a45488a43020e05fc4168823124e053469d830916ba2e9c1b287110fc61f3a205c39d1b6110262d28bee8143188c05080df80063942050c40901be0282204c5a50b42105460f428b89b6387a06fc5a1180618fc57540a18c4e188c2d285a11892307c34f87e1082a165a001c4cd0b42000c3478409051612942c386c318ca037c21684330896366c65d80770946368c20587170a12028442f83b3083a2f7c24e89c290bf10b42d2859f12c24c9c61185350eaa305496b86c7184d0286285807718ca167c644908b0902) (ReplayFast.packedGroup 6 0x22d61c385df03020e7228ac3870bb24d621d0c51522a6123420983b3097e0e82457d3cd0d5e22ba1d0c48d077a454c20e83870006167c36685c9074222be35581cd0a2d1b361c3934a897f000c2ef85d90d3e18c425f8da71b620fac3478be2897f000c2ef85d90c62110c25f8bc28c6336d471c84cf09c2388c2aa8e468a2b133428a452f8886507a28ac003075a1abc3e28da909f113362f08002897f0f841ef8e328843000c2ec85df07060fee6f8842f1b690eb63e283fb0a250e8642f87cf22a61c2428a43838866110c6cd40df8f6e1ed49a940558b860ef4365400380aa000c2668383075a108406f85a3281e0e8421080550b4618c21d0c4210742015472a85a3071212fc21080df0b46503a25fcc2b097e1b2a1c1c0550842037c1c1852e8c63144c615452f8b46503c20043838d9a133472a80550742108431880df00060e0c71984eb1a110e0e4578383006a03bc8a7852f104e0edc00e885f256d14be01a852e8d9b133400186cd00aa000c71948af8826453c01a939d27f6155445784eb09be385a457cd0109a233ea318c42101be01541da84008843169472a800300aa0e8406f8631084230541e584cd1c66328c6f684e309d6390c684916d244e4fc4669858f1ca203340108c27285a18f48b246cd89a2387a210c5a50842305235ec16b0039108631885a512b2168c60d80df074201540018e55099a38cc20084d107760ee470f84c1097e15542e48421003a00d49ce93fa8c63015420180de875b0eb4719452f8b224d9206fc5a501be1af45e540df874201540018e55099a1ebc2cf81ab0f4a037c1c4852f097e1af45e984f90d9614341de885f0b9210742459153160607140e880bb0f9e268c3668be3093e2f0c61c8be70d8e2f943f38b97234a4cfc31988790c62214c93a46cd8b3e1d543f28be70d8e2f92365c4f9090e123420e81cb27b2172235ec055000650ba297c055000638cc2d18bdd07da000c65141318262369c1f18c9a82630fb41ef8c8281bf168c09880031caa133406f8c2a82630e8402a851302621f141fdc7bf08fe4bd428b4131874214bc0e59153083e04c402a8513077e0e140018e55099a387c06f84b51182223435e8003099a0fec6d885d7072a007c00e46bd88260e72297c0550a260ef41c283a11caa145c3de87090816454c28ac41d0b91102e0e284810ae10e8602a80031caa16942d085a3074225a461e8c1f0816144ca1c83bd17be1af428a852f0a2e02ec3da87091386172424e84a118063124328869e8d7b168402a83a10b4630f42d28c1f0a2650e400187c50f6e1cf435e452f8b4201541d085a3187a169460f851328722f7c1de840b12d2000c72a91530a2a145c3da87090b9210543118c0309361a7c62445158b4225a42d18c3d0b4a307c1de943917be167c0e68511236e29342978c4a8a27145428981cb0f8a1232205c5a10742015472a84cd0816313235ec5a118962f7c526852f8a5e38ca205c5a10b4630f461786c718961c142898a4d28722f7c2958e1709b6137c6d380a11a010fee02a80031c660f7c6d843ad89ce36c21d0c5a107422f7c02a8003149a30bc2958e328743168461785a10b4a307ca1c92cf161601542d18c3d17da2d9c72a84cd0742300c1d68c49093e270c7e180bb091a1f14313851908523894008914f03fe34b42738d22875b50e42d285a1183e168c61e86752326121c9c681cb00f610a4625915d0c461b1c3658c4d165a48341a48598874316842d28c1f2872168c61e838917ee0e84332839b07f50e869ec915d0f8a1c242438181882a172202ac5a50b42168c02a8181187a307c24583a10a06121c7e1867504ed0e8602a85a50b42060460f85a3187a23740018e55099a0a2ca1c80df9c3e136c26f80de8517121c24487c504f7072c28d418180aa000c2668181051609ec1d0848709121efc0e2857084f7060402a840b090e01540c0840b0712395433a827b11a2168c1d68c4088170a2c1e588dd000613341fb8db11946175c27693f51c850eb62d18fc3104e26fc2c7849f17fd09ee145818111ba01540018e55099a168c1d68c450d8e1b3c36685ad165609ec1fb8db1116a13b4721427b8cea122c7e1831304f50eb61c488d08517060402a8e550b4622bc20583890d7a0a2c4688c448517060402a88af08161af41c48e55075a209c2c788d105150eb602a8181115e102c35e867511ba000c72a84cd0b46140c5ee8c4109362ffc2c783ac8d7b168c8a98487038a02ec28189bf188a2f7424e8c3917fd102e457818100aa395447d8899070a226c0c08055115e07ec0018e5508162f9c2c7839d11722f0a205c0550f7e15c49c18181115e23ec44c83bf0a120e140fd88b70816126c25086bd0b1e23dc4e546bd8cea1efc2b988dd1caa1ea40d881ab0b3a2a3c5c0895b09f2191c35e8b2104fe37148938828881701543df857102d605bc0c086750cf222bc47d8899077e0e140fd88dd1caa1334629801d0b1e0e7460391fd0816368c26f8cea91f707ec2d18c4517ba1d5c2c7857117fe071424d91530cea3102457c53900aa24b472a818111320e1444d8055030224b444c8509070a22dc46e8e5503561efc9c188af150a2df427c86bd145e09fc0838dba915f395446e818100aa23ec2b9892d116e22641c285090f7e4e0c45787670b3a15c41df84a1128e)))) (q (q (ReplayFast.packedGroup 6 0x2ec41b0810702ea1afc3d481b103561e9414d811d077e12764808c44877f168c4b385a1187a167c3ab93e327be1f3c5b2873105da339a0b5c10702ea168c4b385a1187a1ea42cf81b103561e940b58c450eae4f8c3718b2b023a0bf462e8ce70e621f3a0b5c6bf1201040608081cb03a202ec0b583bf000616842cf89691386312c38283f917be12742508c03189219d49e687cf0d3e176431085c9077a123c22c848687f31c1429a915c877f05ac2d083bf0a5a29321dfc5a1020205ac1fc8bdf076602ec4e180030d7e1eb42d081ab036a1e9452685ff16ce0be41df45ff8d7e4b7c07c918305ce0efa1fcc5a102d6040405d89c300061284624867507f212fe2ec869e87f307442cf80030b4202ec4e184a1189219d49e6849d18061c5494886e8877f016c690416b877e04040e8859f000605ac9e68485097a121c1c385ff0a0a0fe425f86ca87f304040b583bf090a17fc28284bd090e107438680030d9a177c1fc492586de4c7c39248b9870e000c51c86ca90c7000c71684410892369c66685df224917fe0b58101077e121425e8487083a0e1c38687050f7a07442cf8003279a02ec0e2856d267617fc2e488b5000517fe001839d091e1a7c297cbc31346127c5f144bd8f7a14342054485817607440e5859f0f9e12141c283bd09020ecc001885f0bb2108434f895b1785121628d8561090d0efe0b58101038a30e40e8859f00064f34431816b0826121c1de83850202071461c81d10b3e000c9e681cb0e0a207c3e7875f11ee0efc28b855708d617642e443bf877a0e14209850303f6164449685c882d704040e581c500061afc3d481b103561e943e287bf0cfa19e424284830a32146c1c486af077e14d447b816b091e2f0c5178c3118722a144808be6877f1f1408081cb090a146c00186af0a3207141df8c390dd2177c1fdc3fd0a810efe3e281010396121428d80030d5e0e2424180bb0cea19e433e800312b605ac1d0c3bf178505ae21084f88203000c35f87ad0f5206ac3d283a10a3a23442ff83fb020214d41d98489232612341c38413083a28ec604816b0d5e0efe45a85c882d74b7c8ff8b570ae60be46ea8727020e2494547891d1852302c971877682030fec2ff88d10742000c2cf852f0a0614240b5915308262f0c1ce83bf18ca36c49e685150d3e04046da43bf8b3e0f8470f8c6d09aa1f3c2ad8e4282d70e842a085ff0f7e0e841fd852f0a0611fc2b8816b02de22dc0fd93830d0219d433c83bf070a234400186bf0f5206c40d587a51172163c5c0801d12ca23dc01a84a50dba12f41f78a5314c631da4b2c7a5035606c43d480030d7e25945c0cbe7145e24045424b0ba3e22eda4b2c003125a41cc25283e11cb124b6372835291734f8c2ce452f80061224246841317860e7445c43fb8bfe23441d083fb0a6a24b4244852f09190fee1fd85ff074225942a0492d800610b41ce85ff07f61d5c1d083850a0614241df8b0b08fe0e0c2b881fb02de05ac3ca892d00392c2e3ab80030b3e454c58187cf0f2a071c2b6496591a20ecc244848d070e000c4b287170d5e155427c8a398a2a177c47d49658eae000c0e185070f3215b21fdc42d0bfe0e8400183fb0a6a0ecc37692cf0912464c246934312ca177c89286e90d5e47fc38b859d23320d0c13c4965883e0e1c21688fb0aaa1c5c33292e3125923ee47d896487f710b42ff88d10742000c1ce83fb083a28e4397852f160617643314b038b3e23ec4de87cf0ab625966d584431c8d14be20f841d070e000c216839d0cea11fc24790cf17c623ec2978964947315041d049bd98ca110c63749659c8e155438b892d0cc9251e083830b1ae524b67118db509ba1114686802d19ad0fee8a98383084219d489e83fa92470ab48c149018b064a9434c48fb8882111c6da48dd8006167c9e688638bc21ba21cec5df073917fe2ff886322a612241d988dc91ef177c2e448dd8cea19e400185a117be3124839849b0942177c2ec8c03138611bc235809d1471218e2ff8003070e218c1d9848d09f222d62ef83fc90c717fc46883a10006168445a88630a06123c5ef48d18cfa0ef424648b988fe123e24783e107ae365a431c3a10bfe15041c380030b421ce45268bdf10c612341de88b50a2a1a7c624849b180610542e486e5165a0bfc6c683e11ae9218e5ef83870cfa11fc27c88b525be1b944ed8b6705da2cb22ffc3a100061afc3d685a10b3e1e9435886af0bfe218c5ef85410dba1ce45969183149a2d9c1768c611b1a4f341eb847f1af1218e28e85350766293462592cf23264b7c5858c4916ce0be4393892310a6218c48045ff8b42122c8a984890cea0ecc5ef85a1097a3122252c0030d5e1ac42de86a1117210b425244bd80061abc35885c50d42126c45c868f07c20fbc65384bd1aba17fc07344bd8d5e16f41d1839d08c6325401a8c9f09b231da073c5a10b46366c6d18cbb01ce12f48a18df48bff16842d187c10bfe366c6d18d4101ce12f48a1806e917316842d18ded1ada387c07384bd117e2294461806f1bea39446a992c719a50e8600185a10b460e8445c86790cea1a0446886a10d621abc28983b308fe2f7c6248a4d093614ac6f28e171ad2039c25e88bf114a01bc6fa8d4b0f823332468c7c51b52000c2f084f891730e8400185a10b3e454c24688af07660ef445a813117bd) (ReplayFast.packedGroup 6 0x17643048e5084f716842d18c3d05ce1edc3da83b303f6293407c8586830305ac38a805d01ce000c35f87ad0b4206ac3d285a3187a06045ef83b301be147439388b5125e1ba4441836f0fc62eca0c0c16b01ce1684164827b189a1f8c3f08bb30302312213dc2c902d609ec49788830b4206ac1c3936b17650e1e07385a10fd2312431e8aea859305ac13d892b1222039c00186bf0f5e1ea42d087a50592460462442c98fc23544626427b80061afc3d687a50e4e0fac392418180061afc3d681ab0f4a1a3c492416b81ce12a402e87b7000616844b48c4b0e6a1f949c68c4917be0ef424d84a11806270c05d88d10302454a0b1c16306120bcc5064163943e0be45a0405d82d6000c35785bd01ce1edc3da85a10b4630f40fd83b317be058c28b81cb149a454c02e85a1185e14ac64d405d8b42017409889c3224a46620b1c16b0b42039c3da87b700061abc2d18c3d02c607ea0b5c0030d5e039c3db87b30f6a168c1bf841304f615b45c581c3070e05ac28b886318562a642c08e1b09a6133c682885b1b5505ae1c380e70f661edc00186af06fe104c13d856d038a12342e282c911f61e2c34e816a870f039c3d987b700061abc1bf841304f615b40e181c5091a1ed42d18bff02c6145a164c3f7073909ee07380030f1a1ecc3db86af06fe104c3d481ab0f4a168c13d859d070e0b2439a853a870f311461585bd0f6e1afc3f483bf17610dfe243840b22a50b262d18c41188a30ac35785bd0b8a2ffc9c2865b0c7615c43188e391c46216c2698d0c84f7039c00186af0b8e1edc3d987b503f60ecc2059153083e104c0b185170cca000c1ce878d0b8e17142e1859d04f61f94867813117a62f8c5f38bc30c7618c213dc175003e1abc35886a10b461bb4294829b022e35a470b8da71a02038c26e84b9274e044a0b1c73502c507ee13d848c82c70ecc2a040e78006039c20483870d5a1abc0b1848b05160ecc9f9840b22a619d45e98c330c1a12920b1c0e70b4230bc209841f00060e1c35785c703f6102407386bf03561e945fa82c90f9a19d423f84830e2e0eb461992df037604d428e849f09362d7c52289b517a614d461a80dd05f2058c6ea859d152a0dfc1c4c105164d0b26358859f279a22bc1b2881b18be2d7c16491cf18c10e1e2048481070e0e2424e84f91136107420985c90e1a1214468449d81ce000c0fd84810812177c2ec9163186612742098bf509362f4c1d983fc893b000c2ec85df0ae61afc3d481b1035610845fa85910b1e11bc54a89bd186d0e2620480e700060e242ef83bd25122f4a1c4c40909020e1c2cf849c870f0e241c383851131127627c80550d96217c2e4841d22a6074425e87ce8903039c9f941fb81ce16840fd8c2e877b000c2ef813083f710240738003090207ec41383890d5e14341d983bd0a062f4c24e92b122a61d7c42f848511ee1764235449d800619e447b81308903102407380030b3e104c24e81c503a2120c24093cd090a1ef4386856d0a0a22e45fa449d8826107420480e70006234424e87bd0f7e1ab41c380030b9214542ef8b0317e912762cf8003081212744688413083a0e1c07385130b92177c47d8bf48a27167c0018409093a234428a449d8d5e15b40e181c70e2e4f32204c0e7117905ae2ec865a82030ecc28940e782d61c5408080030b42168c61e849d01ce102454c84bf0dd2177c2ec88fb17fe104c23544bf8d5a1abc5c544098b4631142cf858318d2102433a93cd097e1ba2204c5a3188a168461e87a9036206ac620860717fe4d0c2044607988a1afc20981fb0d5e1ba44b285df18d5039e08085a3093a31142d08c3d02d61c5400186bf0f5a1ea40d587a50ae62374319933b0eee1a8435686af127624d4493886b12422a642ce842d0826118c2348571116e07145c4913924a629d49768c4101ce13a426e87231bbe181c3048a8892431ab42e285d90b42168c61e8c310cc5237608085a3093a31142d08c3d02d61c5400186bf0f5206c40d588dd0bbe458c6208a3917fe24842104a398ae6104c2c8846f153226f60418965a55a477a46ec003093a04042d18c450b4230f435f87a9036206ac3d288dd17fe164454c892d9202292a46ec003093a05ac38a86e90d5e1ab42d085a3020230f4216859d270623748929395137e127c8b18c4091bb16842d18101187a000c35786ad27061274622816b0e2a26f446e86751882248631d853b0c611276080849c8d9b1b3454c477b800634342258443195a34e467546cd820e292a24ec5a10b4630f43ab80030f321e5c24e841317fe23ec2ef91250bff16cc2d6cbf11c8d12766ac86af03f505ae08085a302d6292a1dfc49d033f2504441837082d704042d685a10b4630f4001816b153217fc595810b033e3114614928318ba0efa0cfc7670b46040400185ad0bfe2cac085816b1532168461e819f0de21ab435786cd18622e2c33a913d17fe310431d941c833f000c2d185df0bb250a4620877b1b6a3434941819f1c461354723477b8b4618f457446cd8b3e1ab435793cd1716067c62e45ff8b4605ac54c89670b4230f435f87a903561e9437286e30dba0d0c62284f9176212744a08883060a248224ec9670ef61de42b9857f0c662ffc2098c31090e11ac238885f00620ed41d1416b8b461afc3d481b103561e940b58b2b0dc612720b5c5a302d6)) (q (ReplayFast.packedGroup 6 0x97c10941a98a220f2206bcb7114b1034606881a901ad14be3ec887d10fe249c48893bb0e5514ae1ae8127106d14665298a3b0922290a289c7d702b215f494244d3a472055c96444cf909e2152266c45d091512fe10c821d0e5512f63b993a30e7d12a61219028894b08e403c8e28893b0c3468f448f86221c1c3a244859e1213747954483a1223e5220cc4191eda3d342218f6289030bfc1858b3088ff1b246c78b2288e303e496f44218c16089220fc7070e2214f220ec449088e3d2a20cc419088a11448864419a1b6112c861440b8816111422891088817435c22590be8813188c2144407880e3cac798842f1e5d101e2039061086a417a203c44522d50efe94f808c877b11b49b884748363110c0d843ad8c7a49b21d1c5d50ba2175c89143a19eb6112c2218f4487070c1c683437f94b20c145de42c98c7e190461d42b395ea2bcc3208c5684ff2fb46728d1e84f71c1c17041fb9902206c10e8dae836b07ac01e814125ed06c61c58939088a11047b441ab83be07844bd416b8c321922098c1ed00d21faa01bc03726a9039e26d8c5b2436492206fc5db1a2d01762bc92c124aa24da02ac3670cfe1f3a01ac2c30239000e02e85a30b4a015460d80e70a6a1c1406f8a9100061afc3d481b103561e9460a8035275e05aa01ac5a500aa305402e85a31836039c38280350772037c54884cd12b2000c35f87a90b3e06c40d587a50b92290c083813118ba34244808c27236e1d5430f8c230d1e3432098ca43182a2a4435f811d0dc6240461340e78b4a015402e80df1522133400180e71486169460a8c250b46306c35f87ad035606d43d28107026214b417382f51a022d74159918282df05bc35e405d80aa017426686b682d7309c4808a42806b01542d28a4300aa16940b58bcb01be2a442668c15091e041c1d1803519de0f6463b416b80aa169406f8a910006039c2004131820e14b46b940e78b46169460d86bf0f5a06ac0da87a50a3a14d460a8c25128e290a06fc0550b4a039c06f813108062f2a06fc0e70b4a01542d08c1f01be16445f78c150b2613344ac859f03f644a45e58c23071a31940b585c50ebe22ca0b5c05502d632241c1827a82d705ac13dc6631b6907ee28e80e70b4a01542d08c1f01be16445f78593184e15cc26685a31836000c35f87ad0f521e9429a86e9184a101c52185c50d5a1abc9c1917502d61ddc49d89270e4e0b9c17c918316b905ae22584431975039e02a85a50b42307c06f85910b2613342d18c1b00060e748a7801101ce14d437485c50d5a1abc213938281cf133402a85a50b42307c06f8591229e0044001885b073a34e45f7859312b2168c60d80e710be290c0b5939327061abc98486e90e0a0ae49d4866082d71dec0b5844b18e6050c666416b9c72050c65340e78b4a168c60d83b90801037e00180550b4a168460f85a31836256426680e701be05ac25f8c470b921c340b387a9036206ac3d2827f074600d489f89b9242209ec40f8b8303f61a7a13fc95902d612fc62385c90e1a0e6c1dc82c90f42146420d89c104fe11c2164c4bf0a6a1ba41a486ee82d7311c25f845b0062025c6bb866507461ba429a8c0081bf039c2668d150006039c2d2805517de168460f84cd0bfe12fc0b3895901bd039e00180550b4a168460f84bf02ce13344ac80e717de23ec06fc0df0b821e5c33140e781ce000c02a85a50b42307c25f84cd08ea0b245c1879702d50b262d185a500aa306c00185a1183e12fc2668959188e172438681670f5206c40d587a504fe07ea0cfc19f0ef109fe25f879727b507ee31986bf034627040f2879714862e9c6138779126a25044358883064a0dbc13f82e705e20b845ae41819ea216220b5c33f0de1039e2668b3c81bf217c28a856e80bb16948058bca80ab13340c080e70f6a07ec6d480df02d601743db805505920dfc2e4841d22a602ec1c3c95b0a5d0dfe073805d04f6000a164c18101ce07ec06f816b00ba1edc3d98003256a104c618878d22a609ec05d837f0592314c5f384a113950dfe5e98c33094226d2164c18101ce07ec06f838706fe0b221c3ca85153e12844c3437f80061afc3d481b103561e9448042c9945e294c250897a83f705ac07387b300061afc3d481b103561e942d181fb256a30c43c68a99188a24b461541fb83f6168c4b3816b00ba039c3db800317fe09ec620849f093626fc5ee80bb25e509ee3f287e10dd107ee2d180e7000617642ef87a5035606c43d4816b030207ec5ff88fb0f1a31142108c2b059218c20fdc7b30d7e4ad42098c310ae61e342378a99188a020c51c8c410fd24a145d8418182d6039c3db87b300061cd40c08413090e0dfc281853a8303000c07387350a3a01740c08c0903f61ba43f187e1173e301c51d860b083107ee07387b70b4606045ff81fb0a0605ac243841d0006255402e85b90bbe123c1d041fb8006039c3da87b70e6a07ea0c0c00301ce1cd40b5805d0f6e1ed40c087e10dd2177c2ec842104f623ea164c64115d1060600180e70e6a05ac02e87b70f6a06043c686e9084209ee2aa81fb8a8214ec1d981fa830305ac07380032566060447d85d90f16345a0c0c0e702d64acc02e80030bbe44942d986e90f1616b20b5c5a102d6060413d8307176509ee2d080e702d6060413d8bdf0e2a017400187e30fd231343748c49070e) (q (ReplayFast.packedGroup 6 0x4c6a632c0852465318e0f191b28d2b19a434a4c618186007262fcce509164f721d7d347075d095e429866d04ad31763e287b70e7d316608582fd0a4204a46aa836a8d6f17cc9b34015802a1ada42fc01510bd05be00a816e82c300540b04753802a1d4a62bc0152781312e00a93c29893005492f4c41802a467227cc01509f1294600a8a50851300541444c3f802a47b22dfc0150b7d30e600a9210986300548db4c23802a45f260cc01522f104be00a812e8ccb0054332401d802a00722e4c0150b911db63b68b309823104c4df4c0186f618c4014922c86430c840db4bfd8baa2d1a41ec0e30d4a20f20a8c1df02a12836506846e97ef00a41c84bf38e0a14d49d4485b838e216a5f8c53b08011e2e05d878a951310ec544496192c24c9a3d0c30f0f412f761619222835317dc0d44bdb8eae3682088c5d70221037e22c80de979f1c049d74bcb800633da5dec0031b3d2ece0018c909763000c7034b8b8006380a5c0c0031afd2d960018cc296bb000c7064b578006376a5a0c0031bf12c8e0018e109607000c6e04af5800637fa05ec01501792a5e1ae8cc894e344b47e249cf86d2273a34cc1d70d31297e3148e348cfb19f452f457b8b0215ea533c1db258128e61788cb8941b11d4502c591085527062ea8642937f02ec8a949bd800635124d8c0031ac926264528e4092db00a4987496983b649ba4b3c34f0a7525966c3834a92b71f5c99f49598172255248bd1d1122e4f224aac09d271d2536323834a928f07848784941820a053e02d814e921b08ac335890d0d2124d601585d718e924b639787350f9d24ae0ce807724ad24965f38a850afa2f7a491c4ef09ba42323e1c7c50f6e1cf23d7cfa7129a1ebc3e149218fae49ac1b64907843a3dc2480cea91d621aa477948fb8af2160c62648f783b607644ce456b8ae215ac3ab859c91bb09c418d46eb83be356c37543958bae0e5246bc7e50e7904b637f812c8f2b1e5433148d1a5be14e245ec5390e8522e63ef91b4916f0ab439f46c587d240ca27fc70705c506b625784ff035a46fa360c6c50d823232393c6fb05e61c9a45ac6f911ae24da459c1df21e122be7a188af1eb104b6257812c915f136c7b1489b9ac20b7244cc3eb2155218e042928490b707243e748558e0e0b7a1e6cd99079a0f8487148178baa090c322919111d11ffe3ef91ae8f873f3c26e910e8f5f147490e47ad8a724e0428d40d58fb202b424c86690c1603523d4c7d90c1628123d2c675090d1e86143827a81cf175c07347998a6a508a3c7c583151d1e364d881a28ac31f3c2b081d08f0b1e3c3c287ce8f1711748a9477ba7a2129a3bbc6e50e851d7e143831c8e4b42ec88084f31f711c8e7e084dd21f117fe29c8744870b0e141dc934b0bfd187e30f86210f9d1c8671d8da48e2f1abc37846d594c627640868a008d9715542cd46c9887241d235ec7c50f6e1d1235bc6db0dc21722350cca12231123e3f3848e8cb70b043cc93ca8c9317dc38283c88c63111401483928c13112c78a440b88163dac20586091ebd181e22186068c13102c2218f488c0f10cc85a45ff8e0a145a2f7c493174d171e01583928b6702ec05a84268b5b175c2e890a28a931a9414144a9a3060302239c6752159103e05d86c286af0d5c02f806112d90d5e4c4805b13c90d3e3888a968647155407c42bda14a12a479e42b1857a248a14cc451089638fc82442939ade2622120c62b0ab610a2102c0810c5e08f20e8cbfb0991073635781bf8aaa13220c2c57d030906d6250881682d744148c1412b8b761714378404180823bc40fd4041903607340e881bf038e0dec0208e3724e23524095802900d205ac67f8205053609046b380e305820ad471e8d8509e606d464c4241840a07340e887bb037e071c1b287c906c20ac41548d850e8224a2102c16b0256020c0208e3706c606fc0e3836106964ed41a6416b80824ecc71b412b808238dc9128cca822313b462a4041808238f408882b11acd044698b8ccb005211440888d49008238f42ea812b02ea0d8c1b082c1069504ae121836306c24c3c4058907058205ac3b3834c82230d9c1b182411bc610e40208e3d0baa18cc1c5837b103607ac1b28aff199600a4035811119fe038c0958d1d0f3211cc715817b09de299c5388c5b040a48b2095c0411c7a0d9c1b1824115fe04440df81c706c2068c3cc82c1069904466f180411c7a1f0c0e3834f0ade38ac9858e150a8a135493140418082136c70a84f319fe03bc27685c6808317541bd836306ca0d9c0208d490482378c30b843915fe332c014893300d6221c448888d22a22074485840f26f60c8c67f811105360a846b382930b8a35c2088c8bb0c2e206c0f58c6706ae081c6b382991c2a1a8c07284b92492152409588eb0daa044437c85010ede17bc999420790b207ac35280e311d61fac10381088647206c0f592b91ace1a942d94041808217fc70a86070b59010667f86190baa319c40d835725fe359c020860722e1010615080e30d4a00ac1bd81eb110e2244446885911d62074020890b02120a0c2f787f502221b5436b81570646075c6674607888637f22ffc36306c217fc66582bf262517fe07787210b8f048471545b391d617b471845ad8d4638c41bd881b0bda17a444387fb1931167e2d4927c8b0f04343ff880e8adb1a8c07293148a23) (ReplayFast.packedGroup 6 0x1964328870a9b8b05a40ea80f1066d0a3604a809d003a0d440b4828c9b871f042dd91d29a73005c69c4dc180160f226dec6b7078e1c242df4dbba306490a198c331047536e65fd91f69b6f0cdc1a84db582ce1d925e4c7e7179136c600583c69b5f01341074dad83c6068a6aac7891aa936ae6ac84c29b53194c3c38da78e161d026d2c7bd065a0b8260ec34d051e30726d1c30f18de1cfa4a6c94d06a135d66ba90e707d247aa6d0c345067a367e0f981f500224fe26cdc6a903a9366604c8d049b1b36341fe4d9785c60b94153831c8e6f475c6f38b3d067e1cda6cac7c30d7a31bc18a4d8d880614d48564d858e0e0c3c45c4d838fbe2d1a688c1f303ea003c6884d7f8f9608526bcc7410f961c2c10a4d759e7e3d241ee8e669ae70b543a04d7189de33026b7ccc109e643525a1cb1b16862882146c28d066d35b63ae85c88b3f167c38685c89ad727fc17c8b1293571504817853893372e0484c904120e23e5c6c1804320c9265e4d58977133628e44cb4d69802a31723b0c7610b91359e1b386b723111a868f486a09acb3c3472e81451cdd358629c87df205d35765fd8d5b8f9e47da6aac7930e81354e7868e649aa306640f44d4f8c824b62365c59d0d9611ba6a5cd4b1a9e13bc278906c9a9f419c279909e9a9745647c684ed1f31352635b83c487a735247d58e8307a63ec26a4cd4907d20f4473d4d499cf20f747d0470b8e1e1c2c2e4456f90be05bc2b74d458a120302315c62b0e811cde2dd83a88e631cc439b87409a8313cc27890d29a73006c09c4a6d865e01f42064a63865e075205ec1c5039602f453691888dab298c36a8a449a6b1e1c3c887408e771ccc39d87409a5b1f042dd8b3c9a5714243894d238c8e36fa03cc079018d343e9ea8112994b343c6528ed307a23b72362d02b1a461b1474c4d2387a20f4c74f4d218fca31bc68ecc4b0e7d2606045808913011aa61fe850b08050ebe812901b203e40847ec901d202640642f6837d008e11e435481eb0ba20eba04fc64b110901ce039809e890b3c247928f2b1e66038c2428ca29a2f005c7174bd58bba2f52688c5b90429343667b865c9a13051c0a08fcc8d6b07f440d86b505b2187c2e44d078e2204dc64e82888ad7140c2b585989a0b08540b0812f03a934062ea84430ef623a267fc7bd0f661cfa0cbc197031a075267dd24f094d33e609c81d48f2b17643ca4cf798961f1a67acc9d014525fe9d487430bb2312a4bcc0db01b2075238bc5df0e2d25ae4bc897f12de04344b5497f820e042c4bf497992f226440828982900b201499a4cf383c605940d14cef99de26325b8c07f03a9284642f856881af2dc450880d699df2b5424b8ae2896f454445d93e9001212da676c8d30a6133ae35a8294892b12546294ce7963a2c9424a8b2e8acf159c42dc62b085515962b2885a99af309c24b89ca99a7217c2b74cd18eae05ca667c16d02d200721e7c3cf1b3109463358250918b078c462494780b607741829261128d333605e826887030964102404d809a01240ea40438bae00a4352837d01c613cc8b880b105421fd4443888d03ae46340bb885912160e0414186d7024e1d3c3e9877d1bf6247409880431069332e2488ae29993175c9104cc385420e023fac4f30fea472c1ca4cc19982330c7e484ed1f49330e26a84d71f5d33067078fd097931c1c6b547298c160c2c39446ab8d562b5c567863b15b51aae5e48bc50c822fa2095c5d926de04ac35586ad151a197265ccb1b067a2c52025c7c50bee26fc1e2400b8016012a35bc00b0d6d2a360058a8c925b002c496472180161c8230fc00b0c3d1586005856083a3002c0e8478580161e12252c00b09490156005805497f3002c5fc47ef80161fba64ec00b1c752fee0058bfa98ff002c9e64c318016394a5a3c00b27bd23fe00588fe94cf002c9c446b580161ad2464c00b22a9231600592d48f9f002c96e475580161d523e5c00b23f51f1e0058c308f73002c46240e9801603a23a0c00b0f9d075600581d483b7076c9e28a668b530d0c0fa41d38016012c1e241cf8b6a1b5a0e4c6b119f107060668445168d02c62eb8cb8801716a40e0800b0a76152c64e821f0161002e00587cb0f721f1c39f41c180161f2c3dc85a90f8e232400587cb03a6073c3dc85a9038207243e387410a963612005c0b1001608743e5800b043631fa65ec2b523b91f2e14293b90f96074c3dc81c10d3e03742584cbb801e084a65cc2a11ffd1b463b386d0996f45c4443885901c61a941c085d722e2327c44682f926712d0e1768b429967003c10a4cad868e09f2653c0650039328e015811323960e42650c5d100560e5a64fd17100564de264dc6e1276d31d663a8c14993323ec54d4c958aee15e45518657153d32465d5826b160d323605686690c7a4652644c4991829321e2e285bd0cbd320e3cb86609277003c9ad4917860e182c48b41ad927e21dc49d88c703592a3634e8a8c9903193c32a85c88b4f169c32386e30fbe1d5c3ce87cf18ef194432c8c4a98eb12646194c73868609d2637c6e50dba17225f6c271125115b66728bec89730a8c0a0856c81cb039426e84b89227175c276844d0eea46144894c6d878e23ba635c75719d9318e38287408a4f149c67a4871845621c497441678b22059c6314c6995ca27b42908ae88097013c0254c678afa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c7088e15058b0f8c680423d812249048bd919904e2003c47f81f703e647246db87e10c8e1a7a01ec09122f63bc4137802119ca09c406483c5135a16e434f81f503ee1ecc6ba801f00660c6c5f688031c2238541f18a6700790246778802104de081420782c5080608f41ec83c90a6a02421ecc00f002e462c0fb423d8b7217049c581f681233bc41378205110a09c42378ba3058a100c946917b004233946ba85090a060c6c1ec823d23ea004406e8b0d03c602441d843d99de216ec2e2875503ee1ba401983b189062fd2162cef104de0814442846f081e4a348bd802119ca09c41e18d75058a1f9485b869f1a2e3522162cba30636487c704912f058a2c045e38b4b06fb07fc51c42c580c20a1e75983e11d7d070614d82ab057e36dc0ba848500520232081c35106aa0a1c19b403f85c61d7c172402184de09c42f4869f00422cf42f091d70c8e1f343df87c5050a31745a740218bd21a7c33986710f8a30b4138826f0d0a4664162802121ca3b7410e83b1200500861ec8ef107fa389c3e280c90042481465d86471b4633ca010c37d00423c7c10e8e7280433bc408180210ba2173c3b990da8043008401f8ef1043a4a048038ffd1fc63fd40e08445072607b40349145112230045248f7682073bc47508eed1d263b4c0f68069008e1744014844504360e4c6008ec11122451415a880b1d0a02340818b1c86fb3bc48848f011ed6435c2059011207600fc01081eb00d21dcc1d1839303823004448928110164284046914501fe3f4a162c5e90d3e19cc3388c2d04e209bc3428ef11c4a46643e283fd1c4e0b14689837d07632ff4902437d86fa3c5c10e8e6886fb090c74c821d1fb90b1671283fd1c4e0df43e282c5240a32ec6d1864707610df692087bf085a22142d98e4501ba00440f181f30c8e36da162ce2701920b142f585cd06fa4514308877b107623f430c8dfd043a39747338a0500560e4c3b389a09bfb087473548fd843a39823bdc0c91e2a397c7888025072618643bd888b1c362812308ce6d043a3c6a1bed1990f8a0b8c7ba837c8bd703247388f231e923c746fe86190baa00941c9821911160df48c791450c861d9c50242c5a33203241218e2d1c1e0b142e685eb1c6a0ad418e87150c2223f444786311d2e08747ed4e358f8a0b8c7ba8e111c6708747ec42c59d3e3f8481a8773043240948a28425140a004416289b70b1e3912716ce9b206e38ae10e8fde9c4f08147134dfd9c563d7a67dcd4b17e917a613782710f6a1ecc3dd87e10fca17a41428b4e96ef070c6ed8093013233ea5a7cef11c4a34b41fe8b4f12f22cf42dc802f23ae37f465f821116ed2d3e59e802f23ae070c5a78e2d012636de1558db69c5b19948a4853f0a852d3e59e85b923ae37f45a745e99de217a2667cccf06a117a61378271185a1ed43f087e51c4a1a142f48cf387fa46640648cf3228a28147134a4981fe2922679c3fd1c6a2d3c79d90a120d6421c95e85d11c592ff66fc8cba8bd309bc1388c2d0f6a1f843f28e2523320ff47198205076238dc2f48bfd1e5917a61218bfd20350ec6719820507fa46641d88e3717fa0df61be8e111e723c8495e8f2b0b9a17ac10e88e90ee63c4c44382bd197617a415586a51e490ec610283fd2332032471b83b117fb4514502c2b5084a4edc65e834d002216ec6798a05084d0ec61218e95204a4af4401803f0b9a23a45fe821d110e3f644498cbb07620afc27b853f23c538de1738b4f1c6b0b8c17082ab197707d40f985b9197538ce1fe8e269c630aac67483509c5b12ac3184e2b9e3a20ec7aa4e298c6211142554e2788de22145e1442b8856157423a477b9e2a3c6423c877a9c4b3bc44774d139e9e090c81943d99a260f6487283ef1db90f661eb83d91e01388e90b831c8973008c25c477b88861dec8dd4b7796ee0a3267dc12f063520ee41d847919f52e6e18583051735387e1aa8351054e33a270ec5d509da1dd494e4e1ba31e1d9c3214e1783fe2d2a6a9cf81202a40c4058903c8087239c0214803a0d63cac1219018807b46ec44888031c2e090c7898d530079385e7ec91e3007b00f40314e15a03e3cc412190869c233a5476082431cc9383e23c937b2856129a706d2a71441381e1878cff05621c1c18785fe98631f9439e87c90fca1cf4a118c309aeb1c4409b82e305520d3a1e1c3c1078632962dc93448d8b35d436282431949380e0fa81f30b7600442134dff855633a26f9d023212e090c79a4c318f7a30c2197cdf3065e074a6fec285255537e615582b505c137ce11d82390b8237ca60cc64d0ca630646d34df18f0e18843314a2d946a286c4e98513145937b60ee89869bd737ac14f82a31f0d37ae7e0829d20a91dc604887709acb1c2c1704d539aca354a6f4c3511c3a0d5265ac6210ec901f603e8cb499c3077c6704c9f89e6327a181c2f906062c4a286c50d0e81376e1aa8ddb06a1379e16f89288e571f6439547618fa6314a3aec3370eba1d826f2c7af1489378e9048c349adb05047df4d0380ea340c9824a6386c61d044a2c7b91ad9240665480a6896f3b0473b8ebd12023ae475a8ec3128a151425b8918894b298c2524ddf98961cf26dec7e11b7a1d026edc2a7066d37562178f529ba71e5c2ec8dcf8c3e1972316d0c50e7e1c1c10b43318c5a0cc2674c76319d1372e64e80a69b8f) (ReplayFast.packedGroup 6 0x101c1d78b0104562de2255d0bd21663d1a004cef10002100c912917b0d3a17740fa869b056a002432687871076219c5464009800217740fa82b5244a46641378ef107fa339415582dd23e600443b9917b109a1a74138829b0066007c00980c9117610b43278d1d125200242e185e50f160ee435b83cd0ec6216c18f84cb090620f41fe8ce507961a14255921e907b41a481290a31f36410c83d837b0b5a187441e44aba35a17442558396801309c400091f3001e48948cc80110bba07d415a826f1de20ff467282ab05ba1a743b988bb0c9e3474494842d08060f2c8bd884d053600cc34d80c90b922fec241906f07921424531835102ea12140049069204a01a41df4009a35a0efc1628009194522ee778800107fa100c912917b0d3a47cc00785dd26924d5c33186230c3e103c3248d2a8adf0ee41dd856e877f00a41df8bf6915332a41e4489983be49ba433c59f0a7520ee329864d0d3a312c68e878115190a0e2f68282903310bc7aa47f98e0e187c6d147bb85ea2d223bdc59b1b261dec5d58a2107aa29ec0838f988f170ed4616477b8b3618cc3bd83d512423e645518107186d1dee9f0926f14ad1de61b5887d118e49bc6268b6f188a04b461b475f813a1c369208dac8dd30adc23184690dd21e2c1fe917b233249041a8873b11fe059c8e383c88dd30cfc40f859a8b972eac5af85cb024e2912373ca2b172a2d3436fc12702a104ae15c812a8c870a546104611a65619222f5cdf1125917a6920917b23463702218c449086211047a045cb82a229121eac3d5192a32621eacc3707aa30ba23ecc0317ea15e454743d9801e0c8400543d78c660dac93787d710f624743bc83d507ae1b1c61743d79bc62a721eac57d192a2a521e7c749079a0cfc3b18d93172e2f9c492926e879b36d41a843c3988246621dec213001e0c84026432f8d5214ea190ccbf24810b167b7821d1ced0a361e7828d079a42a41eb90cc851b49941ea8898850f385c58042838ba220641c741438902050c17d8301144908f68ab930c84031c342fe414396620c2c18389f8827b437c84184451e6d04261b2869d0d3619346d440fb96022d2c5e38a2906fa2e4a002c59b0779000601e800500021f940178b0d050a1cfa01cc03907de0fa486040e58e7a0ae435e4091801636340e94039a2120f8c45440218f761f3434f400184e2000418e831b0122001401e826f0042339490b8d97009e11cc34f87b30fc22dda000c03907960244002803d04de0084672868501923bc48eb8b3d005e2c342dc85cb01ca2fb4000927a81cb347c1718c49009e01dc20783c880032e0400080e5247a0a6c15f82ab1c6608740f68d1b1fd63dbc7fb8fe506f60b14012844311d2038c05884f3027a04ec35288870dce26bc42c80af10ce0c8414140e5853640948428ff320d2428c30c82bf05560dec012844311d23e6c821888701c61a941038859045a0a0a000c29b1d6e3a2c11e8eb31d86000400391bb110e0aac100885902123a8a01cc005007a09bc0108ce501f6003c00b804f23ae0394624803917da49ea072c6df11b900e6064868504de00846728ef1000a2cf42e580fb001e00f400b8c4917da0704048803923ae2c3411e82ab057e039491e829b01b6020c13882870d3e1eec3f0800b0316050c1a8428781921a14137802119ca3bc40028b3d0b9603ec007803d002e31245f681c1012200e48eb8b0d047a0aac15f80e5247a0a6c06d808304e21f34323800b031625340a1ce31063e28b410e80591fd63fdc7b78fe52376038c889854881cb3bc483490851f36428c82182c5088602c40a191710d4a11dc2a188870786140c45d84f701ca423a11ec29b1d2a3afc7458ec31d6607b430c85ed06f60aac15f8ea31cee20f4352802b01c608b43fc41c1a41e0a1c1f783e320d103ee048800501b60364010827123ae2cf401785b923920f141e39163081e1eec3f0807718460a340534091800a036c06c826f00422bfc048804f09490246137800515fe01d404887c10b82036494a8021079203ec06d84a481f7199401886a88123001413787c115fe170406c8075252a036c1978020800b00143f2869f0ce619c48b1803d00423bc4048873f01f636344d6400584e2001401fc2b50639001601f8005007a09bc0108ce504e249447fa90a1043a384201fcef1000a00f4137802119ca09c41028cb108de22148cc8ba3007e0c6c93d4005807a008400287e522c61a7c338867301221cfc39e81c101f60f220e0c535078a03ee00784248123178463781f4807b1ed49d140059de20084002803d078614ec201403da33209bc0108ce504e211dc8b183d90f6a365a002d1991de209bc0108ce504e208f42f5803d080614242f480211de208f42f5803d0806140c1e58091248209c4064831b17da200c70892d30baa00944748773110e224440580fb0d3e1ecc3f0800503ea07cc1a685bd002611f2002c37b05360aac15f8db70382120c0ba8005001212140988ca31ef903ee0488e111de2200c2ea92d311d2222c8c7889110161dcc920919904e21a143df867101f607d40f985bd00260a5419b894d069a078c6e6876701ba16cc88e864281f71efc06482ab057e191c52880fb038207c465345eba33209bc0108ce504e211dc8b187b507b217a61718d7506390f660488ef104e21a14064831b17da)) (q (ReplayFast.packedGroup 6 0x279a072c00100121f94153869f03b618cc138868501ca0d945a387070c3e1fe43a48cff0d5a4d2416183cd067e207c5788ac914ca0f544b440e580121f940728773205d039600487e5054e1a7c0ed80e50a721f9400082a70d3e1d0c3a2897f0e061c143278623073a103c96180fa83b7315c38188b881cb000413880e502cb360456440e58012076c5f987e500020a9c34f827104de1a140b2864f0caa312c68e86bf058603941a88363103e2a343a4877a854f19c43398c6f18b9059600082710012059456f81db17e61f94137869b01ca0d441b182a70dca17aa153c73f1de20ff432480171c264e4c20341db8fca103c61683b522c6188c2ee8d2082cb2fcc3f287430d7a4ea43bb86dd0d3e1c0c28a8c81081e100430892c2821307f410880b390361f2a004c0b302ca00243f082e7000209c467182b50696201c18e875902121e748b182a70a6a04dc55682b718d6076a15bcad5077a0d8c6c48adf0b3205c44bc8ef120ed0a9e15a800104e20eba0edcac914ca2bac0ed8ae4816709c400487e101660c7418d864702121a7a059c0b3100e191c3f0920b179e1a7c38185be82cb00241388349063a059439980090692201c1b287550002042439c937f0fc242dc34f93bf1b9a06842c98adf08463bc4442416580120d2440380b38e0e0a045e787830dc230e46c1404b831625e2004c009009609c400080b31591002602582710002059415b800906aa0c3c28e82a715a90ade3f2835505720c8439e812b8c9e1954625404b82ca0b9c000827102560c7456482b7009504ae00082710012059456a81e3013a03748bd9199248223fc118826f0fca04ac28e87330a720a9c187834d0f7248641b691450ebd0db61a687e50b220db461082e5216e339423188ee86db0cb407c8d4925bd0a9e17383bd06d904ae3f28165013a45ec8cc924111fe08c400482a726ea26b434f812b18610a9e0b2800104e209bc153830f075d0a9e11882e7054d0f3e56d8ac114c2144c569416584e2059401f43bd80c227b20b2cef1197a4ee400481e30fca000434f9163004219c433982852482037404885b311de05921b6cac913da1b7c55c434f8d3e458c4db43218fca0d5415c93a4854f201c072c33f01c90a369a4869e84af156c2cb4165910a2b3a07dc28d15a903965548ae30cda0592004c0e505ce0004138831d056e0024564804b01672bc44f68aef15ca37dc532404b8ebe0cfc2b98320801309c4072831b06ca0c7415380fb00960b9c000826f00120fdc85b8c2d04ae078c29d834f03fa0ef456487cb0fa20db443c8853155202cc5714257809600241fb8c2d01f642dc13880e506360d9418e82a705ce09bc12b80db0062340c5bb8dca84af09c41a890b7007a09bc000924123320cdc6cb822903fa364c564836b10f22aa412b8ae280130394138831d054e0c6c13780090ada0d3a004c0e501f60022190caf115de2b9455f86c70e9e2482004c27104de00f485b8009080103ee02580fb08c6119c8bd864f0bb60394173800104e21a1418e831b15920adc385875f151a0d446c987490ec60f5c57840fb8096176c3318623081e4e6c6f893490d3a1a6c072827106360d943a0871117e203ec1e4413388b24db2072c04b000209c43f281330d3e00f485b80e50a6a0c841d7cac913da2ba45568ae503be3162190c04b0fca04cc34f803d216e039429a851d0002199c173827104de0c3c5788ac913da2b940b28d0b067e29920b2caf115922aa45748ab9157e1f5c0ff886881cb19c43f2827104de235c07285df0de21ac41aa8c2103c61f048cc8a5e82671f94025800104e218cc34d8165260e0d34095813308021ccc39d881f0e920c845788ae50aee2baa190caf1159222644f641658096176c34d86330fca0b9c138826f00021a1415b82b9061e1e6409984010a3a1ccc353917b0e761d241988df10dd21d7c70f8d9307aa1de456441338bb61f9413883f711ae377c3de87c90c4a193c311840f0c9203ee00783d90642078c6ed404b84e20ad418e8271056a0d541a6816506c6078c9dc87e522c61a7c339809107f90026672831b1b2e072c8cc813316ee1f0403a85c1252a0f22000c00101f6195c3268009244a45ec34e82710bba07d48f980330022003c34d8ef10ee60ad4025879b0f0e04245468dbd1252167c2a08c2d11de352c29193931e6a44cc5e042019736286c1838a3281f70004912919904de17740fa91f3001e03ec109820f0bf237e207dc04b000247cc0079225233200248bd869d0d3603ec1008bf90a7a0004912917b01f6466434d869d1de247cc0078033001217740fa82b5009609c415582dd125207041008bf90ee62fec2418b970a461b9c5a68bd71456499c51c420197f6170c1e387090a82145a07dc0011de248942ee826f04e200240fa82b523e64664008804b05560b7449481c101f610b43b99241109a0a6c01980130d3618cc64083af0bfa08043de8db702ea078c89f878d090a14fc291857313350ebe0008ef1244a17741378271001207d415a91f32332012c15582dd1252070407d8c810c9e45ec34e80330c660f3c35b40fb9252198c311840701f5012e00091f3001e48948cc80110bba07d415a82ab0ee60024920826f109a1a7413880131de240bc68e873f19fe18b427f86130b8a193c311804b066e367447784cb1eea) (q (ReplayFast.packedGroup 6 0x28fe3b18268935b25f408d8b3d0a864894000803d05560b7c49487e906861a7c8b184c7135a3b6451c8be4947b3bdc73782431d3928161858be49097031413447639a3e072c8c4870f05c51b66502884b043e086478e45278ec6291211dc23b06160bd45ac423b8db228fa08dca31023508e612c8273067208ec293823894730c2c36c4a3192fa0b043a14a2b842a33f4108825f107a131a512c01702e6013250ed32d196647ca003c0070721284e139827d017209a2031c02500c5283e2e885d52141282e012802b1ced282651e863d1481281e8128e331d29281679c8e65043a3c4a3b8c275005914a6518863d1469046e778852881d333c45d0402d805a1dc408d80d901b603a203ac075014d27ee31e8be681ab016c0ee80d492b3223438d8cec8a53100c29446d985ee283a369c95904e516c636c85b10da516662cc80c093f318f43ea8c6693ab09b4672497d9c4225f212ec25d1c5d26de3828c6892ff13e44df42eb92fe0bac17f8a0693371204519830113f525f6947897c84eb0d8413a497d8e8625f4294899a84ff09fc1078ce5042204d49ec499b8a8607d24bec7430a5212044ff899b09020c044db8a3300be25f24dbcef90546255c740499b890200040a18301146629643068ef5043209ac65d900c8ff31f9c3fc497f961e0bd44fd47f98fca09f21e6c48106021fe209ec3cd027a418249cc49f1325216e27c84868fb743c41b78edf18a109d61b3827384ea09ca384d1ef09151ba623a846f0ab6216a2f7c5c50dd110765068708836324e40d8841c8897127c8a344378bde267220ec41d21a6112c7a3443190b2330a190c321086210dc3ed44cb98122eec265496998a6272c24c8c2692cb2e142a98c2e926b1c1432387df0ea61d022bdc57b152924ae2488c1490d318fc434492189222c9247fc0010cc123f6086810b13a92376139923504f909d600082749033111440c48d78faa30da462c681215922ee9c8848a886f113c21b4899869e11ba434c08b0491153e0ac854e90cf122c06041998332063c0ea485385ce13fc1eb483d832a062c0ea481f9ad62cc240bc4710a7503d618582f5157503c607880f4888f0bd45b9437d86fa330427884468e7b1c1c39e480595b2182c56b47818bb2187c3c0865c85f70bec40246278c4e108a0dfcc050b8a06fa1b6c56506d920164fe830516311b968ea86e48ff30bac50947f58cce247a315c7df0e7d0bee17f82fb1439189e313862a8fe344ac52944c58aaa13123f6c61910091f6e7a1843d21611f2e59793e513251dee85f877b21d91f1e6c183148e4f1e0c39347c1968e35fa3ddc6e10f8d1ee62908b2a8f330bfc522478d8fbe34723c5c3651b4d1dee21d8f5e8ef309c429d42419c8a09043a0476386160bd45b0469589e61a523b0d2a913cd0a2638382888eab28f41828ba0870714ec8c1832325bd0dfe1c1837e8e8b295417a8b6c8e7326a45f78499180d1cce91d83508e4f1ef43d9873c8e131b2c23a43d787ae2cfc17a8a448de322e499646e98b7a1972373c49917051b965e3860b17891b7e0eb81070b0629d236ed1c701651b266e386ad8c8e34d234ac2a1196d12e626f84b88ce7124434a41ad8aee06b22e1c4510b8516fe0eb85be8cdb0004691464380561fd2316c7db0e4d184627989348bfb1f643b0445f88be24aa0d4c04f035113262aa84570b7610a400d85bd099117ae15583290b7a16ec72b823e816707f405945e58bf21d021c2c38526e9170e30c88168b7f04a43f8459f8fb247922ccc48b19c915fe2bf8aa28b2f0ebc54a4593a5e2031a04fc42d013d110622084430d91110683e842f210d0e4601593790721103e220840e8b0b41847c984f3211110ae215846e87b31fb41ec456d8ada288417f8b1a8adb0bec18289fe889304bc1704431864243ac7ae843b21790c862188320888f13646b890ca88831124220844720d5149e2e080170425145e706830506162ee2265cc0917fe2e7c2938a3a8893421c830844d21050f3609e83cd08923caa174cb43099627fc1748a0e89970bc417e8b1289572c5c17482fd140d121652b82f116dd103e84e90670886420a07ac0f503a90f6650e82ef14110f5e18282ef14150f563f2873e879b04f483343bd8f76289a1d7c5810b0a30da1cec39d1cd610e4739439d88a210ec771437da1aa35bc8638cc086db1f3c0e84321895642cc6ea43079dd242f41f4910284e3167c3a0426f8422329410741db809a084a08bc355118a0d3208acce507f903ee17d83071661039608a8117003900269a6919a8003076c072827104de000477891d703e607d49468cbb2332490400985bd0bba472401e84751b2e0a5432183370b2a0d2a000c00104e2076c15c80e5001209bc77891d703ea32ec8cc85dd007a4af46cb80fa856f25941aa41db801203943f2877303ea317477f40e59de20adc072800904e2000415c81da856f3bc415b800904de0ff467282ab05ba0b7c8cc922500790ae615c8acb060a27c215cc3070616278a15bcef101ca002415b827104de00045f681c115822a9456c8ab306fa279215bc0e517da0ff415b800900021dcc15f82b90a06120c57242b981ca14ec15b416182c2333a15bcef101ca0024000827108062fb456881c11d7642545608ad91566279410e8a3883b7070456a40fb954e2b0c5708ab506fa) (ReplayFast.packedGroup 6 0x8ee2ee869b23e609cc49480110ec618941344233855600842ee83fd08061a7434d836106860d148f9800f04664d249ab8df10cc62a34311850907921c4c8a981cb05b908ce0088241080502f6744821f04323f82002c0bd004200142168407027a188c3cd81b18bba198a002c021248e09d401084030d3a1a6c00287870c9a194c3bc4005804209d41fe84030d3a1a6c2ee825b04e60014046d39b0cc637c4134861f0a12359a002d269017a0f2c010921f04b609cc36c87730b5a18c4448880b110e45348f9801f0026004400782ab0a8e177413a83fd08061a6c4c1864f000a05d419f81b104d2281c3b18069011a14ec06685031cfe172a002c64f049a1a7434d800103d20d44002831f065e212c6748a0726e201a4119861d04750cbe5369219066a33e212dc02123e6004400787730bba09d41a185c7079602f4010921f07fa100c34e86d924d2281c2d68631110e454412d93490cc6188c30f823b0a12390423b83c884b7100c34e869b048314ec002c64f07fa0ecc1dc8271000a1d6c64041b1880648648f7846d065e066205ed2250043008412081b1000210dc1fe4021804202f495e42418362008405e92bd007a096c44241b1804202f41b0837706ea10b401e81b1110a458c31382410aba11ca23fc759069510ae6ff8354847741ec7f6821d1d69008611d800107fa0084215843791ba09cc49487b7147d10ae05e83cb243e0084215824d0db249ec5039269182e283c8bb8630885708ec1394021807a08ec05e8021174611bc12dd1ef0652379a010c3fd080641bc00080bd04760084215864b07fa00f4201898311ba09cc3e887e104b61b6490f87730a8e10dc60481ab06d621f44938593096e0d340fa81f3065216e400782df0792140c23f84830c5a2d5225bd21f07fa100c14d82ab05be12fc27b86a90a06066424184b7019a269225fc43703560dac43e89271812132c0668997134e1be425f45938a8e167467d83548857100c23a846f1aa208149eb855d04b61c8211dc37506ee09b405e803d22c610ac56f85931476120415582df0475164e2e3927b140e090c36c447388e601ec6cd442b8d3e19c4237859300fe10aa2c9c3fd00420004239800b0d52164c0ea4721865e07521ddd305067e370a05ec00100820eec3db87e904e60ff459e91d7057e00bc39b82ab0b7202f413443bb80820eec29d470b805e3332239c69f07fa002c2394335846e1e2c385833505bd0eee00088dd04ea09b41ba800122c60ff435483bb0e42062c4be481f83b225ea1e6c3cd103d26862ea89a12375260e28e804092fb32746454975948e29141858bac91532fec2614437886e2e7a426c99f050e3a2a296cb310a5a27fa220c44120d648bc83047afa276083409b88a9025d1dde00c8a24890b183457943bd890a0ef2396c72d011602244c1472d951602144d246a199620ce494645c784da2964946450f8a1e356a294d3dd0b8d10c63f49162877f082c139435786ee0cc43a0411b8776014a020ca31023609fc020835705723bc4201852886af046c13f804114be3bc4710852908621a8477a835704d60efa350c60d100914a675d909520ca0fa4402443193de0c2c579427f808209fc21887e50d7a47845a385290d420592294c0010a511a8621893a90e061f9435e91e1168e09fc136821114bd10c613f8001008210c415c85299d7638841ab443184fe0004020826d1c420d5c75d8a5f1de20efe6728cdf13ca0c2c56c427f808209fc4db93a886db0db40ea427f80821cb202bc0f513e20bdc4f0404194623bc408d8a6312fa046c02b804114ea14a413f8239080603241df820112fa015c0208a750a520d14135932d0426003c8f943bf9e6a4194811843100d21e5c3cd909921260afc22784ed1f2e05ec1df452994ea015c13e897d0082046c1a28661085a10c416082bf055614a410f8ecd1d023be43088eaa886319842168ebb212a41943fd82c1057e0aac50e888721323e5c82082c70861171e68f83c1138a17dc171427fa44a010608d897d008209fa294d0cd1f96446c34a905683530b7c0d482dc84ff297c11c8a3d1be6087c53d8a4880833bc402b811b008225f459e85b90a86171c06c80db0806298c100827f149209ac1a282130d56339463985290672006451282bf0616469c8b78e5a8b8f388402b827d02362cf42a185b9005e3bc4020897d04fe29241558cc5068a0dd451591831b62337c502852884ff29844268e8e83db1a04425405780ae25f43bb91e1054e1f9408d804114ea4d143e040578002046c020897d1de226b453a82390d421a6c34e91f30806298c009801f0066015c100826d04fe0b046dc8de50f5e0c2c5eb405794c6100c75d90951e6a41947cb90232102174422285c703da01a4066889112ea202c02b808d01fe3002350ca3d05820afc1558df314a2100c35086c51b7644ea350cdf31466087c3508a7b9eca090c81c4a758236297a531cec514c63bd41f08ecc94c70fbc1f190cc94c3086c10c8ef494bf3fc452f8ef504363a3a52fcff1109b087c10c900c8c4b1a7434d8625109a09b449492bf0f1529661368339196129467868d090282090c7bf49ad9de2000408d804112fa2cf401785b90a8626b47108a5104e608044948cdf0416490c89b8d0694a300041368343098e084a524d119043e3bda4d6ce211359)))) (q (q (ReplayFast.packedGroup 6 0x29fe34783e100411eee0fe881b0f751a7e35280e31a1d0dbe182836e82571cfc095869e8e6f0c2439b4a7b8e9a4a1a016c19d005929d60f385090bd129b6374846f01521d02304cff90c123ff241dd2bf1075057e014815f24f1298e1b4827294c3120c7be8f9d1e1247647c64a4980022c2a341c2a118f108e612c8239251904e62858138842f4c94341821681d303a43208a4893df27bc753905107d2412252fc65f0c4625fa24dcb2109362cba52cc4671f5128965128ae484e31e443c3865104e129465cc8a8717c2144c5f44139809e04e2524c63f177d291e1598c0f0c7a3032504c0011a9e00045044a4197b64cb46694a3f8a7643742a04a3d8a0e356a519c34704e5265e35b83c6873b0e744cb47098e12192a238c471230528c6028801c9457192c1394a2595e2160c5324a1da10e286e776821f2211283e83389231f31281e2ee865e8b27164c77d8219201d28161308d7293e33b6c54f43a3874627c486c85d321ad27c62e685cf21b527be4f78ead07c23a924f7c3ef07c6412a031c02525de018a3a3c063004a1d1a4f0c00113c120162dc81f48c1f2014242c60f0909279e2eb918493c3468c53849cf939e3d247b5844d1ecd273e4e790d7089e447a4e7c45308a24342029c05302c11e063de87b30f0127161b9827292432c844908b2e936f09d46e549b3936603720d9c9b7036631424dbc60f0c162f8a4d9c0b904e516360bd858c935b2b7c6658aec836718345f241ab835606cc0ee899c903f075c40f49a78bee0f220d9c1ab1441033e0d980ce934b110c73949979da63b1c21f8e66932b17441c74721933a1c845db4291852233aa4c1c2751b9d260635183ea920f09d413845cb9cfe241c2e5477b8e1e015205fc00f003202fa21ac4350ef525f626c90629273168c2d28c1a8dcf02cc10b45e58dce2e32108c211240a471c2f246939fce3a9c10e905084c726d42498c1480f3098c03c43d598960f5226bc4d70d2520666c091e6886b206421a48b787fa33940024577964e2ccc2bb8b2c86cb0d9449c47cd8faa22da314c0010cbd0a26187828884cf18a4133456780fe159a048c7cd012125ce0f18d9892e31ecc70342078542081a360c37b0d8124e63f08c188073177401c48bb8e0e368a45bc4991919169e2c785a6870b14d41c24875889a3872385c70b1529039e8469079213e419c0738f3690cf31d44da45b1921616c2129cbaf04a630ea05fc3b7017d217e24185cb04363dc2426caed10ea26320a7c30b029d212e0428a6a907709743a0480ba30614ea3e8c0871315051e45d81ec828b05140a38e7c84cf099c8fa452d8a5a2c9a338c7b50ce115ee2bd8ece8f93462406082688ef31de458e47398916339439c47b981c63a9a1b6c5070a0a0db205fc0bf09191de659784a113250a461b18290881310243bc83e107c63c0a3c7cfa31f7a0fa473e450d97f614322bac86707f911f62ba847c8e73122424380c311f1112e28180c087e3112c39c43df94c60f7c3c783e507e23b223c7c3df217e0f9c77547799daa0fbc86c472189322e9a248c97b14861264529444b889626cc24889c68aaf155c3a040bf817e3182341c0490919102688590c307d23bba1f6c48d017e1022091c12327590fae1ca85d725990f7e1f683df07d63b422abc0b30d05143690085570a1a1c823b1d0bf21ea136c885475ba276461c3c54435a16a10d47a447438a0622a239bc52f11651b7636e82128e432fec8fc44d7a22e432426b90d88d27448486884db222115ee6f08ecb09ae3b5223ec57b08f9160630586928aeb11f42ba858115351c4e879910709b642f2385caa30aee2a6a2cbc59717e9158e26b90b881ef03dc2b14701953e261c24c8a908ce31ef43e287c904e1192e967913b03d918b63168b208c8b2c9c3dc89fe8c5b24e45974627826e1c441b692de804300843224625842202cc3ac81fd103608441078daf0166005c00c8cd087bb0a8c1ee45cb9dce48547e384db1f550f7666e9001215e0f7486c45c7952a02144da45938436087c748457190be15c2265c65711b912fe4d48085151d12f63c78c0a89730afc1aa44b78026325a149c293150512ae38e85cf097111ce584822b170d0a4e4c08292886f14142b042f9a282466a177c5391a92146a176c7e500022372046cb170956286c1768b3a800b023492380050fca12f2153d1f7090508ee3c1892c811b023400288550fca1c1c45b408d84ea00143f2808d04760b0439f87030e02000415382f91902059413983d9096e1b6404482ef060a10da12dc2a70d3d08ee0468343068a0be41608001000a1f9439f87010e063204052902f054e1b642ee854723e634740098623000202942ce8db906420df4396825a811b0be400287e500020a9c23982c10e7e1c043818c810e8620ec13984b70bba4e6c04683fd047512de9af87370e1511ce00280010fca0d0c1a282f90ee61cfc380870319020294000859d027a1b642a38d4b0e5a2b7221bc2f5132910a64f98abd15990cd65d28b5b05e22902197cb9d146a0bc45a8419f8fae067a177c97305de25c217cc00504ff0a9ca12425b956a0bd44f34241939e29bc4e882f914fd08ee0e086d924d2487c222896110962132119c541008101ee03d8428800b00142a0827e804346441c940058042491c002802107fa08ec01092250465) (ReplayFast.packedGroup 6 0x20bc4118813019e052a127c72d0fa22992103c3e92211080e37e8bf4837f115c0df41ff8baa090c4b6935c83f714d420041b78fca48d20bbced3036e3ff41428f4b02ee05d40fd82b5228a32f44e28d111f5a098416a817b1aaa434a0dbc21d21ad05de0bb91451f5905de7698177209a0a147a5802703f6435c15a93b70b7235ec4e282a10d4a08747fe8d1105aa14441698261058e46e46a081991aaa32f20bbd0d7056a07d476982d1043a3ff20a6c99f00be01844bb411387d202ba036c50300d900ee97089be8047174c352802303fe22b435d876f0ed2221c4488889103a00ea033c4f300560dec35280e308a205344998c9f02261dbc3b48887111a075c0bb88591216330c341930d024e49cc37d886f10e621b443281b712120b3c0338615040d02be01584f303fd01b6262801b094500ee32180b103ae2164341815719861a9407181ef09e600ac1bd8949015e0c9c30c88eb0076080c2f38a96807700ec03687ea815f1bec1ae812701c607bc015837b10de21cc4368865124e06dc48489af1a7602bc2f386870c2a093c337413182ae4be49298dfb127e04c401d81b681e7140c59e82750b7a130c8fb85910ab203cc4bc84b6839f073c2a54225804e008c0158e66840714ac4978d3a83ff279c1ca41db8f1e467c3c783ef070105463368a12829b174c36b921b1265052601790a6824b1dcc3154045943229e40228125053604141a9834b0fc609ac17f811d03f2491c8eb81f30ee607d46588a61205e004c2de91f6824b2c540228a1914f2075c0008b8d024a09ac1a28afd172218f40a48b7d0082147429a8b851712041c094814d166e12f4699414d8fce0d843838bc90586374c8d0414980022e341a28b910faa18f4022826b15fa19ac0f38a7914320f2c030860d0d22243c48a88411062089459b84950fce0d8424e82b1218a076c0aa86991709049658a8045143229e40eb8001171a2dd41a892390dc61f7c43e882302922df40928b37024e0bc40a6851d0a4a318c5c441258e0e1ffc28e830500c20dbc0a881fd024a13fa0a4c001171a2864020851d0a6a2e145c4810702520c143754045943229e40eb8001171a0b9c1b98b7521e221f443d8865109e26b458a830f166e25341a8814916fa206c0fe81ff04062bf41b380b904d224d41148b89048e1bfc16686350c7201142df8b849037206c97589351711052650c8b37024e075c0008b8d21e221f44118061153a05220a6c14d153b041c5c249ad86e60a6c1a5422585ea07fc11242a5820a0a92264d20d050106fe264914f0022004c0df4489935a00042444607858e330a219c607086610e471f90be8c0f181c8764a09885a282400092da8c0f38fc30341c7838a071a016c27500590d8e1b18dc48a1f06ec28740398bc600e2288c0490a2101e602480789283000407642efa7020bba048c5f3012110de21b8db886af0d841ab485390a625d2495c2ff1281143e0e5850e8dfb24ac619440da7720102076c6fd01da103237ecbd50682491a338c671189614fa2e1c2fb174636141ec44cf868a491a0b9c34302e50f9e1f38be6897b0bd426744958a72123a1f3c495184d04ce2ed813287033a0c1f08e7882bf12f42cb40219d0e00847bc821d1fa9008611c8f83004201041738acf159a3f5c30c8ef11f5e00847e78e8707ce2b442ea8f0f08a2090c0348bd902be1d9c0ba8cbc80433bc47d78acd1fae17547e08a9d08863f54347838100423e0c743821d04723de21c0cfc1159a3f5c7ea868f07023ed47788faf153a170c5698e87043a3de462f87390dfa3eca569cfd507023bc474383fd043a3de489d91d70b321aa42848df895a33bc47d780251d0d0e067e08acd1fae3bc47d784430baa2a747438fd50d1e08747bc821f07023e7c7c182850041002622885d50011170e7ea8e87043e08747bc8acd1fae3a1c3428ef104723ebc7c183e90b863c3c567d15923ad2b367438fd5043e45649234a9d87c23f52010c6191e1e2a741218020842f02cc10b4acb9cda3b2421d8ee0892f264c24b8b24958707140de81a28dbb1fa413686dc95830fa477242df81820b7a252c5b90425111e5b182f1175d0bde17b844714b90bde18582f71429124e13e82730cee09a2089c02b0226472c1cb448995be26342498ae284cf121c1338488838f070c0e384a495670dcc02042e187860b8252fc5d70dad24360008a5e85af188c559401d81e20b5c5b8801c899f2dbc55c8b6b15f62cdc128c7d504561d3c31e890d0436091c2678250957f0d240a148b586b622d255ec2ad27a52aee0008e48916b1d442d088b486df01840ef87dd0c1a3d5c1b743ed87da4eb255ac459249916c68b882a30b622232456c4f319910aa615488ac9567176c22c865e95531c1c3154aa7861e09ea14cc299208e416410f8eb091ff3bc4002406388d21e6c47f4007800e018a2e6c79b08c6198214cc2b5248e416414c82b51d620fa45534299a0b2416c1428f2905320ad475885cd03f2413c4e288e9049a221c8a68c17043a405c11c8fe8954f07e48274aa58fd20c7254ec02b00523c3a4d0c387210905ae68f8ce502d5152e22189a08a87152c29d854295170ea403e81a2947b28f40ea496da4fe25b2543ccff0f3904ae3f2812a8fa31f4456e4a8383b202148ed4173867205ca39ec73d06290b462de85b905a1)) (q (ReplayFast.packedGroup 6 0x66c0f182211365089e2fc86f0844309ac920861e83f7066c0fd826b03c6037405b919905ce010477882211a3e13fc171870f14ea0d0c13383fd133508861a18cba8413144406e4147873a087c0a341fb8336078c4d9419b83f60b9c049809901b2078c000872d025e082415d81a1033631748eb81f706860cfc2dd8a8b142508264948343079907ee0498099013a03640f18cbf009a1adc2dc8b3c828f10cc66a40bfa16e1fda022c04d0db9005652283891529000e5728c9106d2089c3e887dd0eba000c5838a45186e02e418288b30c7a21f443d887f10462184432884f1222005460a86690ce6474448b8bf5186a255405f8c2b0a6a07ec020840307720e640a38045061e44ea0a3c5350cf61f0c6ca8137070902fe05c8955152a2914182875d06d204a405f87b70cfe19ec15288bb16be3654975851d043a492a05fc4f7008a030402ccef107f9011605c82690452091a00aca45060a22cc43d884f10fa231c61b863d01720f2c9de92cf09161a0461583a7076a0edc2028501002a2a549ca808301261adc124822904d100565228305116621ec48e8881115621dc4188c370c7a1d740008175247e30bc60886610b2e2fd42ce8efd24de2f346a1808b00b21d2c8c6845480070054001822104121f7c6488ae50fa21f741ac80bf160e291454a8c2b01720c14459812910fa21e443d886110ca213c15286471b0a2d7c97586ff03fa09a4114804510d22fd2022c5a7185e051c60a866911e21d441a08044854b29141828369164e0a941d286bf0a3a1cf4020414786821c2205fc209044e14d438282810e4e2c1a00ac2090fbe324457282270fa21d741b480150a6a1c1439d87530a5e010418a83810c7e45a45fa8403179e2c1c1cc8ddc802b02fc3e88c150cd200546488ae5044e1f4405f89390eba082487790f110f208843ef87dd06b22c1c54a8c2b0172051c38180550e921d6447880450dfe134c5af8229041a09a20a3cef11bb20ff406083c90f92487c00b92bf0cdd00563e88c91041208843ef87dd0f8a1efc3238b07148a2a546158b2700aa19ec0948015074a14743e140bf95ca1f4405f863f17ea3244113875d041243bc878887d118e08843ee81470d022c1a0a3c0bb137e123420a83a7076a18541cc84030a3a291454a8c2b025249641d28b5f1b0a2c9a05fcc910fa2089c3ae820921de43c4440887704421f7c38a876707960da448f85810cce02ec4df80bf091a0ed42db8781028e2fd420a80150c2a19641cc8eed21ee443486080251301051e4df84050fbe0da42168273028e11f4389875912c916de05f87df0eae2d1c389921f0a3f0ad418a422184121f7c6488ae5044e1f443ae836903c608843698bf50c7e14bc877891f0b02199c05d91a3017e1234654836f076a30a428f82728b031d7448f8669182914be3ef85350e0a1d4c020838105ce1fd2110c1e304121f7c648822706d226cc04e822117e9147e35b81468443024c04e81e300021bf458380bb0d024b3c05f93bd076a0dbc35b8c29028d08263b38c9115ca089c3e8875d00020da44ba87db10fa21fc49389110412078c4d9809d186a147c1108bf50dfa4ef458342218c1621fc48885810bea14ba104cc9106d225d40008ae50fa21d743ed887f122221f449388410ece30d4305851f04121474020831b0e22388c0fe8220841332440008ae50fa21d9c1b489750eba1f6c43e892710fe244461a860b10821f748af872b19262a543d586f50dee1a4431c8635148a258c2db88ed11d620fc48c86d71a5e082411045b783d6088228fc60b06d225d43ae87dd0a3e14ec8af872b00821eac37c86f50dee0c74348895d12be0a6c31c86350b6d1f460008c32861f0c3c1aa4227800230cc648875d21de089a3aec1df1489089e5228bd3192243c443e884100c2183411347278db61b8461f80410e4e1a1a2fac63f2405155e6b4861488ff11fc3ce428f8f16155c2fa8265187e0a3c3ae432582ae0c9213ac275088a114480342759e3e110c78d401d84ea00723e7c27514d91f0613a883a84e309d4138478f84ea265a3c2c27514091b2613a86c8842309d4108436d84ea0db22abc2750aad189e13a86268e8709d43a1450d84ea143221bc275086d08ee13a823a8f0309d4454419784ea065a177c27505dd1dde13a8cf48a1f09d4287476f84ea36e23a0c2750eed03c613a80f0833309d40cc473b84ea24d2398c2750f011cb613a883c8e2709d43e0470b84ea34d2356c2750d59012e13a804a8dd709d46aa46b784ea25ca34cc2751afd1a1e13a87308cdf09d439d461f84ea36ba30ac27519ed179e13a8d0c809b09d402645bf84ea34122d5c27512f1074e13a81d28b4f09d42d3400b84ea002a2bdc2750d6d158e13a8a8c8ac309d4496455984ea187a295c2750ac1074613a81d08a4b09d43c244c584ea1fba261c275193912f613a8c7e894709d42d5449584ea299a200c27511910fbe13a87ce870309d43a041d584ea07521b7c2751ab90d9e13a8d7886c3135c204857b07de0fa42b1871286a709d451e42d38e164b9c47d8c2e85330a7414c415389de054a0a2c1451cb50b463de8944859f29c40008960859b05d41668a3711fa27f2166c105020e2c7a161c4e709d20082133c3cb18d90816967820504cd054e27680208297274c514808b13c9033e0ec8153105a) (q (ReplayFast.packedGroup 6 0x188c0d8408199fe1c4a03dc53f008101be5f389a3150a2e5c56a87d718ca06bc431402797ce2a142c18bd28037009c15d801a806b188c9ff84610c5100c638287350a56146a00dc01b0062009c5ee8bca8063006c5e5803127662d72018cb8b0062006c5e58027006a138426a8af516821abc9808b0300de2ec201ac03107162e2c1d2801b17962d9401385a112662234472858902ea00d200dcb65006200a42d0801b16ba114403d8b8b09de113c9b4407b8062006c5ae85d5004e01ec5a086af16ca16942d08bb100de2c0c0408af509d20f941da8b57039a4cdc2aa8c1307662f42040c01b16ba2ec40378b03004e01ec5a08b6500621144357838b0b46140c99b846f17fd01be5b2803100520f44037401b976201ec5a0803107162d942d085d100360e945c584ef02f6060462a401b806217440138b6500362d5c54483e91765006e22e8623180a006c0e6407b96ca00c401384dd18e222fc46088a511c622344998b5d010201ec050843b16ae188c3ca40a199422ec203dc03109ba31c445f88e307162d942d083a500f502062d0842d1bea2d5c22e807b9bae2e2a018c031079600dc5de406d9b7e1584997406b8a120e02018c06d177a2f2c018806b16ca2e2c0bd810f004e177c2d285a10b462a141cd8a9115362a64209856f104d01ae0878037004e2f2c2d2806b1522305408682c1164901ae22b80270bbe01ac1d9848705161abc27c406b9796168c3668c2a806300c41608026806305d45e5807b15ea02045c5810f176610b403588e1112600c44c28b0280d7009c2d0858b0b121d9c26c806a8103009c08792fd08ae16442ca83f70e2e16942d085a3183e0a2c61e407b97962d9401385a100f62e2c5d98533168206fc984871716ae2d746bb8595087e300a03dcbb3179613943fe406da37a009a035c717168100c62d285a327ed009e0138b2316ca01ac0368031168201ec5de84f3070901ee0138b6500f601aa018c4db09be2ef45e5803108ca0674702406d80d6009c5b2806d177a01ee232810e80db01ac0138b6500da2d745918bb3004a174c0d0807b072e221c8a8827502922d5a03dc02f0872429c5ab406b964601b45ae802716ca2e2c035807b177a113472688e5111a0d6203dcb8b00d601b45ae8b23004e2d94087842d08b6180c5ab406b9646009c5b284f1061d009e591806d16ba01ec5c58775076e2ef4013861b1795009e3ba83b7177a1a34278806b16ae1dd4229858d11ca240c4a189bd010218bc0bd80270ba61a7c9d089b080f72c8c0368b5d00f62d040888af50b4a02840908bbd037e00dc4c28b5707962c0c9bd8bb11b66228a090c07b1682020c2d0838b09e610cc2aa8c2e81432c8c0368b5d00f62d040508bca822304445de845109ce14045d8411180f62d042d285a3037e2d5c9bd88a711a600dc1e580a1179613ac298871f120a2e02050c0ef024101ee03d8bbd01422d5c08884f51715044622985f0814301ec5de85a526f6229c45188c1112a12d42688af5006e2ec41e583f707562c0a03dc02908a2336a035c06b0b4a168421e8b2908a901be1cc82a480db2c8c91280a100de2ef42eb83cb16ca2a245ab806d08ba04445c5406d80522ec40368af509ce0e22036c3cb0052064c5a085d715122d5c3118bb1073a2f2c09984ed171615549b9806d084601ec8c98c86873b0f2c01481931682175c5448b5709e62ec4099c029073a0ee4581876700da0edc5c5406f81420f2c912806f07ee2d945d88b030756225c452810f085a11646fa8b5680df02849128b230b422d9457a806f085a1164231839b16ae2e2c6fa84e3114e230447284b508aa16245a09361179501be57a922516ca176c0508b2302662d5c03583cd00de1c6c5d8406f879616942d085a30a6223344679151123601bc20889bd0b5e16d4368939a879b13ac9f78bca82672bd49128b650bb62c8c31182d7026600043f08bb11bbe1c6c5778c0901122722050c0a1177a0f3459185d70a5e0ed42768b8b09a62f2c1e6852f1646175c1da84db151213dc5a085b70a1a16049808503198e17ba2dbcb230bae0f3429783b509b62d0454494010a1b1a7434d850d0b032ec41e88b028a5f48945b244f7879a028491284f7164514062d1871b07ca14c49e7899489ef2d945de8af50bae139c1da43cd879a2d5a269c0a1079a48942198b228713168c1c444558b4210f46eb444f911a05ec6ab443396ca2d5c5de85d709e60ed2050c3cd244a2c8c2ed8b6516ae02849818b8a8143168421e8df5114e23940508bcb09e2375a1e6d22516462d941e68ab517790f365d883b90ece0edc3cd8b8a877304445c5845d26ae0ee427984db17964dcc5a043b980520e7458183b9111a211c5d943b98b46230446984b5168201b457a871b07ca14c2088c5a10222113c276888d11ca16240bd93b317950ede2d08111089e13b48e143b5887637d44508c5a874b2d945c5844f17790e761e88395073346a41d5438987ca25641ca4385a5ca2f2a1acd171061f12cc5e542eb80520a962ea937684eb10e4461424984ea1822123c5c3236200043aa422186fa000a0fdcc771171066e0fd819b0442091c94b824905d229240b2863d06920ef2124cef103c60b9c06e80b706860f3494781f50fce40bc2dc85e904ce0ff417542478002250492385dd0cda0d0c509422183f6) (ReplayFast.packedGroup 6 0xc624a85390a8200c467f40f98fce40ba073c23f199901562ee92fb1bd100d602a8001006a1ef43d984e6806b17749dc804101ce000402a85ef265a00d432e86231de2048c912924708da03e42cd412387fa048c1568d58824700d42349241147e15c207cc3430da5039e02a93b90002010407385d9090d039e77883fd2772010429a800100aa4cb407381e7244a17a2073c03507fa4ee462e805512820004369835506a248948cc87a109d9015607384cf0fbe00d432886592772000463b878d0aae1cc402a827281cf03e426780e681f313ac01a40e7a772010429d80f9006a24a413887870f2e4ee429d80350ca2250400087c50c8e253408e845907fa119c8cc92410a36039c19b40f98f0e1e4401a86510cb24ee400087112306347c356870b0cfa0d2c195828e81cf00d451f82d701f100d601a8001190500d69dc80410002198464380350b7624349dc80e719fe1e6c3ef902f0c4636ac6ac93b3021e0df4091834926221c32091c001040611f421f4035a772000433080e70fbe2aa48178c5d2682155c2ed83fd1282048c4df80352346079c515412392821f24267827281cf0004643853b08ae0004330924727720d1414d879b0a761d9c1a487870d5a1c442828929024615a423e9225021e039a276d13b142513ae1a386d285af00042ed86a705ae118c9208a4089d3399c4d29076875f0dd413c415f875e057a273c5dd130512d625a871d1e0205047e944b58042050478242b3856612d2272cef1116d138e02d80ce835f07e465d8004830f310c0c3923e817f249c0d74023804602fa22dc45b0285138608783fc89bf07844d144cb843a402212dcaa52469065652682f116cd01c67338e751cc6397438e8422809700040178195014601c403b8c851276475c15a825b09960d0c26f8b3d04e6124c2dc82150082138409b804a89c315d429f44df832a043a12dc7e5244a096a0cad1d7099606540178001198a025c15a8343167a09cc2dc88ff09bb097c02685be8997475c15a8001098e132c1368b3d1de2129400244cb805e0004039915b099637a43d9922511b9132e00080a50fc2132a26ccbeb173a2d446708a3487731d941c042d190ea16d448941ff8a420ee20e3c45103fd04d63d982d0823704d408d4009805200220dcc1b9038d1356359850e89a70afc1608020809f013c3d744d18ba229fa262c3690fb500261218008887b13cc2d8436f8fbe2a1a138c65904e10db612187ec85b30db41b741b383664212148c29105b210f2095cc5d02550f562b083d4896f12f428a44b5948e2b82166ca8f023a0b32146c8f9051a084a166c2cd019912ae3dd862a875f0ebc2bf859687af25d413d83d68953014421d44978fbe31dc63540358bba00d2243c72f0e6a260a03fd2f100fe075221dc3c50a6a0f221bdc7071891098e1318bf482f30e1c3d2896082771774398843b0f2e36fc2b0401b8542006a098c2432026175c150848682271a94014837b0542239c0718113115a190c21180b1110e05e43e9813b10b204c43414487848634f4033901288f309b419d816a87131f7c92183890f7640ba232cce5240a123208fc033056a047a043c0870112299222dc4ff05d1116629d83f71a6e09340018a3f0905115e48683b321c111564e6811d0199068e0538d39136d00d601780348323283c491897c831306240c881d481cb03940d14453879a050a227c093025e1cb21d2c69d074910fe7dd908321e63ba488184ab220d10f61c0832d0989012e02581950eed0e7e1fb839e836302b40d844398f8e0c72217c4b722b633321f1c74104290f860878004858b280431d8a0283df3c2c7d184511f7d03b62378885151d03367c980cd1de23e32066c0cd0d0a0b147ce8e7707c63e6c2e883e111d222344858773248e0aac0108f850d4a10bc7c881ef01da3df2217c29b0bba0e2c311865f0cba11743b38d4b14bd07be0668f9b058a3e7473b83e30ba20f843b98021248e0aac7c286a503de23a4443837b0c3a180447543e1888a0f8478442c5819a1a3c7cd40cd819a3df41628f9a819b39dc0668f0907c200bc1f18f9b043a3dbc15d922523ae00847ce861910ea3e6415581a1214e3e4439c84391f1e12a489d43e1805e110c2178f9d1f22177401a40cd9f360f842e88e77019a38a2162c239058910ee160876a88734d4423c8989112d10ce367802088471a9415086ba882308e408143e58702156c8e242dfa3060f242fb82de87a314ec02043cd95520ba21dcc1291abd0ede1db82e700462aa41a3834905d10ede1a38abe8133063404c8093025e16aa062c3b3018a1a0431343658cee1f849be877b06c90ed641088251056204c37943aba52606721d2c5590cc50e76625852487374ef413b4399800229cc4ec82f114f90a261058288872f1cfc67f870702110e263de87050f1d0e160cb90a686b30d341688c2083a310dc3b781d119a614142b2430f85b60752156c50314210a9624b8b1c851727c4547427584d60d2a0e6c6b1055a1bba059c0b30425008e01187830db61b845198c3f0d0e0102011c7830db61b842b08c3f1465006e00d80228263006c09840678036019a021c01b008506fe00d8d308363006c41c41af803623ca0cec01b1069064e00d88368303006c3d84133931a2b542508aec8243013410a4111a1064274347909a8143))))) (q (q (q (ReplayFast.packedGroup 6 0x162018c40d244a3bc4061864f0caa4ee4002803101ca11b408487e900921fa434d826d01de09b42b383750089012632786570caa028433a92cf091a012420981cb042d042632b80a111de09cc9678135000218cc5428cef0a4a253c47b87d71346021491840e5806204d40508ef111de030c32786570caa00049dc86330ae611743d280e50d361a745428525129e23dc9378749120e0f5429b40e581863bc49dc86570fd2001432786550d3609b41ba804501ca03be3c5810881cb070c2af8333042e0842022c69b009a0392018d3b91de2001405088ef0186195c01885910246079419d818f008900c606193b91de20014050864f0caa11b4338869b0ac600c42b380ef04da0d0c0f2861f08f214e2077c0c3000204d49dc80a11de211b434d80310cae149432786550ce2158c3a486330356253c0cf86bf025500c624681cb15861eb407780308247195c09a80a1000218cc2b9845d0b221e945498525129e1d3426f926e8187028409a82cf018604d405082cf0cea00040bc83ed0246194c3f087570ce20e0209ac69d026a06ec0508675091a072c96781230f4a084c32a86570826012410bd3b90f16359435c8da51969084e34e8135037602843d2867507da084c05092cf024619d432987570f16085a109c1bb0142030e33a869d026a123406192cf051903962ee80a127721a7477883fd06ce09cc0729246837706ec77880a111dd06ee29780a107fa4ee400085dd009607dc008820d03764e4c14985a904260d6491b814d1d6d0d66565821f080d084e21a92372109083621c8f5e8377491c160812a81cb0104136826f12e21502050c1bb041a03949dc840d01420fdc0028d450bba0e92050c0a1041b04d49dc840d00a217ec1098001041902869dc840d07ee00140dd89d50142083a0ddc40d2772194c32b87e10c9a0e7c0dd8675000a014430283668377103432b839f2772001420686531a8a18142b140a181ca0282095c0e5277204ac02040e58d3a1a6c77886570caa0ff40728135101227542fd913b0d6a0d6209acef127720012072cef12772001477883fd0d3a1a6c32786570caa4ee44ea85fb00a21d6c89d85c90a2204d435a82df13be1b0c0e181bb08ba118420b80e506a114be1c584ec8a4b335c5f34521a59e0122282c4f309b63eda27cc85512cd13ae37581990b35126e3da85050edd0c2620484f303b50bf6064903706da4422123c5d50ba24422085c02911e900ee4428bc30076221408582fd02ee091c103c2071dd90bf64428001210a1834603410b91de28ec000905d059e02ec8a986790be60c2462e86bd18de33645fa849b02160bf427c80cc861328ec6048309038100ee44284eb00760b3a275ca3b1ac62b7c03084ea892b04740668015892a005228dc63d186514564fd8ad48a1f143c0b243499b0a1f7c37190c506920d041f1450f949218f41de450d8172045a280c10717e913e60c482cc896f03e42a0420da276083433b85390a82317c3fc81b7096e40ba095c12b0a8113de775871d1d6d13d62758e6c89db3bc40bb44599cfa3ef410f80cc88733cc410f8e6c869b0b5480f425b836e096a16ad037043e3a6a12ed005243e3a3410d8eea82ef3b2485f8177043e41820bbc2b503e600448eb8f430e32430c8a28fa32772430416a8373138a05dc25880b9205a466408b92bf04ba10e216acec9217e0b5410e8ff885ab0b548a28fa30e32430c9dc90c100963d0c11c817720590b5683090bf043e3b22150c239000905de22c80fd01060aa482482a101c61a94424831f056a4ee41b989c51a220d341a5826105aa4df4375870d195900e69dc8e0b02ee44247df910d0072087480382a90226414a265c2b503e600440fa85bb27723bc4947914509d608e42f5823f063e132c278869309da382c0bb91090072044a278cfbd043a3dca276c693054213b2265c4cb221513b6071854910ba223c22c845122e113ae9dc82e71de20ad48a28ec9191e3bb494781f51cfa17541218eef1d3617ac75380678542019a25eca09147510ce1788a7680db1cc42ec806c838b042c2194053838607140294441888201dc95e44959c32041c0858a6a890f28ec17f82f5162111f603b8c8a8323064406644159ada3bb2156c27d051f0a3c58382ad15c90a3e1478a95082a30cc2438c3708fa055c3a78494890f0d1420a447d86722e12156c28f0b8e2a5420a89b5148a0ab46198345186e27e431e8c2f08fa1f349038c1488fb02940af859d0cc23da220ac28f023a291454a8b27020a0dcc23e428f851e262c1a1899118661e641a389bb248e18f41b983430ee62f24688927a851f0d1c1a18b27148a1e6402d828f1d6e30cc644849f17ea1f9c19d8277090e481c24586810e0e10541c08cff097a1d92273c66b278d12564da91c115c9121e384886688fb1e6406644678f3e1e9c34b4465830e15442a2926c85870b0c3924459a17e3fe410e8ec888af1a24627439d931e0bd44b742ad903e37b2011c34704fa008c1ce86771465008e011869b05590e769be86530c9a0e72215c11d12d603321dad3bd04e506063448769030101be013806e841f122c1394049841e0124232432b8af22cb216bc42b06a1051e0a38d24855b194c3268c4b0e1506fe09381be851f0c44403427180b624ac08283b484071c542a08ab2824716ec2e2862310b5) (ReplayFast.packedGroup 6 0x255c94783091489026e04d801d06d220642b6851707861c1c6fc409b8a5e05dc0038a3b071a2912047c345036d001e2978177000e091c01a8a2e800f14bc0bb801d0192066c003854704ba116411c802b05aa023c1a8835505ae0c7c077803507fa286c89d8051141212f41b683c3016216ac04d816081df066c1008f75145a020c109408f84ba001c297801d004a09ac65d8ce506720ff44f28a35142e09444fa4007808214bc0bb85470ee603bc51d80070212023c06d91d704ba28fc2d38348800f03bc003808f816214bc0bb802901de28ec3b98767003a032412e823905aa023c1088a1d08a600d40fd8200800f151c29781770192475c22c829b05560e4400387b881df1dcc2a3801d033600940778103244a286c31f89e8820710b400e819b0a5e05dc0588451029600d450e40ef885a14bc0bb80ef0162052c01a81ef09e61062077c01d076e14bc0bb80db005e12cc15d89b702120b0c26a85070c5614ea04cc3c305b9007612e801d1de2040c077809882073bc400081c103fa4214081802504e6339465d81e707fa0d140a49087244a4cb410441498c7a080c5f540ef82923bc40fe9085020608e413080ef006a0ff401680b1005e475c0278df8829307f48428103047201040a48711038e14f40b680350bc208320e3cef119ca4cf20b6c14905b61c442fc85111de207f4842810304720104135820b0a7a00d42ba802d016200bc2d58385241a05820a4c01d1de2026689d83fd01dd0076778817700821c54034801d0e0e1cbc6888547055605b4066406984e609bc032c7731791007600e80b904d6098403484ab1172201200ec0650472010400085fb00a244ec8c38ce509521444255826b091600749209395016200b42ee92fb0821007606d802f1952007422440699de20ff403281c10472009400080692482037405881e300aa00b2034d22513f6421a032cef1038201941fe8ad480cb3bc40bb8239203e010475b85fb00a244ec8c38ce508761c1c126848b210a12ac04c8887229a0524117806500d202c4017828923ad052600086130c324aec84340998e0e3bc400087fb095610b4330840f257a02640a441039fde0004081826b0c1e339402c4103842a040c0e342158a3a00fc02041c780022bb457789ed0e6e2b22081c00125362bb2075c2870dca3fca050c2570ac100e68eb80b0804b000401281c704d600e405089410bba491c8f992250cda284c92089b3001e078c11385e7042a18846c28102814300e40e3826b09da009438a80a10ee6151c155845902da066c5248aa901d505b61c590890382108c81f40eb807200040e3826b017213b41c58025042e020c06d8b3d005e16ec67f825d01d60d446f482d706c605b451883fd11de294210bc0010162028457684ed048e00e40e3826b004a151c1558351042629246be9087019a40fc844824300cd084e8cc87a0814300e40e3826b004a07d48eb81f3251e33fc2dc89b3001e097492081e3042a09645548de88073000457681c704d602e4276838b004a4ee414287190142451415a9199248213d44d98315005207d40f18117099609d43ef82b700720c7c196878508a2090c71582fc838f271413980250ee61f9c1cb825c804b00940e3833900022bb413589c509da0e2c350825d069a33941fe88ef16fe08ac58241c7838e0092108c345038f09ac4e281b799760972012c02500022bb41bf81c7277200d40db41c7838e00fc106c02d167a02c20e3c27304b200fc90f402580022bb41bf80250162177401f802d04720972016d2cb210d0096000837f0bba13b41c5828523ae1784844908703823adc14d802505a2420c01684590b0a0aac00d903e837713cc00141b780020dfc07741b38d1e0a0a0d7c7e500dd06ae018827e833f00c401e418f806250920bac2cf001104d63f2812b806200248b182ce824700c48b1411f83222fd2084c5050e4503be00481b281cb1f84037c00100622372004c04b00de00240d7806f006209fc004804109ca1502037c9c5001300c400482b504b500260188ef100124af4058817708a2286a004c00900623bc40bb8247016200a4126806f07960e4c443914d11fe08e40728c170699039601890870062286a037c0311de205dc33b937d036e09b4000868501ca0804037908702ea071c150901e81cb00c47788177048e093434283e911fe3bb411c8aab05f2305a004c0311de205dc0db826d049a1a14058910908160394077908504023bac47f8239206e017c00440ef856a451438c81f5062e3ef488582c722e2221c8a68859182e330c81b85eb20a1039601891091de205dc91a81b7049a0f2c1758887229a305c81b8239000a030e15a8aa481630834050c2b51ebe0284276838b228a4a3c0fa81f31e163d8c7368d630b7a004c07280b1058e0a5479340a18142451407740a181860282077cf0b1cda050479880ef02123c9c1548f1b043a3d7a084c4ed1ec613cc05087151cda050479882b506320b1c015838b198621744478d63072903be73681410e323cc2072c4ed115a08744438f1b10b20aa46618f2681870c2c79840a189da39b4012838b01423d8c10693b91ec23d7c6b180c31e16047c7ac88af0d460fac3ba87f31eb9030e27684231e4e08741548f1a814339b438c8f31028246f4785404980621982022c0310bba4eaa018c0310142)) (q (ReplayFast.packedGroup 6 0x10413580010cca16ac05483fd023634dc284816f077102a6000851517c5029e0e089b7014e068c22080f90d5203aa031c04303ce2cf48eb834305564d3c1428041005e09ac0038063136e029c709913100ee129427c81a302721aa47e182ce80c7010c8eb82ab050a010415d826b00c62f2404c9183038d018e021803501b2475c19c834309660ddc15d826b04de018c2cd82d30b25018e13581e704de4a5c69680bd167a16e49a78285008200bc00089ab07fa018c20990a70152164c16c8a2506fa146c2394063a69e010423580f310be291417a8b5e808700d42a3877304d61a84559837706e6018c15583430672010a045d2bd07461b640e0926902164094347902680873bc40f380dd016a02dc8d1919904d60324045842d0dd202cc16e83a30db2010c06681c124d202ec53289ed0216041c74a90272026006c81440bb857a04c48508d911d82044c8224043800e000436c80bd252e090c69483fd13da010c07a408b83ce468c8cc826b000e00044f084890a320a2c08a82dd01760bd4074808b0492086427440e996b62cd45a9887115f102ee0f380070002468c28c80cd257a1402031cef103ce037405a80b7234646641358007000207d42dc85bb00c602ec4f0842707fa051c0cd83c90a060ec205dc06312421464145810505fe0332031c7cf0dd2107404683fd05dd00d692380bb006a48947788044806b0b0407480010bba02ec97d8941006a4ee403192411bd201041bb89aa81d300042ee80bb1b7e197431189bf0bde4cb43308035276618cc003875f02ce03bc2b985cd0cb60f9c3f888ef17a60714673833f068634fc8cb926f24da2dea05dd3b90f221e5c01a89ab008102be55d8006811f073427f9134811b14244d340438c921cfa012c025071600e4021808d22760ff47ba408d9366078c3b9919900d209ec5548e0080d301040a180558556202a021c0252332010c16e82ab08b5010e1c5802500aa010c494808d058222f2021c0350085015668f8f75080614d44944043804a466402089b30a8e1dcc22d81e305560b747ba89290a6a46644298153125231741c580070db2172c2c984450d961bac3c983d9092e1e0201cc025000e00044d985470ee6078c06680430db2015493d8243007200ec9f380570d1e1b5201dc02501920e2c02a927b0ee616b400386d90c62222c8c78889116211142a380cd1416466414d82ab05ba015c34784a708ee00ec0fb85bb00d21d9c1a0854b23de16d430b80af20fd01a64d981e304e600041a88c07046a01a201dc273071649ec00386d9088a03344d981e30002004401d8351046e301c034c41d10be30ca02bc5ad1b16428c0339042807700440078007088a26cc0f1827300820e2c9208767068247bc11f870908de03b430985c1007605ec4e083fd022215ac1e44055800225042ee8151248d010e4d981e3004a010492080010472010c01a924723e6003c02a87910d5a1e1c20f8698808708e401cc0250a8e03343b982bd04e609340dd402587160ad401f81f303ea0076947800f002216e44d981e304e60c5438393b92482001c1aa82750fbe11fc14087590f821bac19b92e11b1a0f14167846f06462342003c0c9000e4ee4276838b048e0a1415a91450e3207cc0fa800f0b72009400e827313660c540f18707197a09d43ef847f0eb21bac3c292e11b1a0f144778ad5163a2a1427a84f1020a04347278746804b0dcc003401d807e001e003801d004a000401c854700ae01a43308043082901a602b85470072001c297801d0002170c0348415140e48943cd8623064101a600e80570072170c2978177004a114431f80b10572059415d8aa880af09ac04785470072001c00e80010cc21054185825d00d20aca021c305008603a43b040438c7e32ba01cc007003a00e40a0854708b100e60128eeb0c16097411c8e9b0a8e39f4003801d00ae0bfc0218eed0a5e05dc123842d004a03243b98eef1bde184431e8ea702160aac01c40438176015c21680070a5e05dc00e80010c6600d42ee932d0bde1974311897f2762051409d81f7167a491c00780b105560f140818c8f1dae39f477780431d4d040e003801d0282116205dc52f0136015c00e877308a60aac08180bb006a1b247ba41038f6a1f7c170892881770074297809b00821dcc22982ab0682191c2a3827301720edc63580bb01b62cf42dc85bb075209a41f18349101502ee635801d08a6191c020852f02ee46641eb89ab02121d0c1fe409b83ce0d143f1877303e6475c92381f50022468c2378c6b26c5015e02b842d0ece001c2978177003a151c3b981db0812050427b843c80af0074297817707960f7c477842d0136040c02b8cd901de02ec0a4811680af040c297801d02ee0f2c47783df0136336401281e704d6468c2518ce5244a475c15d8095040e015c1e380190a7a0c4c608817280af127402b4103879614bc00e817711de026c077842d004a14a41e083c5001e040c8f98b0d040e015e07c80570c7a0bda077c1e3013a08c492081d2813714bc47785fb04b9001e2978177003a001c04d80ef06d209cc05c814b085a2554081414b82ee000425e8661040d040e25c83550556040a0a4c2ab0972040e16089ef03b61a5420440ef944227b4135809b003a009452b89f704a206dc19c8a188137001c297809b01de0d1451040ef82ee) (q (ReplayFast.packedGroup 6 0x2de000845e816b000447b40b380022132057c001198902a60008caa814f000425840a5800226e2051c0012589027e00092d0813b0004051409b8002029204cc00104f9025e0008276812b00040634093800209e2045c00103d1020e000899280fb00044c6407580022662034c0011391018e00089a280af00044e34055800226a2029c00113690146000897a808700044c3403d8002267201dc001139500e600089c2806b14e402040258886134200ec031216d006e3b9834504da2acc4e2801b0a7600c401e862a803709b44e2834706ea3bc419e87e102d618940024007812e07a4261400386ba06fa000c007050a0aec00e80030002475c59e8ef100820d1432383410b760ea4509913b07fa35842a04007803a000c01a80070002009477882391a2244ec137864b056a0d1447783fd1eea006c6944025803a00e40f3851f0072079c0f1803b069607e4920801d000600d40038001251e07d40f9854705d216f400980cd038249ec14a92691b0e00941148aed0db21a3c02b403b8072079c0f1801d000600d400082bf0c8e0d041398ef10e12284c8f7809f08de03b41ec8a3b0a02033201cc0dd017209cc06e801d000600d40038345068e0dcc0fc81f5013616ec2d983db090e0b3200ec003003a09ac1a291d703ea07cc4e28cbb233216f4009889a803b00e415a8285084a24149db801d007d00e6001803905762aa48eb8055008100e63b9804301ba078c8cc8003000200e41a58aa900760b7417183290f8a284a01dc1f9006a08e4034801b08a900e68cc82ab154e460c1e8401b838200e440140038036014c01d919924820144155806301ba078c1a880031b4a104416e40038006006c40c40638076006c021c1bd136500ee00d802f01b2010c028801b00c60c7c1a8809d007600bc06c844f07b2000a01dc02f01b2006c031831f06a2113c00181650036000c15d802f006a036406d84b300c60c7c1a881a10316113c01d80750126190403e84010442093411583bb1f023a8455581411aa501f601d802f01b2113c04e8003003623bc2708f7480eb024c04e808308520cd403a840111de13841974075800208841be82c904a5018e06c802f0006006c031833f089e2e445ba8083000228641788aaf03be0bc43eb92310c7a2ce2031c2bb0106000c029801b00020d4403e81c300ea022c04a809905ae37a4031874919fe090406b87d50c7a092c428893d10fe1df4621857d143d026601a8003003608e44f680991ff6274204cc22901060004122885110fe310c511863d252d02560008a270852296c4ee8a1524720bcc43d8a5d109e33fc6e88244811701f403a80030036022c1de4075838600bc15d800300a6006c1e1812f00ea37a43df8cff195202ba045c003003600d404582d70472143c94b408b8006006c000809501160e640ac8bb505e22da2045c095034a0a6c15d80830006006c01a87d5011602a45328099014d02a60708141020e05640b180b30151022e04a807d0386006c1a884b30576000c02980350116056405a80b38c7a2b1c1788ab68117022c532409580fa070c00d8351053612cc15d80830006014c01a809509a602cc53283990117090431e8cff1fa60cdc11c821b1eed01f600d8351053612cc01782bb0106000c02980350b5605540b8816100fa022c04a84d3077a02cc53283990c7a02d67e9821f1d0902ce00081d702fa20bc415885110f6310c0598ab1168a18f412540b383ae05f4417885110522354419882b000e00041ae8127033a02cc06b8bb518ba48fc202847b137e2ea2059c7d50166092c0c28ac681671f541ae81810d1e0b2c7c44095812a02cc2198a808167041c22340958282025405380ff020e02cc25a80a88167000428d8ac481533abc7808f050a92173c11e40a785ea29ba04ac13f0fae02545328399013318f491840958a260652045c3bf05b901f6000807d1446296c4ec8513149d01f6031807d144e27743ee93e1250901f63ea863d0496214449e887f00fa27448bf8a1e80fb1f546c9837080c729944f589e30a2627ca001c00300a70ad4028c01b23ae09cc8cc850c8077178c04e8d1480073bc400d8003233249044d980410ee606f40f1811706a20c7c01d82391bd233fc6d2913b07f500ee01a8547019a08943b992bd0382001c00080c924f649a40128aed0db2022c1b6803a80870aac0bf8355022e16f42278c7a80072cf42de854701b200bc15d801b01b609cc126804300a60ff400180930342062c2008220800709cc12680db019a0104028835104e609340b4816102360a9c0014053806a006c021927b167a16ec2dc91d70556010428e82bb0106070400380010d56027404c835100a633642d5807d02e2284c52883cf18ba1a3c31e84d880a7006c139824d0086036c59e85bd0a8e033402080d9005e0aec029805180060d4c8484043803609cc06d8b3d0b7200bc02883fd0086024c0c584dc80a309cc1308051009e05842d540438472006c16b8035010607040008a51124a166c088401b806a010c15d80d906ee12cc8eb82ab06860ce40318b3d0b724d3c1428041005e09ac00d8bc92306372429f87c507fa071c0d480991201006e0f3934f050a070459e85bd0b760104017826b000e000413780a7012a49ec05481c1019a150c62e82d9090630cc3478ebf2086428c00d90688153) (ReplayFast.packedGroup 6 0x3acc01484b3019a0aec2798ec280533a2c75f85ed000a07ac75985d51d6e0704221868f03660e3c44684b323ae242c0668a0b05762bb414d8ec300b218dc36040259cca3acc0148e950486186475f80251d6d00d605180ed0a5e028c04b80ed004e05dc01a92cf100202f41a380b4806b028c04b80ed004e14a43408061068e026c05880e1038200d412e8a3b0416490c02480550901018605180970a52122c34080b701da05dc020802700c21c1c3f3873f014202d40ed830709de04ea030c0a301da009c030807b016b1aac50e407b81461b9403d80ed004e02d401a406180f6028c07680270206442477586ab0566036c030805506020b1205ec09b14e202c4070880109d902de05180b7026e347c04b825f0312015408e40b780f604d405b87070fce17fa05bc0ed09da0e2c01385230a7e43f487f86e5074243ec05b90e8816b475c02ac30d016a015405dc26d09c9015608780b500aa12741869183004e04dc20183fd0a6a28fc1d98ce50192097c2768a1d08a2113415882af016210fc0cb809a816b0c341588bc90465028e3f4812a80ab127405a80550176028c09b8a3b00b61d9c05e8ee90686057a05ec59d270a07940ea825f012d028e09b80ed01920fe4051860b180d02ee02a8a3b00b63bac0768139019102d61a28c0a8127135c4e78bf4811b009c26440879a9a001202fc13d023d00ae04d80870161008e0358023011a02d40158a6b0fbe024c013806d004611fc2b98d9301062c6c042916711020dac17383cc805702340358b1d011a01ac00d80ef067a02d4011851d00da29ac041895312a22c5459781d9010a055c02f860d036a2a0c06880fd102220344078815113e2104435882b122a0fd41f9818308ce00ac0a99369064e0c94443822d01c6088c02387ea816b0234556409381de048c089408d82aa0d14072406b811a0d14035408d8a6a14740358369068e006c09d808d155a020c0498a6b01fe021400a8b2b13fe32e4067812906b6055c06583aa811b01ac01383730166023455640b380da0dba046c06b00da0d1c00d8373067a1f7c5e4873f011a212c099812e811b1e2404b806d0fbe02c438480a914b2036404683fc8127009c03687df0ae61e743ab832b14d501d65938b13165a04b4595406d80da326c020406d84761b6c3708c3f1872025a035c7df0291019e018834e803b00741b240638f8a126a02cc5d7039d013e01391aa809317ec1c440458ba6019a01ec031113100e60278ce4806b102c0bb83e90281009e01a8031004e04e401c8027081a052c01a80310a6a01649238633013e02ec06b80bd01d217f46fb86df01e60ce403a4039804e10340a5803500b2012401c80450b3600c42ee803d07fa36fc97d837700d5011601c8027081a052c01a806d006214d4996805900c60b4c2ee8045147e50ec5084063a7720ff428193b3087d00e6206814b006a016402493b908c600e41698110807300c42ed865d25f636fc23180df265a15a405a84c106ee0742013c037081a052c0368059006a009c47785030072024c54a840d029601b4013803511de140c01c809300c6014a049c17708121d8c26d8ac080c700e40bb840d006a009c47785030166052c0368031265a0164319808503b202c4a1d80d90ee20f14084848b1866235c93b8b068073103401a802711de140c0a5806d0812012401893b9014a00e42508c3318a61b1c62880f906c213340494039a77200c401a814b081a01b4013840900b20294029805700761b1c03480f90071009e013803117c6052c5f387d5014a1034059806d006a01249dc810b240e12dc049402780b202cc024802708d202c4542808500c5009e02c814b004e4ee4088d0832206087c774410b80b2052c3198be717be2a1463380628167042c01a8031022204e40594111829610340368ef102ee2b9408893b30211044601a840d021614d47788a3e821710340a593b9021601b408889aa821700c40858ad5081a052c036803115ca12145778af10d8e442a02cc031248e0d0c04c40358062052c5ea85dd1b7e4cb432e8623006a025c24587c8806b016401a4155868a0262038c21f00e100d69dc803480eb179403a40b58c46311c399403d80622f542ee82d7188e197201cc049006218cc250803d008600ec05a9239110221dc2328039240e024a0a8c26105210126024814b899e052a036c03100d9053689d8520829700c404c414980de02620a3c10902ed05161af80ab0325050e1fe80f5227604dc8c189d50bf600c485b808b101214440ea82ab183a069a07ac031007e0024002840307fa1aa422585fb0a22151c396819908ea064407a403f807e050c020403f806210c4a13803e828700c42189427076a14ea0a0c4e9088a41da003c1cb04be365a000c001000d04fe000847c82770004147413980020e6a099c001073904c600082ac825f00042154127800232b2011c0010045046e00083ae822f00040bc4115800210ba089c0010549044600087f8821b0004127410b800204ca082c0010925040e00089a081ff000440f40f58002098a079c0010e4101e6000807881df00043bc40ed80020e1a075c0010c5903a6000849081c3000414940dd800212fa06dc0010299036600084c681af00044b440c980020fc2063c0010f9502f600087008177000443340b98002322a039c00100e5)))) (q (q (ReplayFast.packedGroup 6 0xd0c01580271de211d41ba8339005201342ae87408053001c1a282ab0686010401580271de211d400482610b36013c2ad80290d321c4c1c1402b8ee600d4004825f04c2001c778802b006607cc0fb82b50b7216ec1ba854706ee0d1419c82ab0092011c1ff81d502420b6c1f2404987de03dc29581d505b60482023c02706fa0434048809300be18340384033801e0024130800706e60ddc040800706ee0dcc004826100560dd477880410066004c01a853b0a8210dc0238345055616748c1805f06fa149a023cd11018a380a01ac077005e0272015c0550082001c0f2800906860ddc6888e03179200d4062853a803f04fc00dc0070686475a006c00d147500561ee83d2801b00c4028849f001a27b400380150faa18fc02880890686000c1258851127a1dfc5224015868e295a006c42d0055000e556801b00060054599800d0c7a009c7764015802a0b9c00f80230081007e00a848113fd005602a8025001b020c02d89fe8007016404b80031662005402c807b0106126425084170826012446c88db11be231c42b800d003e000c59880830942126400a807b00b2105c209804911be236446388db10ae003403f93bd248a2bdc2738b12803f19142478074801b2cb44a8895300b201fc28e853500ea2cac4ff8095062204a40ff81dd095e1eac04583a7259e2bdc498814503fa0464023815d02b60dec44e801f0019012602c807b08262cb4202801500fe000c5988049004614d45998b2b012a15dc53d404980062cc400a805900f6104c596840506d201242bb805900f6104c596840500062cc403f801506d20124599874d0a9a02945934049809232e42b98552802b029c440801510ee01bc53580031662023458d805900fe01ec2028413165a061c2bc8b330a9e008c05240158106000c59889ff1636016403f8015165619140948946814f01bc5359239163501be02c806f041d029625684af02022caa045cb2b13fe191427e406f8106016403d8413165a2c6c0f08aad01162ccc2bb83ac802b0fe40e587a28007020c001807b00b2481c004400380b201fc03793bd15ee19ac1af8b2d0fb21c5459380a5163627fc2968003068e2ccc3a6801506062c4c37d80bf15cd0056593871500fe029458d8003068e2ccc6c7806f0a5a27fc02c83b3248a1c4409b8471102e0b9c17281fd00b61ca4422842080071c54037852d13fe016403f93bd15ee02ac1d98b2d14d607640ac801500064914388813708e2205c17382e503fa016c0a788430841000e18180031625029602c807f00de4ef4531406f965a016438a8b2b014a0da40f0876d164e12bc0378273259e122c1d3840509f6252c4658a6b1106022c4ad8b3280df1c5446f888301f601ba052cb1b16562cb401387d90e2a2c9c25780a51b1e2ccc3f18347067a29ac58a8579116a199c344868b0f024452052cb270e2a1db458d8b2b0df22cb43ec80a5068e2ccc0d682550c7a2ab2052cb270e2a1db459586f9165a1f645358579014a2ccc65c8937116a23643458d18814b15e437c87d90e2a1d9c0d686ed0b36095472584568147093400440a181b2231408a400597ce18f4002409f815a49742cf4099894201a204bc48b001100160028be2812b001409d4091800a30ca046c0050261022e0028126810f001408d407f800a03ba03dc00501d501e600280e880df00142624067800a035a030c0050191016600280c680af00141324055800a029a025c005014900fe002809e807b001454f4031800a294a00ec00500ad006e0028b2e801700146284009800a025a003c099000b00143f0801b00dd00160028373003a02ec002c055007a022c004803100960074778847508de166c2ae800507fa002c201841b033e00fc29d831b0d5207540038094800b3bc400e805900c20f440a1800480c300f40d5849480b30074173851717e6007401f808680ab0024018804b003a3bc423a846f007a00fc0c7859b0116157404883fc807b3bc400480310096007423a859108de00fc01e87e5031e019c00b8d8c807b002400e840300b20154018804b08de00fc23a859127ae14ec354803d25e201fc1bc8104807b0024018804b08ea01542c880c300790166004801d033e00c402584750b2200fc20183fd018233948c3850b04be13aa02ac01d007e0014020807b116e0ff413680590181007600e82b500aa007600e823280ab452c00ec1af06e606bc13687e51de200143b9839680130074004803100aa0bb418e4055856a002200ec3730013043c004807904da22da004c10f00f201841f0800900820ff445b80550b3200740a1407b807e351a004c009174606ac17d4009801201840258031021e0f6a03cc06100f21ce40ba4079808200240308005073e045a030c0611c0601ec00b807880f7018470184270b7607dc00780799de20ad4002817507fa0aac01440618cea0184091818f0185018601f86751de2012c0188005029a00d40c78517004a4af406d40598a2e03d202ac3f722760012024c06d0119011603c804d061e1b9a014c2df227500960128ef11d65009601280271d8100962a3838b004a1dcc7614025819a3acc63e80291cca009411480451d460aac2f581f480533acc014842d089a02a475e4029805200bc0668eb305763b0c8b8888710b202bc02581f70132475c2dc8375055604843038ea28053) (ReplayFast.packedGroup 4 0xa5c00a800f141a018200ac027002a008414f8f071ef6090c7c5401986864a3a000c0010011005e00f9212801f009c70a4001805e006c04d80b9000a4d3c1fe800f0d5200041ba84c2801f007c0504005800e0dcc0209321000e151c01b800f06e600ac3f38005004e007c15d85e105822c34009801703922af489a808f0d8a0cb4247857b19b1005e00782c100060dcc00281db13de0a740e0401585460a62007c02b06e61f9c39f870301f231740028009001e0ce4133801700324d1400f85bb03e2039a007c00303e6003c1e3801513b500ae0038373000a00ac04c800a8057007c12e400597ca007c0038009000a01b41a2837300823bc46d081250a8e07cc0f680130096018c0a38094800b01540028029804e007c94b927a803f00a400f8027097600b4404801f005500b600f8033005700ac39c80608057009c014801f01623bc43b980550a8e00b40038009110a0ddc1ba802b1bd6000c1a180dc806709641028331037209cc043805706ee01141ab4029800e0dd41428041167a16e49128009000e0aec8eb802f1de2007c0148033031a01ca019c25f04c207540908039026e2f2499e402988d60d0c04d401f803e00a2015c25f055603c40a84029800e01541bb800904c2001c0208029251e34440f98bc900260a444054029800e)) (q (ReplayFast.packedGroup 3 0xce400b8014803301a401d806b068a0bfc24a4015810a09c40018345188a2e440338c2702520d6c0ab81b080271c54007853a802300044eb8001008600f40078a9900b61ea45508011000200f417382ff00462a8c31e8028801f000429a800f13ae00f40218aa1014629a406a93bd1521003e29a80ff001e01440428a550062014400493bd00f2027c521400f8a6a147400780ff003e024461a80530fb209c402d860b0006349c24e8b5e801f041c00783730a8e0332008c3730049003e29a801f05ce347c51c874480030d0c19d8d9f0686000c19d83730002009c00c8009002e07e42a381f503e616ec2de80110026) (q (ReplayFast.packedGroup 2 0x2c00e8095010a00040188583020e138a001c01101fe000431e8055005100060098011001200041b98a57068a0cf40018017002a00340348b8f007e30940ab80ad186a161c069400d8022003c01380950166292c0068a190b1e01745264015810a0142000c0130022002400780010a3a0dcc00c82710006) (ReplayFast.packedGroup 1 0x2a800300020012001c9ed000e01f402d802505ea0c2c55c806515dd000602080070a3a004400980ff0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33438 : (runProg 6 (evenMask 217) (s33438,get4 s33438 0) p33438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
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
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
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
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7363 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z925 20),(R Z4976 u76 76),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5804,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u20 Z2654 20),(R Z6636 u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,(R Z7668 u104 104),(R u65 Z239 65)⟩,⟨Z1259,Z5147,Z1259,Z1259⟩,⟨Z2016,(R Z5990 u68 68),Z2016,Z2016⟩,⟨(R u127 Z2852 127),(R Z6743 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z463,Z3813,(R Z7826 u104 104),Z463⟩,⟨(R u20 Z1409 20),Z5464,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2214,Z6151,Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4758,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5676 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2366,Z6472,Z2366,Z2366⟩,⟨Z3208,Z7080,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,Z7428,(R u1 Z36 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R (R Z5008 u48 48) u76 76) u112 112),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1917,Z5829,Z1917,Z1917⟩,⟨(R u113 Z2731 113),(R Z6664 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z295,Z3661,(R Z7685 u116 116),Z295⟩,⟨Z1298,(R (R Z5188 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2049,(R Z6016 u68 68),Z2049,Z2049⟩,⟨Z2912,(R Z6791 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R Z510 u106 106),Z3854,(R Z7850 u116 116),(R Z510 u106 106)⟩,⟨Z1464,(R (R Z5555 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2246,Z6254,Z2246,Z2246⟩,⟨Z3091,Z6934,Z3091,Z3091⟩⟩,⟨⟨(R u94 Z717 94),Z4863,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1761,Z5722,Z1761,Z1761⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6544 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7128,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,Z7573,(R u1 Z100 1)⟩,⟨(R Z1075 u81 81),(R Z5028 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1935,(R (R Z5857 u48 48) u112 112),Z1935,Z1935⟩,⟨Z2773,Z6688,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z343 79),Z3703,(R Z7752 u104 104),(R u79 Z343 79)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z5363 u86 86),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨Z2122,Z6071,Z2122,Z2122⟩,⟨Z2966,(R Z6827 u68 68),Z2966,Z2966⟩⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨(R u94 Z1533 94),Z5603,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6311,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3120,Z6993,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z746 79),Z4891,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z5754 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2530 113),(R Z6575 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z7157 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3566,(R Z7645 u104 104),(R u20 Z161 20)⟩,⟨(R u88 Z1162 88),(R Z5078 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1960,Z5907,Z1960,Z1960⟩,⟨(R Z2803 u86 86),(R Z6716 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R Z7780 u104 104),(R u1 Z411 1)⟩,⟨Z1390,(R Z5388 u86 86),Z1390,Z1390⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨Z3002,(R (R Z6856 u68 68) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5636 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2338,Z6416,Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R Z7020 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4939 u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1830,Z5780,Z1830,Z1830⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6608,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3292 127),(R Z7304 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,(R Z7382 u104 104),(R u1 Z12 1)⟩,⟨Z943,(R Z4982 u76 76),Z943,Z943⟩,⟨Z1892,(R (R Z5812 u48 48) u112 112),Z1892,Z1892⟩,⟨Z2664,(R (R Z6644 u104 104) u116 116),Z2664,Z2664⟩⟩,⟨⟨Z263,Z3633,(R Z7672 u104 104),Z263⟩,⟨Z1264,Z5157,Z1264,Z1264⟩,⟨(R Z2025 u104 104),(R Z5996 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2862,(R Z6764 u68 68),Z2862,Z2862⟩⟩,⟨⟨Z474,Z3820,(R (R Z7830 u104 104) u116 116),Z474⟩,⟨Z1413,(R Z5493 u106 106),Z1413,Z1413⟩,⟨Z2223,(R Z6159 u116 116),Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6889,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4789 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5694 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2370 u48 48),Z6480,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u94 Z3213 94),(R Z7104 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z7433,(R u1 Z42 1)⟩,⟨Z1023,(R Z5012 u76 76),Z1023,Z1023⟩,⟨Z1922,(R Z5838 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2739 113),Z6672,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3668,Z7736,(R Z299 u86 86)⟩,⟨(R u82 Z1316 82),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2055 u48 48),(R Z6027 u68 68),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u49 Z2932 49),(R Z6812 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3861,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1478 94),(R Z5569 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2256,Z6264,Z2256,Z2256⟩,⟨Z3095,Z6970,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4872 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1783,Z5729,Z1783,Z1783⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6552,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z7133,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R Z7590 u104 104),(R u65 Z126 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5041 u76 76) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z1939,(R (R Z5863 u48 48) u112 112),Z1939,Z1939⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨Z353,Z3722,(R Z7756 u116 116),Z353⟩,⟨Z1343,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1343,Z1343⟩,⟨(R Z2134 u106 106),Z6080,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2978,(R (R Z6841 u68 68) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,⟨(R u94 Z1545 94),Z5607,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2312,Z6330,Z2312,Z2312⟩,⟨Z3124,(R Z6998 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4899 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z5760,Z1817,Z1817⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6584,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3259 127),Z7162,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3579,(R Z7649 u116 116),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z5098 u48 48) u112 112),Z1181,Z1181⟩,⟨Z1970,Z5939,Z1970,Z1970⟩,⟨(R u63 Z2814 63),(R Z6722 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R Z7798 u104 104),(R u65 Z434 65)⟩,⟨Z1395,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1395,Z1395⟩,⟨Z2151,Z6124,Z2151,Z2151⟩,⟨(R Z3012 u106 106),(R (R Z6865 u68 68) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4696 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨Z2342,Z6431,Z2342,Z2342⟩,⟨Z3182,Z7032,Z3182,Z3182⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1834,Z5787,Z1834,Z1834⟩,⟨(R u49 Z2596 49),Z6615,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3299 127),Z7331,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R Z7395 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4988 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1897,(R Z5817 u106 106),Z1897,Z1897⟩,⟨Z2668,(R Z6651 u104 104),Z2668,Z2668⟩⟩,⟨⟨Z272,Z3641,Z7677,Z272⟩,⟨(R Z1282 u81 81),(R (R Z5168 u48 48) u112 112),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2033,(R (R Z6003 u68 68) u104 104),Z2033,Z2033⟩,⟨(R Z2881 u24 24),(R Z6775 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z483,Z3829,(R Z7837 u116 116),Z483⟩,⟨Z1427,Z5512,Z1427,Z1427⟩,⟨Z2235,Z6167,Z2235,Z2235⟩,⟨(R u127 Z3063 127),Z6917,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4819 u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1734,(R (R Z5704 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2383,Z6485,Z2383,Z2383⟩,⟨(R u94 Z3218 94),Z7110,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7451,(R u65 Z68 65)⟩,⟨Z1048,(R Z5018 u76 76),Z1048,Z1048⟩,⟨Z1926,(R Z5845 u106 106),Z1926,Z1926⟩,⟨Z2750,(R Z6678 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3690,(R Z7741 u104 104),(R u15 Z318 15)⟩,⟨(R u82 Z1323 82),(R Z5341 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2095,Z6038,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6817 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),(R (R Z5582 u48 48) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2263 u48 48),Z6280,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3101,(R Z6975 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z734 15),Z4878,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1789,(R (R Z5739 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u49 Z2511 49),(R Z6559 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),(R Z7142 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R (R Z7615 u104 104) u116 116),(R u65 Z130 65)⟩,⟨(R Z1151 u24 24),(R Z5050 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1943,(R (R Z5869 u48 48) u112 112),Z1943,Z1943⟩,⟨Z2787,(R Z6703 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R Z376 u24 24),Z3727,(R Z7763 u116 116),(R Z376 u24 24)⟩,⟨Z1369,(R (R Z5375 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2139,Z6087,Z2139,Z2139⟩,⟨Z2986,(R (R Z6845 u68 68) u116 116),Z2986,Z2986⟩⟩,⟨⟨Z590,(R (R Z4405 u48 48) u112 112),Z590,Z590⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5616,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7009 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4910 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,(R Z5769 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2544 49),(R Z6592 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3264,Z7169,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3594,Z7655,(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),Z5118,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1974 u104 104),Z5951,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6728 u68 68) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R Z7815 u116 116),(R u65 Z446 65)⟩,⟨Z1400,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1400,Z1400⟩,⟨Z2155,Z6136,Z2155,Z2155⟩,⟨(R Z3016 u106 106),(R Z6870 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5650,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2347,Z6444,Z2347,Z2347⟩,⟨Z3189,Z7058,Z3189,Z3189⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4950 u76 76) u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1838,(R Z5796 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2610 49),Z6623,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,Z7338,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7424,(R u65 Z25 65)⟩,⟨(R u20 Z978 20),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1905,Z5823,Z1905,Z1905⟩,⟨(R u49 Z2707 49),Z6656,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3647,Z7681,Z284⟩,⟨(R Z1287 u81 81),(R (R Z5179 u48 48) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2040,(R Z6010 u68 68),Z2040,Z2040⟩,⟨(R Z2885 u24 24),(R Z6784 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z506 u76 76),Z3842,(R Z7846 u116 116),(R Z506 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5533,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2240,Z6244,Z2240,Z2240⟩,⟨Z3082,Z6924,Z3082,Z3082⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4845 u48 48) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1750,Z5714,Z1750,Z1750⟩,⟨(R (R Z2396 u106 106) u112 112),Z6536,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u94 Z3222 94),Z7114,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R Z7480 u116 116),Z88⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5024 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1930,(R Z5850 u106 106),Z1930,Z1930⟩,⟨Z2766,Z6683,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z334 79),Z3696,(R Z7748 u104 104),(R u79 Z334 79)⟩,⟨(R u94 Z1327 94),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2107,Z6056,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6823 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3875,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1527 94),Z5595,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6290,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3113,(R Z6979 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z742 79),(R Z4887 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1799,(R (R Z5748 u48 48) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2525 113),Z6567,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R Z7153 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3553,(R Z7631 u116 116),(R u20 Z155 20)⟩,⟨(R u88 Z1156 88),(R Z5054 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1956,Z5879,Z1956,Z1956⟩,⟨Z2796,Z6711,Z2796,Z2796⟩⟩,⟨⟨(R u88 Z382 88),Z3737,(R Z7767 u116 116),(R u88 Z382 88)⟩,⟨Z1382,(R Z5380 u86 86),Z1382,Z1382⟩,⟨Z2143,Z6096,Z2143,Z2143⟩,⟨Z2991,(R Z6851 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4636 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5623,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2328,Z6344,Z2328,Z2328⟩,⟨(R u127 Z3154 127),(R Z7016 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4918 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z5773 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2572 113),Z6600,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3269 63),Z7295,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3614,Z7663,(R u65 Z232 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5134 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1978,(R Z5960 u68 68),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6738 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,(R Z7822 u104 104),(R u65 Z452 65)⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨Z2191,(R Z6144 u104 104),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6877 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,(R (R Z4744 u76 76) u106 106),Z682,Z682⟩,⟨(R u88 Z1649 88),Z5663,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2355,Z6459,Z2355,Z2355⟩,⟨(R Z3199 u30 30),Z7067,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4968 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5800 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R Z6631 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3325,(R Z7355 u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z7368,(R u1 Z4 1)⟩,⟨(R u20 Z926 20),(R Z4978 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5807 u48 48) u112 112),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u20 Z2656 20),(R Z6639 u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z247,Z3619,(R Z7669 u104 104),Z247⟩,⟨Z1260,Z5148,Z1260,Z1260⟩,⟨Z2019,(R Z5991 u68 68),Z2019,Z2019⟩,⟨Z2855,(R (R Z6745 u68 68) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z465,Z3814,(R (R Z7827 u104 104) u116 116),Z465⟩,⟨Z1410,(R (R Z5469 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2217,Z6152,Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4761 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5683 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2367,Z6473,Z2367,Z2367⟩,⟨(R u94 Z3210 94),Z7081,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,Z7429,(R u1 Z37 1)⟩,⟨(R (R u20 (R Z993 u18 18) 20) u24 24),(R Z5009 u76 76),(R (R u20 (R Z993 u18 18) 20) u24 24),(R (R u20 (R Z993 u18 18) 20) u24 24)⟩,⟨Z1918,(R (R Z5832 u48 48) u112 112),Z1918,Z1918⟩,⟨(R u113 Z2732 113),Z6667,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3663,(R Z7686 u116 116),(R Z296 u86 86)⟩,⟨Z1304,(R (R Z5189 u48 48) u112 112),Z1304,Z1304⟩,⟨(R Z2051 u48 48),(R (R Z6019 u68 68) u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u49 Z2920 49),(R Z6806 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3858,(R Z7852 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1465,Z5558,Z1465,Z1465⟩,⟨Z2250,Z6255,Z2250,Z2250⟩,⟨Z3092,(R Z6943 u116 116),Z3092,Z3092⟩⟩,⟨⟨Z719,(R (R Z4864 u48 48) u112 112),Z719,Z719⟩,⟨(R Z1762 u106 106),Z5723,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7130 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,(R Z7575 u116 116),(R u1 Z101 1)⟩,⟨Z1086,(R (R (R Z5032 u48 48) u76 76) u112 112),Z1086,Z1086⟩,⟨Z1936,(R (R Z5858 u48 48) u112 112),Z1936,Z1936⟩,⟨Z2774,(R Z6691 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u79 Z344 79),Z3710,(R Z7753 u104 104),(R u79 Z344 79)⟩,⟨(R u94 Z1333 94),(R Z5364 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R Z2130 u106 106),(R Z6075 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2968,(R Z6828 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,⟨(R u94 Z1538 94),(R (R Z5604 u48 48) u112 112),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2295,Z6312,Z2295,Z2295⟩,⟨(R Z3121 u116 116),(R Z6994 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4894 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R (R Z5757 u48 48) u112 112),Z1813,Z1813⟩,⟨(R u113 Z2531 113),Z6579,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7158,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z163,Z3572,Z7646,Z163⟩,⟨Z1167,(R (R Z5081 u86 86) u106 106),Z1167,Z1167⟩,⟨Z1967,Z5914,Z1967,Z1967⟩,⟨(R Z2804 u86 86),(R Z6718 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R Z7788 u116 116),(R u1 Z414 1)⟩,⟨Z1392,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1392,Z1392⟩,⟨Z2148,Z6112,Z2148,Z2148⟩,⟨Z3004,(R Z6861 u68 68),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5637 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2339,Z6420,Z2339,Z2339⟩,⟨(R u127 Z3166 127),(R Z7021 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4941 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1831,(R (R Z5783 u48 48) u112 112),Z1831,Z1831⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6610,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3294 127),Z7305,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7387,(R u1 Z15 1)⟩,⟨Z960,(R (R Z4984 u76 76) u106 106),Z960,Z960⟩,⟨Z1893,(R (R Z5813 u48 48) u112 112),Z1893,Z1893⟩,⟨(R u20 Z2665 20),(R Z6645 u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z267,Z3635,Z7673,Z267⟩,⟨Z1265,(R Z5158 u106 106),Z1265,Z1265⟩,⟨(R Z2027 u104 104),(R Z5999 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2865,(R Z6767 u68 68),Z2865,Z2865⟩⟩,⟨⟨Z475,Z3823,(R (R Z7831 u104 104) u116 116),Z475⟩,⟨(R u20 Z1414 20),(R (R Z5499 u48 48) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2224,(R Z6160 u116 116),Z2224,Z2224⟩,⟨(R u127 Z3057 127),(R Z6894 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4792 u86 86) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R Z2372 u48 48),(R Z6481 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3214,Z7105,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,Z7444,(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5014 u76 76) u106 106),Z1025,Z1025⟩,⟨Z1923,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6674,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3677,(R Z7738 u116 116),(R u15 Z308 15)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z5333 u86 86) u106 106),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R Z2056 u48 48),(R Z6028 u68 68),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u113 Z2940 113),(R Z6813 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3862,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),(R (R Z5573 u48 48) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2257,Z6272,Z2257,Z2257⟩,⟨Z3096,Z6972,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z730 15),Z4874,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1786,Z1786⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6555,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z7134 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R Z7594 u116 116),(R u65 Z127 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z1940,(R (R Z5864 u48 48) u112 112),Z1940,Z1940⟩,⟨Z2779,Z6697,Z2779,Z2779⟩⟩,⟨⟨Z360,Z3724,Z7758,Z360⟩,⟨Z1345,(R Z5371 u86 86),Z1345,Z1345⟩,⟨Z2135,Z6082,Z2135,Z2135⟩,⟨Z2981,(R Z6842 u68 68),Z2981,Z2981⟩⟩,⟨⟨Z587,Z3885,Z587,Z587⟩,⟨(R u94 (R Z1547 u86 86) 94),Z5608,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2313,Z6331,Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6999,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4900 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R (R Z5764 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨(R u127 Z3260 127),(R Z7164 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3589,Z7650,(R u1 Z201 1)⟩,⟨(R u88 Z1216 88),(R (R Z5111 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1971 u104 104),(R Z5942 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6723 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R Z7799 u104 104),(R u65 Z437 65)⟩,⟨(R u20 Z1396 20),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2152,Z6131,Z2152,Z2152⟩,⟨Z3013,(R (R (R Z6866 u68 68) u104 104) u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z657 79),(R Z4733 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5647 u48 48) u112 112),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2343,Z6436,Z2343,Z2343⟩,⟨Z3183,(R Z7034 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4947 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1835,Z5788,Z1835,Z1835⟩,⟨(R u49 Z2597 49),Z6616,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7411,(R u65 Z21 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4989 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1899,(R Z5818 u106 106),Z1899,Z1899⟩,⟨Z2700,(R Z6652 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z275,Z3642,Z7678,Z275⟩,⟨(R Z1283 u81 81),(R Z5173 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2034,(R (R Z6004 u68 68) u104 104),Z2034,Z2034⟩,⟨(R Z2882 u24 24),(R Z6777 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z484,Z3830,Z7839,Z484⟩,⟨Z1433,(R (R Z5517 u48 48) u112 112),Z1433,Z1433⟩,⟨Z2236,Z6168,Z2236,Z2236⟩,⟨Z3068,Z6920,Z3068,Z3068⟩⟩,⟨⟨Z710,(R (R Z4822 u48 48) u112 112),Z710,Z710⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨Z2384,Z6488,Z2384,Z2384⟩,⟨(R u94 Z3219 94),(R Z7111 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3458,(R Z7458 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1049,(R Z5019 u76 76),Z1049,Z1049⟩,⟨Z1927,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1927,Z1927⟩,⟨Z2753,(R Z6679 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3691,Z7744,(R u15 Z320 15)⟩,⟨Z1324,(R Z5342 u86 86),Z1324,Z1324⟩,⟨Z2096,Z6039,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6819 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),(R (R Z5583 u48 48) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2264 u48 48),(R Z6282 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3107,Z6976,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4879 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R (R Z5743 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2515 49),(R Z6560 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7144,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3536,(R Z7616 u104 104),(R Z139 u68 68)⟩,⟨(R Z1153 u24 24),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1944,(R (R Z5870 u48 48) u112 112),Z1944,Z1944⟩,⟨Z2790,(R Z6704 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R Z377 u24 24),Z3729,Z7764,(R Z377 u24 24)⟩,⟨Z1375,(R Z5377 u86 86),Z1375,Z1375⟩,⟨Z2140,(R Z6091 u116 116),Z2140,Z2140⟩,⟨Z2988,(R Z6846 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z591,(R (R Z4407 u48 48) u112 112),Z591,Z591⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5617,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2319,(R Z6339 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z7012,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4911 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1822,Z1822⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z7170 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3595,(R Z7657 u116 116),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5124,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1975,(R Z5955 u68 68),Z1975,Z1975⟩,⟨(R u127 Z2837 127),(R Z6729 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7819 u104 104),(R u65 Z447 65)⟩,⟨Z1401,(R Z5415 u86 86),Z1401,Z1401⟩,⟨Z2156,Z6139,Z2156,Z2156⟩,⟨(R Z3017 u106 106),(R Z6873 u68 68),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z669,(R Z4740 u76 76),Z669,Z669⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5652,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2348,Z6448,Z2348,Z2348⟩,⟨Z3191,(R Z7061 u104 104),Z3191,Z3191⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z4951 u76 76) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1843,(R Z5797 u106 106),Z1843,Z1843⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3321,(R Z7340 u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,Z7425,(R u65 Z28 65)⟩,⟨(R u20 Z979 20),(R Z5002 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1906,(R (R Z5824 u48 48) u112 112),Z1906,Z1906⟩,⟨(R u49 Z2712 49),Z6659,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z286,Z3649,(R Z7682 u116 116),Z286⟩,⟨Z1288,(R (R Z5183 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2042,(R Z6011 u68 68),Z2042,Z2042⟩,⟨(R u88 Z2889 88),(R (R Z6786 u68 68) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3843,(R Z7847 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5538 u48 48) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2241,Z6245,Z2241,Z2241⟩,⟨Z3085,(R Z6925 u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u94 Z714 94),Z4850,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1751,Z5715,Z1751,Z1751⟩,⟨(R (R Z2397 u106 106) u112 112),Z6539,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),(R Z7115 u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z7486 u116 116),(R u1 Z89 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5025 u48 48) u76 76) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1931,(R Z5851 u106 106),Z1931,Z1931⟩,⟨Z2767,Z6684,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R Z7749 u104 104),(R u79 Z335 79)⟩,⟨(R u82 Z1328 82),(R Z5350 u86 86),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2108,Z6063,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6824 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,Z3876,Z567,Z567⟩,⟨(R u94 Z1529 94),Z5598,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6292,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3116,Z6980,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z743 79),(R Z4888 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1800,(R (R Z5749 u48 48) u112 112),Z1800,Z1800⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),(R Z7154 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3557,Z7632,(R u20 Z158 20)⟩,⟨(R u88 Z1158 88),(R Z5055 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,Z5882,Z1957,Z1957⟩,⟨Z2800,Z6712,Z2800,Z2800⟩⟩,⟨⟨(R u88 Z393 88),Z3738,Z7768,(R u88 Z393 88)⟩,⟨Z1387,(R Z5381 u86 86),Z1387,Z1387⟩,⟨Z2144,Z6099,Z2144,Z2144⟩,⟨Z2992,(R (R Z6853 u68 68) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z631 15),Z4637,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5624,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R Z7017 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4919 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,Z5774,Z1826,Z1826⟩,⟨(R u113 Z2573 113),(R Z6603 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),Z7297,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3615,(R Z7664 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5144 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1981,(R Z5968 u68 68),Z1981,Z1981⟩,⟨(R u127 Z2847 127),(R Z6739 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3797,(R Z7823 u104 104),Z455⟩,⟨(R u20 Z1405 20),(R (R Z5439 u48 48) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2210,Z6147,Z2210,Z2210⟩,⟨(R u63 Z3025 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,(R (R (R Z4747 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5667,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2357,Z6460,Z2357,Z2357⟩,⟨(R Z3200 u30 30),Z7069,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4969 u76 76),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5801 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2636 113),(R Z6632 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3326,Z7356,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3372,(R (R Z7380 u104 104) u116 116),(R u1 Z8 1)⟩,⟨Z934,(R Z4980 u76 76),Z934,Z934⟩,⟨Z1871,Z5808,Z1871,Z1871⟩,⟨(R u20 Z2657 20),(R Z6640 u104 104),(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨Z261,Z3620,(R (R Z7670 u104 104) u116 116),Z261⟩,⟨Z1261,(R (R Z5153 u48 48) u112 112),Z1261,Z1261⟩,⟨Z2022,(R Z5992 u68 68),Z2022,Z2022⟩,⟨Z2859,(R Z6746 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z471,Z3816,(R Z7828 u104 104),Z471⟩,⟨(R u20 Z1411 20),Z5470,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2218,Z6155,Z2218,Z2218⟩,⟨(R u127 Z3050 127),(R Z6883 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4763,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2368,Z6474,Z2368,Z2368⟩,⟨Z3211,Z7095,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,(R Z7431 u116 116),(R u1 Z39 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5010 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1919,(R (R Z5833 u48 48) u112 112),Z1919,Z1919⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3665,Z7687,(R Z297 u86 86)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z5317 u86 86),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R Z2052 u48 48),(R (R Z6020 u68 68) u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u49 Z2921 49),(R Z6808 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R Z5562 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2251,Z6256,Z2251,Z2251⟩,⟨Z3093,Z6959,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z726 15),(R Z4869 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u106 106),Z5724,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7131,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3515,Z7576,(R u1 Z103 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,⟨Z1937,(R (R Z5859 u48 48) u112 112),Z1937,Z1937⟩,⟨Z2776,(R Z6692 u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z346 79),Z3716,Z7754,(R u79 Z346 79)⟩,⟨(R u82 Z1334 82),(R (R Z5366 u86 86) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2131 u106 106),(R Z6076 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2976,(R Z6839 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z581,Z3881,Z581,Z581⟩,⟨(R u94 Z1539 94),Z5605,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2300,(R Z6323 u104 104),Z2300,Z2300⟩,⟨(R Z3122 u116 116),Z6996,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z748 79),Z4895,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z5758,Z1814,Z1814⟩,⟨(R u113 Z2534 113),Z6580,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3257 127),Z7159,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z194,Z3575,Z7647,Z194⟩,⟨Z1168,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1168,Z1168⟩,⟨Z1968,Z5915,Z1968,Z1968⟩,⟨(R Z2805 u86 86),(R Z6719 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R Z7794 u116 116),(R u1 Z415 1)⟩,⟨Z1393,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1393,Z1393⟩,⟨Z2149,Z6120,Z2149,Z2149⟩,⟨Z3006,(R (R Z6863 u68 68) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5639 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2340,(R Z6423 u104 104),Z2340,Z2340⟩,⟨Z3175,(R Z7028 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4942 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1832,(R (R Z5784 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2594,Z6611,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7320,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R Z7389 u116 116),(R u1 Z18 1)⟩,⟨Z961,(R Z4986 u76 76),Z961,Z961⟩,⟨Z1894,Z5814,Z1894,Z1894⟩,⟨(R u20 Z2666 20),(R Z6647 u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z269,Z3637,Z7674,Z269⟩,⟨Z1267,Z5159,Z1267,Z1267⟩,⟨(R Z2028 u104 104),(R Z6000 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,(R (R Z6772 u68 68) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z478,Z3826,(R Z7832 u104 104),Z478⟩,⟨Z1421,Z5510,Z1421,Z1421⟩,⟨Z2229,Z6163,Z2229,Z2229⟩,⟨(R u127 Z3061 127),Z6896,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,(R (R (R Z4795 u48 48) u86 86) u112 112),Z706,Z706⟩,⟨Z1723,(R (R Z5702 u48 48) u112 112),Z1723,Z1723⟩,⟨(R Z2374 u48 48),(R Z6483 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3215,Z7108,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R Z7446 u104 104),(R u65 Z66 65)⟩,⟨Z1031,(R Z5016 u76 76),Z1031,Z1031⟩,⟨Z1924,(R Z5840 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2744 113),Z6675,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3686,Z7739,(R u15 Z309 15)⟩,⟨(R u94 Z1321 94),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2083,Z6031,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3863,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R Z5577 u48 48) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2258,Z6275,Z2258,Z2258⟩,⟨Z3097,Z6973,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z731 15),(R Z4876 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R Z5736 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2509 49),Z6556,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),Z7135,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,Z7595,(R u65 Z128 65)⟩,⟨Z1129,(R (R (R Z5047 u48 48) u76 76) u112 112),Z1129,Z1129⟩,⟨Z1941,(R (R Z5865 u48 48) u112 112),Z1941,Z1941⟩,⟨Z2781,Z6699,Z2781,Z2781⟩⟩,⟨⟨Z366,Z3725,(R Z7760 u116 116),Z366⟩,⟨Z1364,(R Z5372 u86 86),Z1364,Z1364⟩,⟨Z2137,Z6083,Z2137,Z2137⟩,⟨Z2982,(R Z6843 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z588,Z3886,Z588,Z588⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5610 u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨Z2316,Z6332,Z2316,Z2316⟩,⟨(R u63 Z3127 63),Z7000,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4905 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1819,Z5765,Z1819,Z1819⟩,⟨(R u49 Z2542 49),Z6588,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z7165,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3591,Z7651,(R u1 Z206 1)⟩,⟨(R u88 Z1217 88),Z5112,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z1972 u104 104),(R Z5943 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6724 u68 68) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R (R Z7800 u104 104) u116 116),(R u65 Z440 65)⟩,⟨Z1397,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1397,Z1397⟩,⟨Z2153,Z6132,Z2153,Z2153⟩,⟨(R Z3014 u106 106),(R (R Z6867 u68 68) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4735 u76 76) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5648 u48 48) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2344,(R Z6439 u116 116),Z2344,Z2344⟩,⟨Z3185,Z7036,Z3185,Z3185⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1836,(R Z5789 u106 106),Z1836,Z1836⟩,⟨(R u49 Z2598 49),(R Z6619 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z7335,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3397,Z7421,(R u65 Z23 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4990 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1900,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1900,Z1900⟩,⟨(R u49 Z2701 49),Z6654,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z277,Z3644,(R Z7679 u116 116),Z277⟩,⟨(R Z1285 u81 81),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2036,(R Z6007 u68 68),Z2036,Z2036⟩,⟨(R Z2883 u24 24),(R Z6781 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z491,Z3831,(R Z7840 u116 116),Z491⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5528 u48 48) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2237,Z6234,Z2237,Z2237⟩,⟨Z3071,Z6922,Z3071,Z3071⟩⟩,⟨⟨(R u94 Z711 94),Z4827,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1736,(R Z5710 u106 106),Z1736,Z1736⟩,⟨Z2394,Z6492,Z2394,Z2394⟩,⟨Z3220,Z7112,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R Z7465 u116 116),(R u65 Z70 65)⟩,⟨Z1063,(R Z5020 u76 76),Z1063,Z1063⟩,⟨Z1928,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1928,Z1928⟩,⟨Z2757,(R Z6680 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z328 79),Z3692,(R Z7745 u116 116),(R u79 Z328 79)⟩,⟨(R u94 (R u82 Z1325 82) 94),(R Z5343 u86 86),(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩,⟨Z2104,Z6040,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6821 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,Z5589,Z1491,Z1491⟩,⟨Z2276,Z6287,Z2276,Z2276⟩,⟨Z3109,Z6977,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1797,Z5744,Z1797,Z1797⟩,⟨(R u49 Z2518 49),Z6563,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7151,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z146,Z3538,(R Z7617 u104 104),Z146⟩,⟨(R Z1154 u24 24),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1949,(R (R Z5871 u48 48) u112 112),Z1949,Z1949⟩,⟨Z2791,(R Z6707 u116 116),Z2791,Z2791⟩⟩,⟨⟨(R Z378 u24 24),Z3733,Z7765,(R Z378 u24 24)⟩,⟨Z1376,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1376,Z1376⟩,⟨Z2141,(R Z6092 u116 116),Z2141,Z2141⟩,⟨Z2989,(R Z6847 u68 68),Z2989,Z2989⟩⟩,⟨⟨Z618,(R (R Z4608 u48 48) u112 112),Z618,Z618⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5618 u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2326,(R Z6340 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7013 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4912 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1823,(R Z5771 u106 106),Z1823,Z1823⟩,⟨(R u49 Z2547 49),Z6596,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R Z7171 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3596,(R Z7660 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5125,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z1976 u104 104),(R Z5956 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6730 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,(R (R Z7820 u104 104) u116 116),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),(R Z5417 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2160,Z6140,Z2160,Z2160⟩,⟨(R u63 Z3019 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z671,(R Z4741 u76 76),Z671,Z671⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5659 u48 48) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2353,Z6455,Z2353,Z2353⟩,⟨Z3194,Z7062,Z3194,Z3194⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4956 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1844,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1844,Z1844⟩,⟨(R u113 Z2633 113),Z6627,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,Z7341,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3420,Z7426,(R (R u65 Z34 65) u81 81)⟩,⟨(R u20 Z980 20),(R Z5003 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1911,Z5825,Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6660,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z288,Z3651,Z7683,Z288⟩,⟨Z1291,Z5185,Z1291,Z1291⟩,⟨Z2043,(R Z6012 u68 68),Z2043,Z2043⟩,⟨(R u88 Z2900 88),(R Z6788 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3847,Z7848,(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5547 u48 48) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2242,Z6246,Z2242,Z2242⟩,⟨Z3086,(R Z6929 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z715,(R (R Z4855 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1759 u106 106),Z5716,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6540,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3224,Z7116,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,Z7488,(R u1 Z91 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5026 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1933,(R (R Z5853 u48 48) u112 112),Z1933,Z1933⟩,⟨Z2768,Z6686,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z340 79),Z3699,(R Z7750 u104 104),(R u79 Z340 79)⟩,⟨(R u82 Z1329 82),(R Z5351 u86 86),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2109,Z6067,Z2109,Z2109⟩,⟨Z2961,(R Z6825 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,⟨(R u94 Z1530 94),Z5599,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6301,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3118 u116 116),Z6981,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z744 79),Z4889,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,Z5750,Z1808,Z1808⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z159,Z3560,Z7643,Z159⟩,⟨(R u88 Z1159 88),(R Z5056 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1958,Z5883,Z1958,Z1958⟩,⟨(R Z2801 u86 86),(R Z6713 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3739,(R Z7777 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1388,(R (R Z5383 u86 86) u106 106),Z1388,Z1388⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨Z2995,(R Z6854 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z633 15),(R Z4649 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5628 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2330,Z6411,Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z7018 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4920 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1828,(R (R Z5775 u48 48) u112 112),Z1828,Z1828⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6604 u104 104),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3273 63),Z7298,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3616,Z7665,(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5145,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2001,(R Z5981 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2849 127),(R (R Z6741 u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3799,(R (R Z7824 u104 104) u116 116),Z459⟩,⟨Z1406,(R (R Z5450 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2211,Z6148,Z2211,Z2211⟩,⟨(R u63 Z3035 63),(R Z6879 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4749 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5668 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2358,(R Z6465 u104 104),Z2358,Z2358⟩,⟨(R Z3201 u30 30),Z7070,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z917,(R Z4970 u76 76),Z917,Z917⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5802,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6634 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3327,Z7360,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7381 u104 104),(R u1 Z9 1)⟩,⟨Z937,(R Z4981 u76 76),Z937,Z937⟩,⟨Z1885,(R (R Z5811 u48 48) u112 112),Z1885,Z1885⟩,⟨Z2658,(R (R Z6643 u104 104) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z262,Z3632,(R Z7671 u104 104),Z262⟩,⟨Z1262,Z5154,Z1262,Z1262⟩,⟨(R Z2024 u104 104),(R Z5995 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,(R Z6747 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z472,Z3817,(R Z7829 u104 104),Z472⟩,⟨(R u20 Z1412 20),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2219,Z6156,Z2219,Z2219⟩,⟨(R u127 Z3051 127),Z6888,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4764 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5692 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2369 u48 48),Z6476,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u94 Z3212 94),(R Z7100 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z7432,(R u1 Z40 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5011 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1920,(R (R Z5834 u48 48) u112 112),Z1920,Z1920⟩,⟨(R u113 Z2738 113),Z6671,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3666,(R Z7734 u104 104),(R Z298 u86 86)⟩,⟨(R u94 Z1315 94),(R Z5318 u86 86),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2053,(R Z6023 u68 68),Z2053,Z2053⟩,⟨(R u49 Z2930 49),(R (R Z6811 u68 68) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3860,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1471 u30 30),(R (R (R Z5568 u48 48) u106 106) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨Z3094,(R Z6964 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z727 15),Z4870,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,(R (R Z5728 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6551,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7132,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,Z7577,(R u1 Z104 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5040 u76 76) u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z1938,Z5860,Z1938,Z1938⟩,⟨Z2777,Z6695,Z2777,Z2777⟩⟩,⟨⟨Z349,Z3719,Z7755,Z349⟩,⟨Z1341,(R Z5368 u86 86),Z1341,Z1341⟩,⟨(R Z2133 u106 106),Z6079,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2977,(R Z6840 u68 68),Z2977,Z2977⟩⟩,⟨⟨Z585,Z3882,Z585,Z585⟩,⟨(R u94 Z1542 94),Z5606,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2303,Z6328,Z2303,Z2303⟩,⟨(R Z3123 u116 116),Z6997,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4898 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,Z5759,Z1815,Z1815⟩,⟨(R u113 Z2537 113),Z6583,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3258 127),(R Z7160 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3578,Z7648,(R u1 Z195 1)⟩,⟨Z1171,Z5093,Z1171,Z1171⟩,⟨Z1969,Z5935,Z1969,Z1969⟩,⟨Z2806,(R Z6721 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3756,(R Z7795 u116 116),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5401 u86 86) u106 106),Z1394,Z1394⟩,⟨Z2150,Z6123,Z2150,Z2150⟩,⟨Z3009,(R (R Z6864 u68 68) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4680 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5643 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2341,Z6430,Z2341,Z2341⟩,⟨Z3177,(R Z7031 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4943 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1833,(R (R Z5785 u48 48) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2595 49),Z6612,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3297 127),(R Z7325 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7392 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z4987 u48 48) u76 76) u112 112),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1896,Z5816,Z1896,Z1896⟩,⟨(R u20 Z2667 20),(R Z6648 u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z270,Z3639,(R Z7675 u116 116),Z270⟩,⟨Z1274,(R (R Z5161 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2031,(R (R Z6001 u68 68) u104 104),Z2031,Z2031⟩,⟨Z2871,(R Z6774 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z480,Z3828,Z7836,Z480⟩,⟨Z1424,Z5511,Z1424,Z1424⟩,⟨Z2231,Z6164,Z2231,Z2231⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4813,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1733,(R (R Z5703 u48 48) u112 112),Z1733,Z1733⟩,⟨Z2382,(R Z6484 u116 116),Z2382,Z2382⟩,⟨Z3217,Z7109,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3455,(R Z7450 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1046,(R (R (R Z5017 u48 48) u76 76) u112 112),Z1046,Z1046⟩,⟨Z1925,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1925,Z1925⟩,⟨(R u113 Z2745 113),Z6676,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3689,Z7740,(R u15 Z315 15)⟩,⟨(R u82 Z1322 82),(R Z5340 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2084,Z6032,Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6816 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3864,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),(R (R Z5581 u48 48) u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2262,Z6276,Z2262,Z2262⟩,⟨Z3100,Z6974,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z732 15),Z4877,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,(R Z5737 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2510 49),(R Z6558 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z7136,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,Z7596,(R u65 Z129 65)⟩,⟨Z1148,(R Z5048 u76 76),Z1148,Z1148⟩,⟨Z1942,Z5866,Z1942,Z1942⟩,⟨Z2782,Z6700,Z2782,Z2782⟩⟩,⟨⟨(R Z374 u24 24),Z3726,Z7762,(R Z374 u24 24)⟩,⟨Z1366,(R Z5373 u86 86),Z1366,Z1366⟩,⟨Z2138,Z6084,Z2138,Z2138⟩,⟨Z2984,(R Z6844 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z589,(R Z4396 u106 106),Z589,Z589⟩,⟨(R u94 Z1549 94),Z5615,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2317,Z6335,Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z7006 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4908 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,(R Z5768 u106 106),Z1820,Z1820⟩,⟨(R u49 Z2543 49),(R Z6591 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),Z7166,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3593,(R Z7653 u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1218 88),Z5116,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1973 u104 104),Z5947,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2829,(R Z6726 u68 68),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R Z7801 u104 104),(R u65 Z441 65)⟩,⟨(R u20 Z1399 20),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2154,Z6135,Z2154,Z2154⟩,⟨(R Z3015 u106 106),(R (R Z6868 u68 68) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4737 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u30 30),(R (R Z5649 u48 48) u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2345,(R Z6440 u116 116),Z2345,Z2345⟩,⟨Z3188,Z7056,Z3188,Z3188⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4949 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1837,(R (R Z5792 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2607 49),(R Z6620 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3319,(R Z7336 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,Z7422,(R u65 Z24 65)⟩,⟨(R Z969 u81 81),(R Z4992 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1901,(R Z5820 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2706 49),Z6655,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z282,Z3645,Z7680,Z282⟩,⟨(R Z1286 u81 81),(R Z5175 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2037,(R Z6008 u68 68),Z2037,Z2037⟩,⟨(R Z2884 u24 24),(R Z6783 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z502,Z3832,(R Z7841 u116 116),Z502⟩,⟨(R Z1442 u84 84),Z5532,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨Z3073,Z6923,Z3073,Z3073⟩⟩,⟨⟨Z712,Z4829,Z712,Z712⟩,⟨Z1737,(R (R Z5713 u48 48) u112 112),Z1737,Z1737⟩,⟨(R (R Z2395 u106 106) u112 112),Z6535,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3221 94),Z7113,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3463,(R (R Z7471 u104 104) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1064,(R (R Z5022 u76 76) u106 106),Z1064,Z1064⟩,⟨Z1929,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1929,Z1929⟩,⟨Z2762,Z6682,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z331 79),Z3694,Z7746,(R u79 Z331 79)⟩,⟨(R u94 Z1326 94),(R Z5347 u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2105,Z6043,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z5594 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2289 u106 106) u112 112),Z6288,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3110,Z6978,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z741 15),(R Z4886 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,(R (R Z5747 u48 48) u112 112),Z1798,Z1798⟩,⟨(R u49 Z2524 49),Z6564,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),(R Z7152 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3540,(R Z7624 u116 116),(R u20 Z149 20)⟩,⟨Z1155,(R (R (R Z5053 u48 48) u76 76) u112 112),Z1155,Z1155⟩,⟨Z1955,Z5872,Z1955,Z1955⟩,⟨Z2793,(R Z6708 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R Z379 u24 24),Z3735,(R Z7766 u116 116),(R Z379 u24 24)⟩,⟨Z1381,(R Z5379 u86 86),Z1381,Z1381⟩,⟨Z2142,Z6095,Z2142,Z2142⟩,⟨Z2990,(R (R Z6849 u68 68) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z621 15),Z4617,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R (R Z5621 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2327,Z6343,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z7014,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1824,(R Z5772 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2549 49),Z6599,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7172,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3613,Z7662,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5126,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1977,(R Z5959 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R Z6736 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3793,(R Z7821 u104 104),(R u65 Z450 65)⟩,⟨(R u20 Z1403 20),(R (R Z5427 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2189,(R Z6143 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R Z6876 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z676,(R Z4742 u76 76),Z676,Z676⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5661,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2354,Z6456,Z2354,Z2354⟩,⟨Z3198,Z7066,Z3198,Z3198⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1846,(R Z5799 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z7342,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,(R Z7427 u104 104),Z35⟩,⟨(R u20 Z990 20),(R Z5007 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1912,(R (R Z5828 u48 48) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z6663 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3654,Z7684,(R Z294 u86 86)⟩,⟨Z1292,(R (R Z5187 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2046,(R Z6015 u68 68),Z2046,Z2046⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6790 u68 68) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3848,(R Z7849 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨Z1447,(R Z5552 u106 106),Z1447,Z1447⟩,⟨Z2245,Z6248,Z2245,Z2245⟩,⟨Z3087,Z6930,Z3087,Z3087⟩⟩,⟨⟨(R u94 Z716 94),Z4859,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1760 u106 106),(R (R Z5721 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2401,(R Z6543 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7117,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7571 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5027 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1934,Z5854,Z1934,Z1934⟩,⟨Z2769,Z6687,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z341 79),Z3701,(R (R Z7751 u104 104) u116 116),(R u79 Z341 79)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z2121,Z6068,Z2121,Z2121⟩,⟨Z2965,(R (R Z6826 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,⟨(R u94 Z1532 94),(R Z5601 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6304,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3119 u116 116),Z6992,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4890 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,Z5751,Z1809,Z1809⟩,⟨(R u113 Z2528 113),Z6572,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z7156 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3561,Z7644,(R u20 Z160 20)⟩,⟨(R u88 Z1161 88),(R Z5074 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1959,Z5903,Z1959,Z1959⟩,⟨(R Z2802 u86 86),(R Z6715 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z406,Z3741,(R (R Z7779 u104 104) u116 116),Z406⟩,⟨Z1389,(R (R (R Z5386 u48 48) u86 86) u112 112),Z1389,Z1389⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨Z2998,(R Z6855 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z634 15),(R Z4651 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2331,Z6412,Z2331,Z2331⟩,⟨(R u127 Z3164 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4938 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1829,(R (R Z5779 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u113 Z2575 113),Z6607,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z7300 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3617,Z7666,(R u65 Z238 65)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨Z2015,(R Z5984 u68 68),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6742 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z460,Z3810,(R Z7825 u104 104),Z460⟩,⟨(R u20 Z1408 20),Z5462,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2212,Z6150,Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z6880 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z693,Z4754,Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5669,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2365,(R Z6467 u104 104),Z2365,Z2365⟩,⟨(R Z3203 u30 30),Z7077,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u20 Z922 20),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5803 u48 48) u112 112),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2652,(R Z6635 u104 104),Z2652,Z2652⟩,⟨Z3331,Z7361,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33438 ok33438)
