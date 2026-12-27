import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 9002956971651933814852) (lf 57349)) (node (lf 15101075617) (lf 117660227125306) (lf 15101075617) (lf 15101075617)) (node (lf 130856783569098) (lf 107758515519556) (lf 130856783569098) (lf 130856783569098)) (node (lf 16443662515) (lf 6789167512429386874900) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885902347) (lf 95667175669776) (lf 1062970472834891868) (lf 2885902347)) (node (lf 63225878454323) (lf 860288693024784392) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825607806998102042) (lf 990907373118521426) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 68727329366077) (lf 1098997066267262996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 117658213859356) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 882810540257738772) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 8560054936911655288840) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 8560118010396182773810) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477269) (lf 119861129461846) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564847) (lf 1062954526829281322) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 7748299120674179547148) (lf 7181262891) (lf 7181262891)) (node (lf 3522871) (lf 9002956965054864048184) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 127550328799302) (lf 1409359877)) (node (lf 127005875298439) (lf 8043744292016778559552) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396644407632502259728) (lf 1098986069003329604) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104664461493) (lf 828743699994705940) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1206980094371930122) (lf 9298059812248247402512) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 837769598330101906) (lf 990866691188293640) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1810525) (lf 129756869156972) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 8560118003799113007142) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98966516703378) (lf 102266661453876) (lf 98966516703378) (lf 98966516703378)) (node (lf 532537) (lf 990896931314827284) (lf 532537) (lf 532537)) (node (lf 860261) (lf 9002839845076273135624) (lf 860261) (lf 860261)) (node (lf 3440913) (lf 1098976173398556722) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 109962840309806) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953220) (lf 990896933328093234) (lf 125357748953220) (lf 125357748953220)) (node (lf 1639378441600868458) (lf 801717704855011340) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293509) (lf 990899676335603772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8707809069770579001418) (lf 1105927)) (node (lf 15772115115) (lf 123159664394326) (lf 15772115115) (lf 15772115115)) (node (lf 6241804309) (lf 134153237332038) (lf 6241804309) (lf 6241804309)) (node (lf 16577781975) (lf 1062930883168141332) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 117658213859356) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 860288693293219852) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553499295962) (lf 1099005865245966440) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 6789203553321033809962) (lf 2056439) (lf 2056439))) (node (node (lf 963870385950048390) (lf 105565599039546) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 882796792805621798) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274535) (lf 74772159971336) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 882806686732550200) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 8855301945472603127860) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535120437257) (lf 118760075100216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194319) (lf 7453367388276404027404) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 129749620490300) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4899086345) (lf 6862891436130552741904) (lf 134154915053648) (lf 4899086345)) (node (lf 11745419407) (lf 107764958093380) (lf 11745419407) (lf 11745419407)) (node (lf 999917878962176150) (lf 14496292944) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8255135803) (lf 8117477200926966628372) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956877) (lf 7084369465202851627036) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 1004423672578670604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450695248) (lf 7231790284410349322248) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056865) (lf 9002893906963499352106) (lf 1056865) (lf 1056865))) (node (node (lf 6107389979) (lf 1638472) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 860288695306485802) (lf 68723839311925) (lf 68723839311925)) (node (lf 132506789388489) (lf 8707809033486695284744) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195179) (lf 909828285167910968) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 9298167918430513791028) (lf 1318945) (lf 1318945)) (node (lf 1486237360290619402) (lf 120959097602108) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194349) (lf 1098955282677628940) (lf 16175194349) (lf 16175194349)) (node (lf 3424599) (lf 118760409710660) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 1098997069488488516) (lf 155655)) (node (lf 19596607492) (lf 138550948364346) (lf 19596607492) (lf 19596607492)) (node (lf 1071978770998050958) (lf 118760410701892) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 8117333085738890510356) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 7896017190651223769104) (lf 1099008065946943596) (lf 11476770955)) (node (lf 63225878437907) (lf 882780300131205128) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 1062964973599031378) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419772) (lf 8707908119275567382548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 138548935098396) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 122605479182356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1594336947366314084) (lf 8560090965708674318344) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3318163) (lf 118759201669170) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569877) (lf 138553095848026) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 105015306321970) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1098997068683182136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3441009) (lf 1044950569250865222) (lf 106501)) (node (lf 126456052375686) (lf 117661166649416) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107619411) (lf 6375997510) (lf 6107619411) (lf 6107619411)) (node (lf 134706416615604) (lf 972878684514353172) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731940491) (lf 123154966773776) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322962) (lf 1062954524547579912) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389369947) (lf 134154915053663) (lf 8389369947) (lf 8389369947)) (node (lf 1056891) (lf 91264834306086) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 113261777895476) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 1044916484390510612) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852564549) (lf 74772159889416) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1098997068280528946) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084556) (lf 7084369478396991160372) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512367419398) (lf 1062954527366152242) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16175177963) (lf 7453313345080875483148) (lf 16175177963) (lf 16175177963)) (node (lf 3227975) (lf 5369282620) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 8707854105766852788298) (lf 4764803079)) (node (lf 15906201741) (lf 131956025983066) (lf 15906201741) (lf 15906201741)) (node (lf 7852499013) (lf 1004418179181199434) (lf 7852499013) (lf 7852499013)) (node (lf 7986913385) (lf 882786896194338836) (lf 7986913385) (lf 7986913385))) (node (node (lf 13892706443) (lf 7084333436405832597532) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864341) (lf 882782499154460684) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297944732) (lf 1099008066416705644) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023663) (lf 7453313361573549899818) (lf 2023663) (lf 2023663))) (node (node (lf 3825377289) (lf 119859250413626) (lf 3825377289) (lf 3825377289)) (node (lf 855786745484361882) (lf 105014501179430) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577798375) (lf 1098953083654291464) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 972885284000137272) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 8855337974269622157364) (lf 1564833) (lf 1564833)) (node (lf 128107668906181) (lf 1062954527768805432) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 9002893890470824935436) (lf 16040911055) (lf 16040911055)) (node (lf 3244369) (lf 1044950569250865212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79174032212100) (lf 98965710602256) (lf 1062977062656868432) (lf 79174032212100)) (node (lf 131403384971431) (lf 127556167467103) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509769) (lf 127550328799295) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980598971) (lf 118757188567060) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805715081) (lf 8043618171436002656284) (lf 10805715081) (lf 10805715081)) (node (lf 31339772796967) (lf 1062926485121916940) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 7748299118475156291592) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657838145) (lf 7748542331546732412970) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550643867) (lf 131954818023496) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696767540) (lf 1004410480452206634) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 128108541542600) (lf 1062968268442927112) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359023) (lf 8560199078488010473528) (lf 3359023) (lf 3359023))) (node (node (lf 6509830173) (lf 8043645207327418089526) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 129755190755388) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 1044953870201847820) (lf 17248952557) (lf 17248952557)) (node (lf 3391835) (lf 972888583340376132) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 9003056050843736145988) (lf 1138821)) (node (lf 30239724199943) (lf 9298059838636526469184) (lf 30239724199943) (lf 30239724199943)) (node (lf 62128917192783) (lf 990899676537126980) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566579) (lf 801722101559345172) (lf 8389566579) (lf 8389566579))) (node (node (lf 11476885643) (lf 102264245534736) (lf 9003074085033454960744) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 909832137216704520) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 120410684874907) (lf 1098993765584724050) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 765703200144965670) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3557007381) (lf 9298167905236374257692) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 81370236452884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 828737102924939272) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 972885283597484082) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 7084360467899201519662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526433) (lf 1004410480989077554) (lf 12953526433) (lf 12953526433)) (node (lf 16846250155) (lf 7231871351402665394188) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 8707908139066776682552) (lf 3473729) (lf 3473729)))) (node (node (node (lf 565253) (lf 3539313) (lf 1062970465587003462) (lf 565253)) (node (lf 1342104577880973322) (lf 138551887888456) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120410953375891) (lf 14967046214) (lf 120410953375891) (lf 120410953375891)) (node (lf 974963) (lf 9002839851673342902292) (lf 974963) (lf 974963))) (node (node (lf 10537279629) (lf 95667980976156) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 1098953083654496264) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321693) (lf 1062970465587028060) (lf 6510321693) (lf 6510321693)) (node (lf 1007711) (lf 9002893904764476096550) (lf 1007711) (lf 1007711))) (node (node (lf 712727) (lf 138550545711156) (lf 712727) (lf 712727)) (node (lf 1531963) (lf 1062972117538930708) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 1062924286098374664) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 909828284765143096) (lf 3522841) (lf 3522841))) (node (node (lf 270359) (lf 7084387492795500675124) (lf 270359) (lf 270359)) (node (lf 1646665) (lf 105015708975160) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 8707691942095406694412) (lf 16980484325) (lf 16980484325)) (node (lf 3539273) (lf 111056043720764) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 118761349333072) (lf 10134560903)) (node (lf 25841409253391) (lf 138554572243056) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155066948) (lf 1044946177043005514) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 1693423836555280488) (lf 8560172037099036901396) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 7600842263877932630150) (lf 7379508363183486566428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852171285) (lf 76972189941772) (lf 7852171285) (lf 7852171285)) (node (lf 778331) (lf 7231754255613330292744) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 882798990016872490) (lf 1958079) (lf 1958079))) (node (node (lf 1261038684136980488) (lf 109964048269376) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 9224227823600260169882) (lf 1004423674323501094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108016365787996326) (lf 118756383260680) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3260709) (lf 9002893914660080746552) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 119858847760436) (lf 1564827) (lf 1564827)) (node (lf 127557845983428) (lf 107758515421244) (lf 127557845983428) (lf 127557845983428)) (node (lf 1974385) (lf 1098955282677547020) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 134154915053628) (lf 3195219) (lf 3195219)))) (node (node (node (lf 109960827576454) (lf 109960827043856) (lf 1044953874899468370) (lf 109960827576454)) (node (lf 1433745) (lf 630578720997998600) (lf 1433745) (lf 1433745)) (node (lf 14564376776) (lf 129749620613200) (lf 14564376776) (lf 14564376776)) (node (lf 16846250171) (lf 1098959680724140052) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 860280997248581652) (lf 30239992635415) (lf 30239992635415)) (node (lf 141302345441441) (lf 8707529810309797806088) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248952545) (lf 1098971775352045610) (lf 17248952545) (lf 17248952545))) (node (node (lf 12550627467) (lf 1785946) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 93464864358442) (lf 1564735) (lf 1564735)) (node (lf 7449976939) (lf 8707908112678497615880) (lf 7449976939) (lf 7449976939)) (node (lf 3227955) (lf 990893079265935416) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 123157516910646) (lf 4362346513) (lf 4362346513)) (node (lf 128656686538890) (lf 107764957888580) (lf 128656686538890) (lf 128656686538890)) (node (lf 7852679251) (lf 8707908114877520871436) (lf 7852679251) (lf 7852679251)) (node (lf 3342685) (lf 118760409792580) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1098989367538040902) (lf 1204363)) (node (lf 1324114369164140550) (lf 123158187999296) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 53331750363153) (lf 1062957277017636932) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566517) (lf 8707664924895688933396) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 8265006115321614434320) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 122604673957896) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191345281055680184474) (lf 122610312216668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 828753595599355942) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516339626131) (lf 1425454) (lf 99516339626131) (lf 99516339626131)) (node (lf 466999) (lf 1004418175557320724) (lf 466999) (lf 466999)) (node (lf 1876069) (lf 972878683709046792) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 118759201833010) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 7084369475098456277038) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221259681832964) (lf 97862910869554) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 68727060930667) (lf 6789167508031340363788) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 909834881834975292) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 990902974870585418) (lf 10000375941)) (node (lf 12550791339) (lf 123159127523406) (lf 12550791339) (lf 12550791339)) (node (lf 133055538421906) (lf 127550328922182) (lf 133055538421906) (lf 133055538421906)) (node (lf 7986896951) (lf 945837291111677972) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 105563585773596) (lf 1140973579) (lf 1140973579)) (node (lf 3557187605) (lf 1004384090159480844) (lf 3557187605) (lf 3557187605)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 1098969576328790054) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 1490998) (lf 14429642899) (lf 14429642899)) (node (lf 67624059232299) (lf 860280998456541222) (lf 67624059232299) (lf 67624059232299)) (node (lf 16443547845) (lf 7748515291257270468616) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 990893079265771576) (lf 3391773) (lf 3391773))) (node (node (lf 516123) (lf 9297996781644673400884) (lf 516123) (lf 516123)) (node (lf 57729796874311) (lf 909832140437930040) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210991) (lf 118756651532300) (lf 7584210991) (lf 7584210991)) (node (lf 3293515) (lf 115454224498748) (lf 3293515) (lf 3293515)))) (node (node (node (lf 747680011046158471) (lf 3539327) (lf 1098993765584617552) (lf 747680011046158471)) (node (lf 11142328850567594819598) (lf 9298140915524447191126) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 1098989372571549770) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693423836420964408) (lf 1044916484390305812) (lf 1693423836420964408) (lf 1693423836420964408))) (node (node (lf 10035389073414974177288) (lf 8264952078723155656732) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 118756651819020) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 9002641686692668473352) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 1044928579018129450) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 119859653066816) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 1062972118746890278) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584161893) (lf 1098953083654373384) (lf 7584161893) (lf 7584161893)) (node (lf 3211559) (lf 990893079265853496) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 9298122882434240004148) (lf 1826967) (lf 1826967)) (node (lf 127557845983368) (lf 6375997500) (lf 127557845983368) (lf 127557845983368)) (node (lf 13577380161132323242088) (lf 118756651696140) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3391829) (lf 1062977062656868412) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1812045835) (lf 119856431841296) (lf 9003002015344788996178) (lf 1812045835)) (node (lf 1974417) (lf 1004384089891045384) (lf 1974417) (lf 1974417)) (node (lf 51133398278219) (lf 118761350226002) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019261) (lf 9002956945263654748180) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10134659219) (lf 7600959364060951412764) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 828743699524943892) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 6789167505832317108232) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 9003056036550084984874) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 117661569302606) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 990896932791222314) (lf 516143) (lf 516143)) (node (lf 7449960523) (lf 666609714691473420) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 972892980581646392) (lf 3424565) (lf 3424565))) (node (node (lf 12953329821) (lf 8265006138411358617658) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139655) (lf 909834883244310596) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 7231871355800711905300) (lf 7718199347) (lf 7718199347)) (node (lf 3440993) (lf 1098986069003206724) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 990910678431400004) (lf 90117)) (node (lf 1008911880453062800) (lf 119859250413626) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 122059683872910) (lf 945863686705791044) (lf 122059683872910) (lf 122059683872910)) (node (lf 16577880275) (lf 765693304540315668) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 7084360451406527102992) (lf 1098999269853921372) (lf 5033517067)) (node (lf 32439284424723) (lf 105012487749640) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 1004423677276291154) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 8560280123490093989908) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 119857237147676) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 882786897200971796) (lf 135802102669463) (lf 135802102669463)) (node (lf 876647) (lf 6789203534629336137736) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619))) (node (node (lf 33537319477261) (lf 123159664394326) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581121) (lf 1062972119015325738) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 972858892767887372) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 990910677626093624) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73733) (lf 3342701) (lf 129749620490310) (lf 73733)) (node (lf 100067236438150) (lf 8855446067257749012544) (lf 100067236438150) (lf 100067236438150)) (node (lf 12396716465226540187664) (lf 1099000917779185732) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 138554908754148) (lf 7453313349478921994260) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1206980094170578948) (lf 113259361976336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1089973376620331187) (lf 1004423672310235144) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 6510321755) (lf 129756868477023) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606910172) (lf 8707691956389057855526) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966046916740) (lf 105565196386356) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719541) (lf 990873288258060308) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852630117) (lf 882780298319200264) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8117513246216660074546) (lf 3457297) (lf 3457297))) (node (node (lf 720662262378037388) (lf 113261375242286) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357748953220) (lf 1004423675128807474) (lf 125357748953220) (lf 125357748953220)) (node (lf 1639378441399517284) (lf 828739301277106188) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342661) (lf 1044942872669356092) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1044953874362597450) (lf 1006706695)) (node (lf 1053944579064422538) (lf 131955757547606) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7852417093) (lf 134148203995206) (lf 7852417093) (lf 7852417093)) (node (lf 16577781943) (lf 1098959680723976212) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 123155772080156) (lf 9731956871) (lf 9731956871)) (node (lf 64325524332597) (lf 105012756185100) (lf 64325524332597) (lf 64325524332597)) (node (lf 123160135155868) (lf 1099005860212703327) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 828755793951522858) (lf 2056431) (lf 2056431))) (node (node (lf 1543675913) (lf 109963645616186) (lf 1543675913) (lf 1543675913)) (node (lf 138001260109995) (lf 1004410480183771174) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449927719) (lf 945830694041993224) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 7453367412465659838520) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 9298023803242437673012) (lf 1319067) (lf 1319067)) (node (lf 57729259970569) (lf 122610043519032) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194287) (lf 882782498147827724) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 134148203872316) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9740205138888510980100) (lf 7084252365015470014480) (lf 1044956066809086032) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 115461539487826) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 14967046224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 8707773011286746021908) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956873) (lf 7084387479601361141788) (lf 9731956873) (lf 9731956873)) (node (lf 134152566751380) (lf 1044940126306500620) (lf 134152566751380) (lf 134152566751380)) (node (lf 12986944728738600452128) (lf 666607516339306504) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056833) (lf 93463857643562) (lf 1056833) (lf 1056833))) (node (node (lf 85232590957988797898440714) (lf 113263120072776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 105014769451050) (lf 68723839311901) (lf 68723839311901)) (node (lf 1080992019110461640) (lf 9002956938666584981512) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244331) (lf 7748542339243313807416) (lf 3244331) (lf 3244331))) (node (node (lf 270365) (lf 7084387493895012302902) (lf 270365) (lf 270365)) (node (lf 1486246156383641610) (lf 122610311200828) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175194345) (lf 972892977628856332) (lf 16175194345) (lf 16175194345)) (node (lf 3473751) (lf 1044942872669372484) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 8560280149878373056580) (lf 155659)) (node (lf 160535408967684) (lf 9298167921729048674362) (lf 160535408967684) (lf 160535408967684)) (node (lf 53331750412361) (lf 118760409915460) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 8707628896098669903892) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 8264952072126085890064) (lf 8707908158857985982556) (lf 13624254603)) (node (lf 11289668611578937106450) (lf 1004410478170505224) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 121510733373595) (lf 1062964968028889170) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 9003056024455457079316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 8043708243428550230044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 909832138022010900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 9002812823478508863496) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 990889780730888242) (lf 3178761) (lf 3178761))) (node (node (lf 51131384569869) (lf 131956428636256) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 122607492366386) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 8560280143281303289912) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 1062964968028782662) (lf 4630618117)) (node (lf 1035927981531652230) (lf 119860189937736) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7718232147) (lf 14965932102) (lf 7718232147) (lf 7718232147)) (node (lf 1135041812513980596) (lf 8117396136133673811988) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 131951059927056) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 1062924286098661384) (lf 1482805) (lf 1482805)) (node (lf 6241869853) (lf 134155385634932) (lf 6241869853) (lf 6241869853)) (node (lf 1056887) (lf 1062940778772791334) (lf 1056887) (lf 1056887))) (node (node (lf 188435) (lf 117659824472116) (lf 188435) (lf 188435)) (node (lf 12416630964) (lf 1062930883168165908) (lf 12416630964) (lf 12416630964)) (node (lf 958565) (lf 118756383096840) (lf 958565) (lf 958565)) (node (lf 3408153) (lf 9003001997752602951730) (lf 3408153) (lf 3408153))) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106405347334) (lf 1062972119552196658) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16980484331) (lf 828739302619283468) (lf 16980484331) (lf 16980484331)) (node (lf 3260743) (lf 14496088124) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 9003002010946742485066) (lf 2617368583)) (node (lf 1941645) (lf 138553095848026) (lf 1941645) (lf 1941645)) (node (lf 6241689621) (lf 118760813355082) (lf 6241689621) (lf 6241689621)) (node (lf 7986815033) (lf 7748515297854340235284) (lf 7986815033) (lf 7986815033))) (node (node (lf 11745222791) (lf 6715425576528734748700) (lf 11745222791) (lf 11745222791)) (node (lf 4094074901) (lf 76972189859852) (lf 4094074901) (lf 4094074901)) (node (lf 138553499295900) (lf 5460866824533992112136) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023647) (lf 828755795293700138) (lf 2023647) (lf 2023647))) (node (node (lf 10330428900450144256008) (lf 123157785346106) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1126004372998078634) (lf 91265841102886) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257831) (lf 909801896888844296) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8117450199120411656248) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 9298059832039456702516) (lf 1826977) (lf 1826977)) (node (lf 119310502109321) (lf 1062972119954849848) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 76971183226892) (lf 16040911023) (lf 16040911023)) (node (lf 3293521) (lf 1098993765584617532) (lf 3293521) (lf 3293521)))) (node (node (node (lf 900799099506311300) (lf 100065222246416) (lf 1099005860212703312) (lf 900799099506311300)) (node (lf 131403384938639) (lf 129755190755423) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687688) (lf 127556167467088) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315739) (lf 990873288056635412) (lf 16846315739) (lf 16846315739))) (node (node (lf 720655664502898824) (lf 8264979100320919928860) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508531) (lf 1098983321835044876) (lf 65424767508531) (lf 65424767508531)) (node (lf 141302345474265) (lf 972858892499451912) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050865) (lf 118758664962090) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 138551887888456) (lf 14698127515) (lf 14698127515)) (node (lf 11658900736126696767516) (lf 105014769532970) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 131957033582792) (lf 1098997065461956616) (lf 131957033582792) (lf 131957033582792)) (node (lf 3506479) (lf 8707773031077955321912) (lf 3506479) (lf 3506479))) (node (node (lf 270353) (lf 9298023804341949300790) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 129749620613180) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 1062968268711362572) (lf 17248952553) (lf 17248952553)) (node (lf 3490139) (lf 8707773037675025088580) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 9003074065242245660740) (lf 1204357)) (node (lf 56628540203047) (lf 113262583201856) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 1004423676336767044) (lf 53331750412305) (lf 53331750412305)) (node (lf 958579) (lf 7231925398996240449556) (lf 958579) (lf 958579))) (node (node (lf 13624369291) (lf 8043618164838932889616) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 1004413776705437704) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180253) (lf 6789203551122010554406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 237589) (lf 98967723868206) (lf 237589) (lf 237589)) (node (lf 1515577) (lf 122605479264276) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 7453313342881852227592) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 8117450195821876772914) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736230924) (lf 98967723868206) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559289) (lf 105015306403890) (lf 17248559289) (lf 17248559289)) (node (lf 15772246187) (lf 747674509326467084) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 9003056044246666379320) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 1099005860212703302) (lf 9463472261)) (node (lf 1342130966965370923) (lf 8043708267617806041160) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 133055538446547) (lf 120952655151174) (lf 133055538446547) (lf 133055538446547)) (node (lf 974951) (lf 882786895388966932) (lf 974951) (lf 974951))) (node (node (lf 10537246853) (lf 98966515908636) (lf 10537246853) (lf 10537246853)) (node (lf 4094074931) (lf 1099000913752653832) (lf 4094074931) (lf 4094074931)) (node (lf 68725987057693) (lf 1062972122370768988) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 91264834388006) (lf 974943) (lf 974943))) (node (node (lf 3691175955) (lf 102266795671606) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 1098983322371915796) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 1098953083654209544) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 101160438956088) (lf 3244315) (lf 3244315))) (node (node (lf 270351) (lf 7379535397975390371892) (lf 270351) (lf 270351)) (node (lf 44535120453701) (lf 882810542673657912) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399416036) (lf 9002839847275296391180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162443) (lf 118760812396604) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 990907372917112912) (lf 11208302727)) (node (lf 61026049810471) (lf 9298122896727891165262) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531287651155066900) (lf 1044946171204460618) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 1693423836555280440) (lf 9002893894868871446548) (lf 1693423836555280440) (lf 1693423836555280440))) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 945860934504169484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 630578719991365640) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 93463186473002) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1261038684136964104) (lf 1572928) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 35738222026805) (lf 1044940128051331110) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 990866690986868744) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 909828284765225016) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 123157382692916) (lf 1826971) (lf 1826971)) (node (lf 118760746287240) (lf 122608700391484) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856946281) (lf 909804095912099852) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 1044956066809086012) (lf 3277139) (lf 3277139)))) (node (node (node (lf 109960827576452) (lf 1179664) (lf 1062968273408983122) (lf 109960827576452)) (node (lf 1974447) (lf 1004379691844468744) (lf 1974447) (lf 1974447)) (node (lf 123159866687688) (lf 134148203872319) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846119099) (lf 972892978165727252) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422773267) (lf 8265006121918684200988) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 1004396185324437524) (lf 65424633258023) (lf 65424633258023)) (node (lf 1153045214564942040) (lf 9002677715489687502856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952513) (lf 8560235099588448108586) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 1835104) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 945860936517435434) (lf 532543) (lf 532543)) (node (lf 8255283307) (lf 9003056017858387312648) (lf 8255283307) (lf 8255283307)) (node (lf 3277107) (lf 1044936275599687736) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 9298239977124063477814) (lf 6509830161) (lf 6509830161)) (node (lf 128657491845258) (lf 107758515437636) (lf 128657491845258) (lf 128657491845258)) (node (lf 7852679219) (lf 9003056020057410568204) (lf 7852679219) (lf 7852679219)) (node (lf 3318163) (lf 990899676335702084) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 115454224498758) (lf 80273610948740)) (node (lf 10847144912193109417990) (lf 131954281152576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62127843385361) (lf 1062957271447494724) (lf 62127843385361) (lf 62127843385361)) (node (lf 958517) (lf 9002812830075578630164) (lf 958517) (lf 958517))) (node (node (lf 15944059559947) (lf 9298023783451228373008) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 945830694914506760) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675162) (lf 127557845901416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 828753596270444582) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626117) (lf 113261375242286) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 118760074805268) (lf 4362543157) (lf 4362543157)) (node (lf 7315726437) (lf 8117396129536604045320) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 990889780731052082) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 9297978763947629002798) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 945860937054306354) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314408036) (lf 7231889365801174908940) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 107757508788284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 1044946171204337738) (lf 13221601413)) (node (lf 11745452171) (lf 131955220676686) (lf 11745452171) (lf 11745452171)) (node (lf 1089990970954113170) (lf 129755190755398) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986667575) (lf 118757188403220) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 109961632350236) (lf 3154255887) (lf 3154255887)) (node (lf 7852171315) (lf 860278797688422412) (lf 7852171315) (lf 7852171315)) (node (lf 123709890977949) (lf 1062977068226936936) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 9002956955159259398182) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 117659958689846) (lf 12282159239) (lf 12282159239)) (node (lf 67623924883483) (lf 860285396503117862) (lf 67623924883483) (lf 67623924883483)) (node (lf 1099008067021611204) (lf 972885280778911752) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3473693) (lf 1044936275599523896) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 7379562419573154644020) (lf 778267) (lf 778267)) (node (lf 44535120453641) (lf 105015709139000) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449731119) (lf 1044912086343712780) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 14496170044) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 120960775323728) (lf 1122313)) (node (lf 11745452199) (lf 8855446081551400173658) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415315) (lf 115461539381328) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1062930883168223252) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512728588) (lf 8855247889082935050268) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 134702591025301) (lf 122610043158540) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827031) (lf 6567707497755597504520) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 882798990822244394) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 123158187999296) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860085) (lf 1098983323579875366) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161865) (lf 972892977360420872) (lf 7584161865) (lf 7584161865)) (node (lf 3227943) (lf 1044936275599605816) (lf 3227943) (lf 3227943))) (node (node (lf 1564815) (lf 8265123228703135580212) (lf 1564815) (lf 1564815)) (node (lf 1044953874296242312) (lf 115461539381308) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13577380161132323242064) (lf 990868890010124300) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3539285) (lf 1099005860212703292) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 8707908153360427843666) (lf 2885787659)) (node (lf 131954281660560) (lf 860278797419986952) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694859) (lf 118761349439570) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558077) (lf 990910675210174484) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10403094675) (lf 8855337961075482624028) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 860288693830090772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564909216) (lf 765686707470549000) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 828760191998033970) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 119860592590926) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 1004423674591936554) (lf 1581247) (lf 1581247)) (node (lf 7449960491) (lf 7231790286609372577804) (lf 7449960491) (lf 7449960491)) (node (lf 3359031) (lf 8117513249515194957880) (lf 3359031) (lf 3359031))) (node (node (lf 15100813469) (lf 9298023806540972556346) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465358) (lf 1004413780731969604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 7748380189865518874644) (lf 16577896691) (lf 16577896691)) (node (lf 3473761) (lf 972892981386952772) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 1044953873959944260) (lf 155653)) (node (lf 19596214276) (lf 123157785346106) (lf 19596214276) (lf 19596214276)) (node (lf 1071978770998050958) (lf 945863680263340100) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 7231889370199221420052) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 7379508356586416799760) (lf 1062977069904658536) (lf 9597722763)) (node (lf 63225878470707) (lf 74773166522376) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 1044950575089516626) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 8707854076080038838292) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1004410478975811604) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 7231925392399170682888) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 882803388063383602) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 138552827412566) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862567481) (lf 1098983323848310826) (lf 70922862567481) (lf 70922862567481)) (node (lf 16846266603) (lf 8117234002149041668108) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 1044953873154637880) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 134148203872326) (lf 4630585349)) (node (lf 126456052433063) (lf 9298167925027583557696) (lf 126456052433063) (lf 126456052433063)) (node (lf 12396716473473078722576) (lf 111057050353734) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135041812513980596) (lf 828743700665794580) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094371930116) (lf 117657408552976) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1089971177462849682) (lf 1044940126038065160) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 68725987057755) (lf 129757339123820) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 882796790993616934) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810733704834072708) (lf 109963242962996) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1004423673115541524) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315693637) (lf 74771488800776) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 9002956961756329164850) (lf 3490065) (lf 3490065))) (node (node (lf 8117288054694580748428) (lf 123156980039726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302434948) (lf 1044940128856637490) (lf 15302434948) (lf 15302434948)) (node (lf 1639378441600868452) (lf 7231952416195958210572) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162439) (lf 1062957271447273532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1062968272872112202) (lf 1543577607)) (node (lf 1400973) (lf 138552827412566) (lf 1400973) (lf 1400973)) (node (lf 5570600981) (lf 111063492853834) (lf 5570600981) (lf 5570600981)) (node (lf 16577650871) (lf 882786895523250196) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 131951865233436) (lf 13892722831) (lf 13892722831)) (node (lf 3825639445) (lf 76972189777932) (lf 3825639445) (lf 3825639445)) (node (lf 1135030266232520860) (lf 1099008064269221996) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 7231952432688632627242) (lf 2056415) (lf 2056415))) (node (node (lf 3825393685) (lf 1523770) (lf 3825393685) (lf 3825393685)) (node (lf 138001260109979) (lf 105014501097510) (lf 138001260109979) (lf 138001260109979)) (node (lf 6912794663) (lf 118756383178760) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 882806687403638840) (lf 3473695) (lf 3473695))) (node (node (lf 1319063) (lf 109963242962996) (lf 1319063) (lf 1319063)) (node (lf 57729796874249) (lf 990896933730746424) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 7748515293456293724172) (lf 16040943823) (lf 16040943823)) (node (lf 3178833) (lf 118761349333052) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110510650499207) (lf 7379400270195359711248) (lf 1062970465587003472) (lf 110510650499207)) (node (lf 16040452239) (lf 14497079391) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568621101206) (lf 120952655151184) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980599019) (lf 9002920916466635718676) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940489) (lf 7379535384781250838556) (lf 9731940489) (lf 9731940489)) (node (lf 134152768102548) (lf 1044912086343999500) (lf 134152768102548) (lf 134152768102548)) (node (lf 12987084341976450695200) (lf 7453151213295266594824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 945849385739665450) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361555) (lf 117661166649416) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 882810541734133802) (lf 68723570810909) (lf 68723570810909)) (node (lf 131957033582820) (lf 990910674404868104) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260715) (lf 972888582535069752) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 102266795671606) (lf 2214830097) (lf 2214830097)) (node (lf 1486246157188947978) (lf 127556167467068) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 141303419347177) (lf 9002956940865608237068) (lf 141303419347177) (lf 141303419347177)) (node (lf 3490135) (lf 1098986069003124804) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1161938600137375748) (lf 3342691) (lf 9003002007648207601732) (lf 1161938600137375748)) (node (lf 160535408967684) (lf 109964048269376) (lf 160535408967684) (lf 160535408967684)) (node (lf 62127843434569) (lf 122610043617348) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 9002776801278559600660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 9297978747454954586128) (lf 9003056064037875679324) (lf 11476787339)) (node (lf 11289920815357227335731) (lf 105012487831560) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 138003542139035) (lf 1062972121699680338) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672121417788) (lf 9003074038853966594068) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1220629) (lf 8855364982673246896156) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1004413777510744084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 828737102253850632) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098976173398392882) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 882810542271004722) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 6567788564747913576460) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 8707854095871248138296) (lf 3408193) (lf 3408193)))) (node (node (node (lf 172037) (lf 3482023) (lf 127557845188678) (lf 172037)) (node (lf 1400875) (lf 123158724870216) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421138) (lf 115455096930374) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 138554908639412) (lf 8560117993903508357140) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 86321394720901) (lf 138548129792016) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825639475) (lf 1062972116733624328) (lf 3825639475) (lf 3825639475)) (node (lf 68725718605853) (lf 1044956066809110620) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 882796791798988838) (lf 1056863) (lf 1056863))) (node (node (lf 188423) (lf 123157382692916) (lf 188423) (lf 188423)) (node (lf 12886417590) (lf 1062954525352886292) (lf 12886417590) (lf 12886417590)) (node (lf 827461) (lf 990866690986704904) (lf 827461) (lf 827461)) (node (lf 3424537) (lf 882806686598266936) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489035404) (lf 8855256909476329340980) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504451858438) (lf 1098983324385181746) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16175177957) (lf 972878683977482252) (lf 16175177957) (lf 16175177957)) (node (lf 3293511) (lf 127550328717372) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 9003056054142271029322) (lf 4765048839)) (node (lf 15839084684) (lf 131956428636256) (lf 15839084684) (lf 15839084684)) (node (lf 7852498965) (lf 122610043666506) (lf 7852498965) (lf 7852498965)) (node (lf 8658002025) (lf 972885281584218132) (lf 8658002025) (lf 8658002025))) (node (node (lf 13892706439) (lf 6862999529118679597084) (lf 13892706439) (lf 13892706439)) (node (lf 7852236853) (lf 909832137485139980) (lf 7852236853) (lf 7852236853)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 972878685990748202) (lf 2023615) (lf 2023615))) (node (node (lf 1261038684136980500) (lf 131953878499386) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1126004372998078618) (lf 945860936248999974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 9002920909869565952008) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8560172056890246201400) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 113261777895476) (lf 1269911) (lf 1269911)) (node (lf 128106595131529) (lf 1098983324787834936) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040714415) (lf 945832893065248780) (lf 16040714415) (lf 16040714415)) (node (lf 3342673) (lf 120960775323708) (lf 3342673) (lf 3342673)))) (node (node (node (lf 900799099506311300) (lf 102264245534736) (lf 1099008059235991632) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 134153237332063) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159866687688) (lf 127550328922192) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315707) (lf 1044916484390387732) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 9297996768450533867548) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 860278798225293332) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709890961569) (lf 8117233999950018412552) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050849) (lf 990885382684540970) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627475) (lf 1687630) (lf 12550627475) (lf 12550627475)) (node (lf 11658900734477227950108) (lf 909832139498405930) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 131957033566408) (lf 8560280116893024223240) (lf 131957033566408) (lf 131957033566408)) (node (lf 3522863) (lf 945857082321141816) (lf 3522863) (lf 3522863))) (node (node (lf 532513) (lf 109963377180726) (lf 532513) (lf 532513)) (node (lf 128657491869899) (lf 129757338239036) (lf 128657491869899) (lf 128657491869899)) (node (lf 1153054011731837160) (lf 1098997065730392076) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3277149) (lf 9002920942854914785348) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 111056043720774) (lf 1138823)) (node (lf 1324087980348203014) (lf 117660629778496) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 62127843434513) (lf 1044942878508122180) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566579) (lf 801722102901522452) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624500363) (lf 9297996761853464100880) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 105012487913480) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407790235) (lf 120960776134748) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224719085) (lf 828753594928267302) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 434197) (lf 102266258800686) (lf 434197) (lf 434197)) (node (lf 4362543159) (lf 945860935041040404) (lf 4362543159) (lf 4362543159)) (node (lf 1990891) (lf 828737103596027912) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 9002893911361545863218) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 8264952088618760306734) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 909832140035276850) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 7748380185467472363532) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 9003074058645175894072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 1099008059235991622) (lf 10000343173)) (node (lf 1342130966160039946) (lf 117661569302606) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 119861130453138) (lf 122610311200838) (lf 119861130453138) (lf 119861130453138)) (node (lf 974935) (lf 81368558567444) (lf 974935) (lf 974935))) (node (node (lf 702640716170477700) (lf 100066027552796) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661834773) (lf 860268902083624972) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389369885) (lf 1098999268176199772) (lf 8389369885) (lf 8389369885)) (node (lf 115457138689183988937637950) (lf 118758396444710) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838921751) (lf 105565330604086) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487963) (lf 1098959680724262932) (lf 33539064487963) (lf 33539064487963)) (node (lf 16443613413) (lf 882780298453483528) (lf 16443613413) (lf 16443613413)) (node (lf 3277083) (lf 945857082320977976) (lf 3277083) (lf 3277083))) (node (node (lf 778273) (lf 102266661453876) (lf 778273) (lf 778273)) (node (lf 57729259987013) (lf 882806688410271800) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 882782497342455820) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 1044946171204288572) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 1044950569250865232) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 9298140911126400680014) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1531287651154952212) (lf 1062960575552520266) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 1693418338862825528) (lf 909808493555925012) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 44531361882121) (lf 7896017197248293535772) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740181) (lf 945832893937762316) (lf 101716973740181) (lf 101716973740181)) (node (lf 778319) (lf 972854494452875272) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 93463857561642) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 113262583201856) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 1044926379995160614) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584161895) (lf 1044909887320621064) (lf 7584161895) (lf 7584161895)) (node (lf 3326245) (lf 101160439038008) (lf 3326245) (lf 3326245))) (node (node (lf 1237135) (lf 131953475846196) (lf 1237135) (lf 1237135)) (node (lf 127556839309448) (lf 6375915580) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129722695761) (lf 972888579582279692) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 1062970465587003452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1138699) (lf 113259361976336) (lf 1098997070428012626) (lf 1138699)) (node (lf 1581201) (lf 860268901815189512) (lf 1581201) (lf 1581201)) (node (lf 15034163400) (lf 134153237332048) (lf 15034163400) (lf 15034163400)) (node (lf 9298289549712696230074) (lf 8117513229723985657876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570256915) (lf 9298023790048298139676) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855638) (lf 860285395295158292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1013431976714764448) (lf 6789149491433807593480) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248821441) (lf 8707809052178392956970) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 1966192) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 118760074985514) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 9003074032256896827400) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 1062950674377605176) (lf 3309875) (lf 3309875))) (node (node (lf 6510092321) (lf 7379562422871689527354) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173398212746) (lf 122608700407876) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986896947) (lf 6789149498030877360148) (lf 7986896947) (lf 7986896947)) (node (lf 3375457) (lf 1044942872669454404) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 14496170054) (lf 1089541)) (node (lf 100617059360903) (lf 138551351017536) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 1062972120760156228) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566517) (lf 828743699323617300) (lf 8389566517) (lf 8389566517))) (node (node (lf 9887580933094851559428) (lf 109960827043856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 1004418174752014344) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 127557845188703) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131228) (lf 972878685722312742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810733704834072708) (lf 138550143057966) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 118757188689940) (lf 4362543157) (lf 4362543157)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 1044932977064804402) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 9297996778346138517550) (lf 121506840682645) (lf 121506840682645)) (node (lf 15302459589) (lf 118760075051058) (lf 15302459589) (lf 15302459589)) (node (lf 13429788193594314408036) (lf 6789203536828359393292) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 945863679390810172) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 1098989367538090058) (lf 13221666949)) (node (lf 15772016811) (lf 138552290541646) (lf 15772016811) (lf 15772016811)) (node (lf 6241804357) (lf 129749620613190) (lf 6241804357) (lf 6241804357)) (node (lf 16577880279) (lf 990873288056471572) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 1277980) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412501) (lf 860280996711710732) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 1062977062656868447) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 990910676418134054) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 123157516910646) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 860288695038050342) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1062950674377441336) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 105565196386356) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 101161445752888) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 1062926485121630220) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 120952453726268) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1140924423) (lf 6641530507245635469328) (lf 127557845188688) (lf 1140924423)) (node (lf 11745452175) (lf 105012756471820) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748119) (lf 115455096930384) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615707) (lf 1098959680724058132) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728584) (lf 9297969746852769595420) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101167217918100) (lf 990896930777956364) (lf 101167217918100) (lf 101167217918100)) (node (lf 1827023) (lf 6789068426640514777096) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 972885283060613162) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 131954281152576) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 1099000915765919782) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282160193960349040712) (lf 8117513223126915891208) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 1062950674377523256) (lf 3309863) (lf 3309863))) (node (node (lf 1826959) (lf 9298140896832749518900) (lf 1826959) (lf 1826959)) (node (lf 58829174300683) (lf 14497079356) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323209296) (lf 1044912086343876620) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3359063) (lf 1099008059235991612) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5033271307) (lf 131951059927056) (lf 9003056058540317540434) (lf 5033271307)) (node (lf 1466419) (lf 860280996443275272) (lf 1466419) (lf 1466419)) (node (lf 67626072694811) (lf 122610043732050) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889492541) (lf 1044953870738718740) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013707411) (lf 9298059818845317169180) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 105013293056020) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 7231889363602151653384) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 828760193340211250) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 123159127523406) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 1044940128319766570) (lf 1564859) (lf 1564859)) (node (lf 8255266891) (lf 666609715362562060) (lf 8255266891) (lf 8255266891)) (node (lf 3424567) (lf 8560235107285029503032) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 109963645616186) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 107757508788287) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 8707610881700160389140) (lf 16846332147) (lf 16846332147)) (node (lf 3490145) (lf 8117513256112264724548) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 1062968272469459012) (lf 90119)) (node (lf 19596607540) (lf 131953878499386) (lf 19596607540) (lf 19596607540)) (node (lf 130856783569038) (lf 1004418178778546244) (lf 130856783569038) (lf 130856783569038)) (node (lf 16846315731) (lf 765693305882492948) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 98965710602256) (lf 1099005866923688040) (lf 10403029131)) (node (lf 63225610002451) (lf 882810539452432392) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733439131) (lf 1044950569250971730) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 9003001981259928535060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 131951865233436) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 81370236370964) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 801715505831755784) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 97861904072754) (lf 3293443) (lf 3293443))) (node (node (lf 51129237020685) (lf 123159932829786) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 860288695843356722) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726091) (lf 8559955859918876213260) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 1062968271664152632) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 118761349333062) (lf 1409392645)) (node (lf 126455515504774) (lf 113263120072776) (lf 126455515504774) (lf 126455515504774)) (node (lf 1728595) (lf 12818448454) (lf 1728595) (lf 1728595)) (node (lf 138554908754100) (lf 7748461254658811691028) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 86321394720907) (lf 119856431841296) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376486105234) (lf 1044909887320743944) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332555816989) (lf 134154915668084) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 909818389160493094) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 98966516703364) (lf 1474612) (lf 98966516703364) (lf 98966516703364)) (node (lf 105565532897460) (lf 1044940126843371540) (lf 105565532897460) (lf 105565532897460)) (node (lf 893029) (lf 909801896486076424) (lf 893029) (lf 893029)) (node (lf 3522833) (lf 990910677223440434) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084564) (lf 6863008549512073887796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504854519879) (lf 1044932977064927282) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 139104396091627) (lf 828739301948194828) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211591) (lf 1098986069003108412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3441021) (lf 1098997069891141706) (lf 2617319431)) (node (lf 1941675) (lf 123159932829786) (lf 1941675) (lf 1941675)) (node (lf 7852417045) (lf 111057050402890) (lf 7852417045) (lf 7852417045)) (node (lf 1112522164304265398) (lf 7453367392674450538516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222795) (lf 138548935098396) (lf 11745222795) (lf 11745222795)) (node (lf 7852204085) (lf 882810539720867852) (lf 7852204085) (lf 7852204085)) (node (lf 1135030266232520860) (lf 1099008059235991647) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 828755794622611498) (lf 2056383) (lf 2056383))) (node (node (lf 2214764553) (lf 113262180548666) (lf 2214764553) (lf 2214764553)) (node (lf 138001260044443) (lf 909832139229970470) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040927463) (lf 1044909887320539144) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 7748515317645549535288) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 8265042163909842763828) (lf 1319055) (lf 1319055)) (node (lf 12101532530700077006856) (lf 1044940129259290680) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943791) (lf 972885281047347212) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 990907372917112892) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110510650499205) (lf 9297861653864642740240) (lf 1098999263142838352) (lf 110510650499205)) (node (lf 96218744414351) (lf 120959097626716) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 122610311200848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 945837291111841812) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715085) (lf 102265050841116) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1062954524816015372) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 666607517010395144) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969217) (lf 909820588586516522) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 123158724870216) (lf 10537361547) (lf 10537361547)) (node (lf 11658630518499585720348) (lf 882798991828877354) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1080992019110461640) (lf 1044953869933412360) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309867) (lf 8117477220718175928376) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 9297996782744185028662) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694858) (lf 127550328922172) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175177961) (lf 990910674673303564) (lf 16175177961) (lf 16175177961)) (node (lf 3359067) (lf 909834882237677636) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 8707908145663846449220) (lf 1106053)) (node (lf 1368103) (lf 8043681241621995257920) (lf 1368103) (lf 1368103)) (node (lf 44535523123217) (lf 990899682979577924) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 6789203541226405904404) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 7084387473004291375120) (lf 9003074078436385194076) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 74773166604296) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003407855819) (lf 1098993770618060882) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 6789167522324991524902) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 172051) (lf 8043744272225569259548) (lf 172051) (lf 172051)) (node (lf 9076653869361651826838) (lf 105013293219860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 7231952413996934955016) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 882803388868755506) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280076) (lf 138554572243056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 882803389875388466) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 6789149493632830849036) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 9003002001051137835064) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 129756868476998) (lf 4630683653)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 14496292934) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 9731940485) (lf 8043708236831480463376) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579221) (lf 1098983321566609416) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389402717) (lf 1062970471157170268) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 7748515307749944885286) (lf 1007735) (lf 1007735))) (node (node (lf 450583) (lf 131953475846196) (lf 450583) (lf 450583)) (node (lf 12886417588) (lf 1062930883168428052) (lf 12886417588) (lf 12886417588)) (node (lf 15906709733) (lf 1044909887320457224) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 101159767867448) (lf 3490073) (lf 3490073))) (node (node (lf 270363) (lf 9297978767246163886132) (lf 270363) (lf 270363)) (node (lf 12027736550504854511622) (lf 1099000916571226162) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16980517101) (lf 8560117989505461846028) (lf 16980517101) (lf 16980517101)) (node (lf 3342663) (lf 134148203790396) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9003074068540780544074) (lf 9597689991)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (node (lf 7852302357) (lf 1004423676739420234) (lf 7852302357) (lf 7852302357)) (node (lf 7852597305) (lf 8117450179329202356244) (lf 7852597305) (lf 7852597305))) (node (node (lf 13892968591) (lf 7084360458003596869660) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 76971183169548) (lf 64325524299797) (lf 64325524299797)) (node (lf 794719) (lf 630578718649188360) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8560118005998136262698) (lf 1958111) (lf 1958111))) (node (node (lf 1261038683465875464) (lf 138550948364346) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1126004372998013082) (lf 118760074952742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781927) (lf 945830694042075144) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 8707746009480191049784) (lf 3227941) (lf 3227941))) (node (node (lf 1269903) (lf 117659824472116) (lf 1269903) (lf 1269903)) (node (lf 128107668906121) (lf 107764957872188) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855513644349823500462) (lf 118756651614220) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162451) (lf 127557845188668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 109960357789828) (lf 105562780467216) (lf 990910679370924114) (lf 109960357789828)) (node (lf 1581231) (lf 860264503768612872) (lf 1581231) (lf 1581231)) (node (lf 15034163414) (lf 129755190755408) (lf 15034163414) (lf 15034163414)) (node (lf 16846250203) (lf 1062930883168305172) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 7379562406379015110684) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 747678908379611156) (lf 65424767508519) (lf 65424767508519)) (node (lf 141302345474209) (lf 8559955857719852957704) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050817) (lf 1044928579018293290) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 1753174) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696718364) (lf 105014769614890) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1925227) (lf 9003001974662858768392) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 118759604486200) (lf 3162419) (lf 3162419))) (node (node (lf 794657) (lf 117659958689846) (lf 794657) (lf 794657)) (node (lf 119860593516682) (lf 134153237332028) (lf 119860593516682) (lf 119860593516682)) (node (lf 1990771) (lf 8707854071681992327180) (lf 1990771) (lf 1990771)) (node (lf 3293533) (lf 945863679390908484) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 945866977925742662) (lf 1204359)) (node (lf 1324114368627269638) (lf 119859653066816) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 62128917192777) (lf 1044942872669577284) (lf 62128917192777) (lf 62128917192777)) (node (lf 1024117) (lf 972875385979420692) (lf 1024117) (lf 1024117))) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 74773166686216) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675210) (lf 120960775348316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719069) (lf 7231952430489609371686) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3557007381) (lf 105564793733166) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 945837291984273428) (lf 4362543159) (lf 4362543159)) (node (lf 133056612319460) (lf 7748461248061741924360) (lf 133056612319460) (lf 133056612319460)) (node (lf 3195149) (lf 97861904154674) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230805) (lf 9297969756748374245422) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 105015306485810) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 9002758782482003574796) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 107756837699644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 118760812445770) (lf 13221568645)) (node (lf 1342130966965346314) (lf 119860592590926) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 133055269986450) (lf 127556167467078) (lf 133055269986450) (lf 133055269986450)) (node (lf 974903) (lf 81369229656084) (lf 974903) (lf 974903))) (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 666609717040283660) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441861148) (lf 1098999263142862940) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105595) (lf 118758396526630) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 1099000914557960212) (lf 67624059232307) (lf 67624059232307)) (node (lf 15906676933) (lf 882780299124572168) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 118759604322360) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 8264979113515059462196) (lf 221207) (lf 221207)) (node (lf 40136939708425) (lf 105015709057080) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211023) (lf 76971183144972) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 1098989367538040892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 1062964968028782672) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 8265123247394833252438) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1062972121162809418) (lf 1761367) (lf 1761367)) (node (lf 1693423836555182136) (lf 81369229738004) (lf 1693423836555182136) (lf 1693423836555182136))) (node (node (lf 10035172900632860393480) (lf 8043591149838238384156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025331) (lf 118760074739724) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843423) (lf 8117197971152999383048) (lf 1843423) (lf 1843423)) (node (lf 1056893) (lf 118758664798250) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 117660629778496) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311931) (lf 1062954526560845862) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243913) (lf 1062924286098538504) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162407) (lf 118759604404280) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 138550545711156) (lf 1564823) (lf 1564823)) (node (lf 1044953874296242312) (lf 12818448444) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 70926084153425) (lf 945832893065330700) (lf 70926084153425) (lf 70926084153425)) (node (lf 3375445) (lf 1098999263142838332) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006739467) (lf 117657408552976) (lf 8560280157574954451026) (lf 1006739467)) (node (lf 1974465) (lf 666607518017028104) (lf 1974465) (lf 1974465)) (node (lf 1794139) (lf 134148203995216) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8560235087493820203028) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 109961632350236) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1004400583371014164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9445746397716005191840) (lf 8560036922513145774088) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1157563658807279808) (lf 990910676686569514) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8043618171440365453450) (lf 2064508) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 122610043404330) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 6789068428839538032652) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 1098979471933440056) (lf 3326259) (lf 3326259))) (node (node (lf 10805813393) (lf 105565599039546) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 909834889686761540) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 747678906030800916) (lf 8255332403) (lf 8255332403)) (node (lf 3408225) (lf 1062957271447371844) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 872488965) (lf 3260781) (lf 120952453726278) (lf 872488965)) (node (lf 127005875364007) (lf 8043708263219759530048) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396716473473078771784) (lf 1098986074036666436) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104664576181) (lf 7231952420594004721684) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1206973497100812292) (lf 8265042144118633463824) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 122610043125768) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 127558315868264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 8117396146029278461990) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85771907383428) (lf 100067638165556) (lf 85771907383428) (lf 85771907383428)) (node (lf 466997) (lf 122610043224084) (lf 466997) (lf 466997)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1062947375842721842) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 9298023799943902789678) (lf 121506840682637) (lf 121506840682637)) (node (lf 13423386756) (lf 122610043469874) (lf 13423386756) (lf 13423386756)) (node (lf 1639371844329750628) (lf 7231925394598193938444) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260741) (lf 118760409694268) (lf 3260741) (lf 3260741)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 8560235117180634153034) (lf 882786900221427845)) (node (lf 12550758539) (lf 119861129461846) (lf 12550758539) (lf 12550758539)) (node (lf 7852499027) (lf 129757338239046) (lf 7852499027) (lf 7852499027)) (node (lf 16577880247) (lf 1044916484390223892) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 113260167282716) (lf 5301985295) (lf 5301985295)) (node (lf 4094107701) (lf 860285394758287372) (lf 4094107701) (lf 4094107701)) (node (lf 139103322218653) (lf 1099005860212703295) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 9003056034351061729318) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 138550679928886) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 882810541465698342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274567) (lf 9002893888271801679880) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 1098979471933276216) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 8265006135112823734324) (lf 778263) (lf 778263)) (node (lf 57729796874309) (lf 945860937456959544) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194343) (lf 882782497476739084) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 127550328799292) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1140924421) (lf 6715317483540607893520) (lf 129756868477008) (lf 1140924421)) (node (lf 16040452267) (lf 105013293342740) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101266) (lf 122609640030288) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8389615675) (lf 909808493958610964) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512712200) (lf 6863008536317934354460) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 134152768102578) (lf 990868890211549196) (lf 134152768102578) (lf 134152768102578)) (node (lf 1843297) (lf 666607515668217864) (lf 1843297) (lf 1843297)) (node (lf 1056881) (lf 8560172049193664806954) (lf 1056881) (lf 1056881))) (node (node (lf 3959644171) (lf 138551351017536) (lf 3959644171) (lf 3959644171)) (node (lf 35738221977629) (lf 860285396771553322) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789404873) (lf 8560235080896750436360) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162411) (lf 1098979471933358136) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 8855446060660679245876) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246157188972619) (lf 14967046204) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507192107241) (lf 1062926485121794060) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408215) (lf 107757508804676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2885804043) (lf 138548129792016) (lf 1044956074325377116) (lf 2885804043)) (node (lf 63225610018867) (lf 860285394489851912) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 990907379560972370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366109) (lf 1062968269248233492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 113260167282716) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 122605479100436) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 765686708812726280) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 972878686527619122) (lf 3219847) (lf 3219847))) (node (node (lf 51129237069837) (lf 131955220676686) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564855) (lf 1044928579018416170) (lf 1564855) (lf 1564855)) (node (lf 8255266859) (lf 666609716033650700) (lf 8255266859) (lf 8255266859)) (node (lf 3506487) (lf 8707809059874974351416) (lf 3506487) (lf 3506487))) (node (node (lf 15100813457) (lf 9298059835337991585850) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 107764957970500) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 9002758786880050085908) (lf 16443662547) (lf 16443662547)) (node (lf 3514795) (lf 8560235113882099269700) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10da8edc4cf0dd213948b3838ca3b3164c28b434d86fa0d328ebc0ff0871475601a811f23a7005c03451d189b6135c23751cf80a608a28e6c4d909b610ca8e5c54f0a9a1b4a8e4c0ff086d471e334834ca2c31bac8b043958dde0e5240ac8150e231fcc38851c5806a01ba8e1c30f238304ec03750ed8a9608923b4d0ed0ed146fe05d8258869f0df41a751bd86fa19a41a751bb82d206a28dcc07b04613fae2bb85811fd546de2e585c70a2d46d603d823689f71bc427d51b3a36640141de8fe0a3670f0c1db902ca363439438a51af863e0c6419089a8a35b1b6434551ab86fa17f4300834aa353020c11b47a18fe61e826b7c5eb0bc61b4a6aecd5d089a11046b14d5d9aba111c6b751a78a1a143c33a4117822e06328d2c6c70d861b0410f831103aa09b28d1c37b0dea08041ca47638dea13e23adc6ef0d451c8e20e81f30dca133c2dc837901760cc43fa87fb109e20b43a08769109a1c8c41591a104b2036c06e85db0bba08b42a0804700f6007c2bb851b046e1d9c3b187f310661c1c403875b001a142410c81330c72070435a81550cb60d3a8d0c5b906f202ec12b519f8dba0e2a8cec4cf0dca107427346a7816202ac35380550035466e2928398a333035445451978a46008c89851958a461a042d151938a4e15dc03d913b046a4646872874aa3171bd48c5518f84da023c06783f0a31b020c11a476f907e1dba8c5c4d7040213ea8c4c0c501d5404e29585272025461e8c38ff70a5241b28c3c5230a4a3fe28c2c10908750bd61bb82f48e071c0c3cd516586e645928c1c0250731460604583eea2ff05ac0b383eea2fb1e2c8bdc84f0ed145e60e481db01d51ce64228738a2ef19943318516a2eb022c1f8517386f60e528b8c5310ac945be33384bd0d45102626e80cf081145b604583f2a2d712f43525169899e07d48b284e722cf1e4c3fec7ff0ff945960fa838ea2c70df433891618b7a1b4a8afc4d906fa19cc369515d807a0e828adc60b02120a920d6c5fb0c5106ae0d581c30359082e290820aa2b3151402683aca2af02442888243224305b400d481d84121c36031874d0e07210438646ff8a321bfc7c285331e9200c4381915704191c0e79b874f0e06207437f8f850a663d242988f890a5e3e1c28c86810b4644842ba8f64a2af1bfc7c28531225344a47c4515582f211dc33b84c8a2a71d4c384c7090f420e628a8c6690da5453e2ae85030b3d453630b859ca29716848a4d1190e9d1ca63ee884f0e51451e2ea8422a243113c22484431c523e0c7bc80ff2241451600f80d5013d450e3ce85d50e0620742cf51418f4a1e6289fc24b1b5944862878443224144f610488038e961bee37d88030a1144ee014820ca273175489bc5750b3d44d607e801aa267113c7145131859a083288ec5770b3d204634085a08dff3cdc408911d1f12146401882cd1e9214dc7c386ff040d2046408911aa25f0e642d1912d8f3a4466419881c90233d5c3a987090f42146437f8f870a6e3d241da83988dff3d5c28c86ff07723dba37fc74d0dfe20447ab853f2232157288ed11d0a723d24018911b8a3208223afd11b0ebd44ae3d087090ea6082288ec7530e121e8429c8f49006214641cc8539223a3d22894c2cd1e6d449e322813f06194476298911d1f0944963a58208a2473d5c1d98f6ea2433de488fc483087144761df8f6e8f671ecc88dc83f0f3144662ea8f6ea22f096c1135115802a004403651138f6620fc3a551118342047a887c50f074917962f285df0da5443629582d10419442e322813f08c5442601d83a0a20f061c05251058cae440e39787ff10750bde1e78070824f0ddc097863705ee195c3bd884f10690486333849a80e7049c009812080e301cc0078070a203135c27d50ff8a9643f617f85a580ae08a22d0c5a509fe168208ed09b023943ee2ba85a2a1f3164c04a83f0a1ef0f241d150f58ce20d2a879c5170b9e17f436950e78a06157284dc0fb01f2077a3abd0e70ead10262e684088d4f06540cd80ab03be03e484d46a58d4a1adc353509b816a006c0ca819b213542de16c90b6a1e3000c86e440589ba10123d6c7f30f5943be35a85dd109a43b64278826a1d720fc3d947a58df61e92874c0fd0245439e41f880ea1cb20fc3af4125803204923dac7a70f69436e2bb90da8fa715dc11a47058e0a1f4a871c00121c314fc1d550df8dfe20423b9c7050ee51e9e37f87a6a1bb15d41f150db9032168a86cc7b90ecd435e2d190d58f6620fc40c50d38db217723acc8410eb1434629c83a4a19f03f409247b98e121ee23b0c75910821d82866c83f0ead1dc63b890cb90661d8a864c0ff0249431e3fd90c5905a1c8a861c139027a006a860c13b026e006a85fc66702d6126a1c6c373071942f6046825d048542ee16a862d81fa0a92313c62d0a1e189a85ccf49087a3de285bc0fd216b180415250b3838a07340d450b182ce05ac1f950af8d7e1af40cb819d03bd42b60e381cf035142ae224843d1f01429e1da83c31a89429685390ab2149427684e82bf055a3c1a855c2c7055a3c32854c6bf0d6e08fc1a750a7857e429a852d0a5214f0b341598f02a14b3bec15d8f3ea1473cec2ea8f3ca14328b420e889ca13f105c2068a38a13b3bf41598f32a137015c0ef509980760e9284bc03902494256011802d0052332a849c1f50715) (ReplayFast.packedGroup 6 0xf5295ec23923794aee0b2816700354ae609781508f6305ac0d447278e4e1ec295bc5ff239143160ef830504d91d0e8628742a56b05a48de52b3a42e054a958c5390c514abe35c86c10d454ab638e8822a5571994954c24304994a9e37686690d454a9636e8357248d4a8e31e86d2a54316ec1fd529f8cda0d34302c6050da54a762dd8256a53707e48dd5299a1be1d3294bc7930ffa13a294ac7b90e894a4e01580a2a5231644121528f8ce20d3a946c66709721a8a945c74b041949661b192588f7b1ef406d5289843a0c3c943c6c904d94a1637884f8a5071b741c6868d250320943c6527f80c20372919d2330bb549f6274921702a149ee86f881aa4f300ec1cf473f8dce1cfa93bc7550f4549d686384e8a4e708f42ca5271871648bc0a8526fa1820c3a936c5ad0a2d49ae05780a9003549a6265849ca47f16dc91f5267807202d2923c38d2482036a39fd247246e176a19fc73f109505860b08661067d49962a5926380a6089a930c5c30bd9497e2a58226a4bb14dc1ce525b8262054292cc6dd0719495e0b5849ca4ab111c7f75253839e03aa928c527249f487c926d1490b45492e089818ca493101c3648464a48f079c922c6e70719490e25d84f8a4831c943c95231897e48c291fc0bd07f548f62988568a47720ac2ee52398cce127291bc795106148d60ff84f8a46720bc274523183f613e2917c72f0f2548b68cf806ca45710a423f482f8ffa20ba8b0d16101b91ef63de871ea45309d4038520d8cba11fa8ffc8250fed47ee86380dca38707ec88051bf826205328cfc04f00a2077a8c6c52f0ac945a60e0880aa2c31c9c41851318b82101a886c52f23dd441e2e085eca12702f406e48598212182c153472386fa1c8a42bc51b07311a9e01c86a684d70e04135473789561cda42ac37f2385214e011881c90a339cc80444e58dc21392427c027220d049e18c8126908b0dcc8b4484386fa4832420c4d923fd20fe26891fa907319948b0483386f246fa3b1c4d70ec520b61b9919e8fff16048c647f3805a44323f5c52b22610e3e1b9838e84af0de412b44e7899e139a12cc37904b109561bc82548f2f0dcc849438b86e60e2a1c4c37307110e1e1b9838687f713541fd47418f2e1d023cac7970f291e063cb87808edb1e5c3b647318f2e1cc2393c7970e4d07063ff81c08e7b1ffc39e47c38ffe1f0a3c4c7ff0fd51c963ff87248e5f1ffc39747558f121d5238ec7890e391c4e3c487128eef1e243bb400d8fe600323f7c7f30fdd1f2e3f987ca8e371fcc38d482b905a20aa3e0c82d0f811de641c87788fc320e43f04825908a210a3f4c8450fd11f6642287d8900f213c4034733909e1cca3f3c84f0fcd1f7642787dc8f7b213c3de4783909e1e0a3bdc84f0ef51c1e41287068fdb20943f64787904a1e1a0b1c83302c51f2641987c88f6f20cc3db478590661e1238cc8330e311f1e42087c68df320fc37c47cf907e1f3a35ac8550d69213642c86b4901b214435a480b90ae1ad2404c8530d69201e42686b48a1320242844805900e14223a4c8050a111d1e40685088e8b202c28441c18e8e07023a1c74503811d063a481c08e6b1d0c0e047338e8207020b1c73302c51c1e39a8162801b1c1c00647018e02003237ec6fd00191be637c800ca44f148c8985225807a0e9219ec37506790cfe1ba833e89031344240447f89a211fa22cc4d308b10ff626a83fca447133c27244e1899e1382271c4cf09c542a60fa90a8a3f30df48fc412189b2048227dc4d709f50e561bd8394a38f0df48e3519d83e64672910c6e922c946a62c091a8a30b182c8c2521f8a4e44ea90ec03b221d43de29990f6a1eb0df487a50bf897a42fa136c38104d9125e26c849688071374201440189ba1002203c4dd080d0c2e1bf830a861f0dfc187431186fe0c421a8c37d06a10d2e1be834a86930df41a4446789b6119a232c4db08c9118e26d846286130dfc184430d86fe0c3222fc4db08bd118626d846089ef135c27b449f89b2127a24dc4d90935126626c8498893b136424e44f589ae13d2279c4d709e513e626b84f8a217136c885512786fe449a90dc03d21a148660a692178ff21cb641c872ca42b08a42a583d6a427121c0ef52118a621594907c5130c491f963ff87e48efb20e43be520d84720d2275dc169034537ee6fd8ebaa417068c0b584c0a41301540638226a40f14dc1d2426b8da609ac0ef52058cd2198c15440c78196031c00d50a9899e1ba42724eaf82e242a2739ce73088e110c7264e739ce6113c7fd4dfba40a37ec2278eaea40b111c2218df8a3b712c48ed520383ce0d54900c15903193ff62238ffc9fff113c2238ffea3ff05cc06081de8e6f056426991fb08521f9c3f4884f108a1cdc3ef818d036211628fec52f0ad11cfe3cb873ea3b707d48ed51fb82c21984214847ea3f319a41a544e9899e13a28fbc037074547d62a585688b7b16fc2de8516a3e71fe441bc839106d47c626781e90962139249ac321063224d28f6c0b10355335e8f68cd70312062c6654cd799da061466b51ef8a9615928f6ccdf199e061c69651eb80a647a601a8068a01b3a1c806844520f1479e35c86c10d39477630591dca3cb059c05581a2a3c71bac2d7869ea3c3136c32084649d7737fc75d84451d61477e59b8c93088a308a7e5ce431f9611147d351dd8212)) (q (ReplayFast.packedGroup 6 0x1e643d18755243e09fc1118225002a144429e82430df615dc5be4287986e0edc024803106fe0e049f48c51044a0df41c085110a7a0a1c5be93eb8112090a9f4c6d103b60dfc1c082250a22101c8ba53d980f6027a4f2d3d913ca4f9e9b18a8693cb27949b18aa893cb0a244f253e5a6c62a4289ed0df0ab927960189363227a2a343d283b50f320e623a4c28913ca1d243d3913d86fe0e04111822526c6010400a8511151a2a441f883b507ee4382144c03113ca15d4144827f227927961bf83810a7a14fc115805315190a26018820d0ea61e841cc83b505034d8c546427f86fa0dfc140827f13c90a1e2bb837d06fe020c1cc87990df61be4144828713c94f669ec8bf127c230ea9f1d12b07314f861e1803104121d4c3d0919aa7bf175451753dd877a4f6e3a987a123054f6629f83bd0092008c9ec82090e961d4c3a687a50e22437c87080630aba10545ff53d9a7ae0ef48c153d7804644aa9eac75504111ef629f83bd00921d2c3a9874d0f4a1c4486f90e100c615740f580bd0ba61ef29e9c37d07024f462c9809504852d4e192837f07022d4c2858224a79f4a642ae53cd8aee1bea9e5c37f06f624d29e4c58107c54f1e00983a4a78b003c1d24b5396a60c925abc74b0f4a43825a9c37f07020e940078222969300343a94b4586fe0e048764b3f8b0e45b259cc527041a452487d4aed80d629ee00a80b4864b0c941558b4914f62d1459f4a7b969229ec576803d240e2d5c9d58b530baa2ce49128519064a0aac9e1c59f2783208c9dfc755040d4ef63a587530e9e43ac38d911907c6027c20a859e968b14b4018820d0ea61e841cc83b316894eae2999224a6b701f45adc7530e36028a59ec53f074d29ee5a48b3d16b6113c59f8a7b0a6e2d5c59c935b27562d4c3a791190a562d3e2ea859e9577120c8b64a7b967a2d6c2278b3f26b61d4c3888b4f005a426459d8abb14f60e741d88b45169201249ddc0d500c54ee6041858107c92d3603e80a2967b4e940868325167a052453d8b4f26ca2cfc2228b4d27460b729adc32505564d6a9dbc3c90ad54ed61be83810b12481c0088242a76714e484c499986fe0e041bd831913314ec61e4839ca75f17fc31153ad88ce11c29d5c44f169e2cfc9d4c3c9274f14cc1ce53a586fe0dec19653a386fa0dfc9d0c1090c160aa29cfc5870b654e7629983c9221143de2999098968f00f487b4b398aee2d1c59c539b866625029ccd1190b394e5e9c98204a72b000c00282370ee20a429c9c7530e36027a9c8c48309914e3e41385dca71b1804151538b86aa26e29c4d2ad01454e1e03d80a2968f0df41c0856f0aea090c04a8b46a70b19dc315538386664e062bb91b4a6ff1c643a7537d8342425a9bdc69b0c4d4de62ff869b0c554dde0d1818526eb233c466835711b94dce1de853f00920eb29b8c53923ed4dbe01a936781fe048a9b2c53916770f2c8fb432586fe0c949b38b3b26ca247a9b3c37f06f64d9c192837f13554db61e6936c864b0dfc1bd832526dd4b0606992c0a6df0c6459e536d8a6647da9b5c5ff23ad4da61bf837b06494d9e156832516794d961be837f05464c3c3008aed05a22d6a9b1c37f07024d860298222a6bf16e42ed535d86ea197c40352478dce07c492346058c121812346c65f0d194d6e0168204a6b314e488453578b72106c2ee535583fe13ea950c0bf25414c460f980bd262213a29a9c1750ce6126a8ffc6db23fd4d4606080c300354906920838e8ec708043b1534f8c860c429a6c1ff22014b0e0f9841325854d2e098863508b14d2613e860f05c54d1e860801b052a0c3239dc82b0e75243620b840b121923ee20888faa67f0c6499f53458312062c6c15343827e119a9a0c6350ca54cfe097927ca67b05940d14103820e040c0ef533b806a047a93ec6e103de49f28d6c65d095246b299cc1ed06c21b7418d838aa66f0df40b481dea66b0334898533382d20d3a95cc06125714cc62e680cf080d4c2609a9308a65f0aac98790a4a65b00f4091532ba2fa095a994c169238d4c9e30086288adb07c48d086e722f61e2c1c7411782b612ac08b456b8ad6142c2b65325a18e036a95ec16925794c8e11c834e8eff04d431d81c10efe0bd23a1c74301b51cd639a93218e5a052a98fc5350c494c760238218a6370754188531980c20542397c72f0efd4c5e360863f0c8a472424d5315806a01aa989c13706114c461fd87c10ff54c3e07e82a0a61b04fc23251ffa44647fc345530b85ea1e0442653098c760bd2983c1350c7645a2982c2a706194c0e0b781dea60312740e78404a5ff1cb439a433f867e1a2a97ec1cf09394a561fe83fb0a7e4a541f252fb80560e6497cc09f25ef1c743d152f5846e011c3b3c00d0ecd4bce86f879aa5db06ac85681a925da03aa978c6c70d454bbe0fd9284a5db00d403292baa5d700d409152e98076481a973c67104820d3a94fc37d253d4b9601a919f00354b8e7e88e3b089e3e7a970c03525bf467c03452dda3fe488a96dc037073d4b66396878f071d4ace0f48113256647c296bc03525ab426c09152d382d612ec0d452d18a1a145431447bd8f7a0fea967ce6f20da113c2238ff720ae00ec90e839f259b11a421952cb8a6218a2964c261061d4b1e286916c831f0e340c792c58e7a1e4a961c0bd01b54b062e8827aa4631bb491852bf80b6) (q (ReplayFast.packedGroup 6 0x4b4462c5409970a2dcc5bc8b6d0bfe2aeca03c50d0c514e162d18677048a189c5c24b338a5a00c45789401191e2cb42b7850d0a2a08343a79119232a168c9c28b32a80b0acc1be93fca7ff1e5441e53fd866624823bbc2910eee1d1a9fbc6e327d7194c41e8795071d4a9613f837105e207043c9837d06f625044f3c6e3071d278e28685150c45237e1be837f06f6278c4f3836311bd232e1be837f06f6269c4d48355119532160f892a4981f44648ca4afba19a085a3a4d3a304fa2bec28c852d0a56149c6018c85183e306416c8601160211043a48c0e996b144c287856895db00cc5764c758026006405a4bbf876201c2587c36312812bee9e58b0f18ea2bec9d193a5088a2efa57dd3a3162a2bec65a8443166532d61be837f0c020b5c1514b0f98ea2c3c9d18c15158e300c5808cb5088e09f46428c1f05ae2ecc0a480e5150d32d69d18c0304fa0df41bf8447190a307c30082d705522ecc0098017196944461228b64996b05246048a87079e01aa63ad3a306fe42dc07e8c75158e300c01c8c1f087e44446074c7586fe42dc9d18c7515a6110c5754c7586fe03f485b93a318e9323e1be838127d531fe01c911098eb00e463a8039088611248888c7e98eb323c21e91111969316e2218bbe961f4e8c1be837f27ee00c458790b7261e0aac10587530f420e641df8c5b088631d2587d3f700624e8c1be837f27fa2c542218b330c020a8c155820b0ea61e841cc83bf161d4ff69fb93fd27fd2dbe1df8b6ea7ff00c410593a3088a1d4c3d08399077e316a9fed3f727460df41bf82ab05a20a8c3008445191d4fde13e837d06fe4fdc155930f190a0b4458053f7a746300c13e837d06fe4fdc98793fd19094fde1038ac707020dec3a690df27ee2a1c9ff85d101ca09ea9ffc27f0a820df41bf855d07624ffc60f86010552005ca01c03301ca01aa9fbcac727ee092c60c540186fa0e042c493eaa7ef09fc2a0874b219a011c10b8219004609f49fb83c517fd4ffe9d18c030c9e2ecc16a93fd888e2c029fdc38127f30dec13d53f78e9a437c3a9871100c6157405d81eb025e0c642ea863701b60bd43be8720a7eb0f0c1cc53f3878a14fc024855d00c610541d553f1a292167a9f3c04927cd4fb629f85d527d94fbe1e2914501aa001c03153ed8772157240ac063102a15729f3c3f907554f962bb857516fa4f4c62850f186664e523dac3f921e21ed48714acd957a4f4c56653e18a7e157293dc51b0a7e0ee42ea855d24f6167a9dfc7b507c54b061c0837b22f230de2f6827a984f0e041bd917904f52d4e2ff843696731a1459c4325876e0f04613427f864a2d1413f476980f601f45b293d317ed1d7e163820c850f1d7c1cc427f96a609fc140c5210a5a305213fcb53064a09fc143828126c630dc60a8aa5076e0124018837f0702088c11293e9002a144429e8ba506fa0e041218b7d041a2f943a5833321ca1e948d483ab18a20fdc1f842898a2216ca140c32516a609fc14382810ed200c410687530f420a2461dc3c323051f8e3e087e285134d8c307837f06f60cb4144476996a61da2593c2e518820b7a3b4c37f06f6193c1968bb285030c945a98b27064a2d4c13f828705024efc40b428196a630ec5f8853f0aba0c945a9827f05024b040868768a583307c2e8938d0d36303c9608b00a7b703dc37c538d8a6a188c28a85b2a58304341bf837b0882300c9d19153865a0b723b4cb53064a09fc143876900464f9a3b4cb53064a2fc429f8597041a1d2c3a987a50e221da49f34c3b864a2d4c13f8287187531061be837f133303f415447698dbe012403183ab075a07ac20a85b70ed22f141908998978b04c49a089e5a20605323b4d35f0ed220ca4d8c5350e931a6c311428184fe0a1c1408749186e31041bf837b0c9e0ca45db47499726454c1bf837b235e0ca45e34289955e193c54042818c1e09fc1438b9305120a044f2874926d22f1c4d8824716f926c64d88be48e9300c429a837f06f61d2434d83290c5246bc2ff8bc5087a2efa4f2c031050e30dc1e189e493630df41bf837b066626c418a89a685034e349608280a71b4d8c55252c1a2a62e4a61dc03113c92e4e1bf837b235e0ca45d947498a7e14d41de820d0e9a437c2ae85d10b66189628a8624850f0aac9c68287171a0acc5e7428785560a1c14482b3055a1d225b5c00f14ff005c0914749a6d22ec2144d38d175a14d431486270bfe1a6c5cd843d17410a1e155938d05760b1c9b48b8684ff09fc14382ab271a0a243a482bb17491d26155938d06fe0e0415d8a7e85130aec5c6428787020dec1438bf1182a14fc9b18a8700920ef4011820d0ea61d3438890df00c64b042ae428784fe2e4c2f9828727b630ec9f08c3b05121d249f2857727a62daa9edd153050f30dc65d9363154a0edc1438ae327b6487a5c9cb9327d22e925c9cb9327d30df41bf838127da088a8a9c031076a27968a9820c84ff0df41bf838104fe27945c993e927db005c154851304494fa61bf838104452e4e1bf8381171a29fe5c982230062014c53f93dda7ba08229c6c37d06fe0e0415182a10a26005c1154c8586fa0dfc60f938d17192c9e5938bf1077a4f9a593c3b507860a024f2c37d06fe30546608ba52746180415182d9190a1114593427f86fa0dfc1c089e5182a30dc65d9363154a0edc1438ae32306) (ReplayFast.packedGroup 6 0x146410487530f961d2c3d284470a1a00441f883f716f22cb406a9024965b143400883f107ee111c81283c5228d15f6286850b212237cc6b98b2d0af92c8603e809e8afb487c3a887870e964334078801d0afa3afc02387bd0df201ec03b8ef91642093c10b854520652c866618cbf0022090c1988fdb030a0d9c1b681ed0286052433e81c10f260e3a2bec00f044e093c12d91931df115e62bc8e891d1633bc6c38b21243e1d4c388871b1b0e15f473647bd81ea01e437c457d81aa45140038063077639622bcc57919e233cc6658b81243e1d3c88c8b9b0baa339a2bcc50f0a1a146428587bd0af2143428c857c974b13ac23a4b9b8c2e16822bec2090ea61c4438d857d27de397a595c4c102d6132a324c16b093d15f610487530e361d2c3d283f107ee2de432480070af91926104874b0f4a0fdc5bc87530e22395c1e293ba8afb451472b457980fa2e6c74685f104121d2c3b78ba50af215f42c08e0b0c92386415d80f705221be419880470486096c6fe46499d1a08243a590cd165e2cac13e8bad008e2d8c37c82e702660a9417283130c9a19249854bad9d1a37f43278e2f05f20aa411c822a974b08243a585f10df614fc72d4ba18dc645a25cdc57500fa08243a587530e9e43ac38d911907ca451405185a308ee12a40bc8677099239aa3dec5191b12362c2f8911b0e961d4c3a687a50e22437c6be853f27e61bec2ba87bc972f01f486e4b81859a337a5bec17909912de629f83bd00920eaa5b9c53f077a4f9a5b7c2f904512db6334869e96c7150498e4b5f859634ca599c2f905492cb61658fda96430b3471f4b158d821ae4587c6210d3d2c2e322934295eb01f42ba90d707c51e16106836d0f0a1d3a578c0290046334256ec23f02e20d22569c0f705660a4442b820c8a032b4c280820713d71d2c872876f13d52b4e14693950ee61d441024765805a0ccc07782370eca43943b9874b052214041064ab585b24c9a474cabf156a0aac15688e8957b14b40188208956b2ad456147598eb21d3255aca6b006214b4106874b21ca1dbc55a8acd21d6433413f8ac105d22b7414785070a0a17bc2fc821915a6001c55e4add84fe002c00480f704322b4c28185ff157b475c23b83e4956b09fc19989eb05d22b04535c2db26d1297e2ff8a5d8906475a4f5c28d0516141c0058236933f1ba4273494f8a5a00c410648e18a5617cc106828f10af1dbc3a545f5a4b21ccc3c5418f83ce063a240c74909022f3c56185f5048a2d8a2facafd089e2fbc2228bdb0bfe17d45f480310a5a2e2415c820d0e9e44643a987a10aee168c33b86230a622f9442b855b0b3d17d657e85f5088a112c2278bdb17c24de45f748c98d364c7a2fac37f06f6454a240c749039207442408ac7157e2ad40d180310a5a0acc077820d0e961d4c3a8874f0eaa1dbc3d087872232253c16e82e311920a442f785f515ce14d44d8862315ba19dc0c4836c8beb1dbc07782910bde141c8728a5d0bea2b3487d83990b3e19dc31185310ab62b8a464c0ef06fe0e041bd8333157a2b344cf844508962b4c56e85ff13622b9c87d83571192297c470499f86662b3455e80ef06fe0e041bd818906ba0d5456e90fb15ce1a6c4f5899f14bf0a14383c27f06fa0e04383494f84fe232c17488e9a6d22b02383c21304221d1c37c856f00ea090a240c74909021c1c3a48b8d05660df412293fd16c91c1e580802d171a0acc53082dd04963064293820d0e961d443a790e50ede446488885f58f0e0c4c077827f06e20ccc2bb88e905220a2c11982370cfa19e42fa82f104a60944040880b0382078c38348e981de09fc1b883330aee08cc11b829106d20db4145859d04a6094404085f50bee1b9c0c082f122d11206018852d16660aac16e82e3041a1d4c3a787a12232120457a8b5f088a112c5cd8ba10bfe23a4647862291d314c45d28399077e2e5a240c0310a5a0aac106874f22321d443c3874b0ede43943aa894f0902091457844818666120411982310a0e224e005829089030ccc1258b2d0aee120411b800b0515120613f821305e60bc412882530666297c1b88577046e1d1c04085f7090216741b4836d0dce079c8b44481866629ac1b386dd04fe084c17982f104a2094c19991a91616297c1be83710aee1a1433c82370e8e2c8440580810bf21e240e08b15090207c424188e90162224a535c37d06f62c3a383c3330f0e0d9c0f686dd071e1e4c3c581c1100e03cc040865d0e0d253e018852d055608343a791190ea21e1c3a5876f21ca183c189827f06fa03bc222844b16be0ccc14591a905220bcc28385ef046608dc128808114d631644a7867d02260d9c0f693ea94d72db4535862296db143429a8caf18aa2aec6444a6b86260aac33b836d03024a94533869b14d52d7e018852d055608343a791190ea61e84122844b088a14b45b98b790bfe2d7c31186770d362e042d1856f0aea2aec5b64b5f8a5a00c42988b7d16de0e62599cb3315ea113c5d6844508962e84165852d006208343a7911916be189c647c6770d362ea45c2c5770b452d7e5d68b9b0bfe2d7c5c28c8f175215bc286862b18b319dc2d14b33856650145998445089e112c5c2852d00623164a03820d0e9e44649c24b85a8022e145b98b7926f314d49bc5407998a32245c085ff280e323a9c2c57527093166a0493d3191e)))) (q (q (ReplayFast.packedGroup 6 0x17544024b0d88562ae464f8b0d1612317c29c8b04961b2c64579c5750aee2c348b28af298bf0ec4584910916092c662158ab9193e2c649d98b0498af136426e9180963314840188b1322860e62402c8052232453257bc4db09b217c42f98b19230a2bda624c7a522b130fe28d93cc98570534917838a983b062c0514bed869e4d0a5f1c2f904452f4e023885296130ed45844b8b8f461c749ec442b885645945c58bcb813209325c5ccbf08552d6616693788d970fe49934557a5ee028a23dd13907f220648758b96885710ac23d85570d9631242ba807d0052327c28d8b8b09ae13643a9874f0e362d625d5c03523a6048a5c5c6cb193e146c5c1c02904112d6688c80a30b4629fe0bc91468e8b150402382168d9700a464f86cb0e8a1e8a365ca7f155a315c3658c9f0a4244945ac807d0a421be40768123007a4fd460e4a7f98ae00d43658a7f193e00d403e806900de034c04f871d0f462e0c60e851f18552e0e1e58ca48d9701f46c38c8d193e0aac36582d5175600a49bc80f70e961d4c37c871b00822d64556803500d2034c04f4b59809230fa365c2ab1b0e323464f81d90d962f2c5e982d917da0c345d5852100524de407b85f915a61d2c37c83330ede01045c1828f05d22e2c5ac4bd39796327c3278cc88f6b0ee43da4557885611ec62f923b1b0e327c26b84d90a4200a42ab869b098a05e45f187a318562fec5c88bd300fa0acc051937f26f130ae1cc83b5077e30aa5f1c0290e8b14849ea45578052327c290923b0e8a308c89585568e8b00a464f852118be48ec5f185570f461d549bc82cd0e892f8e64f852118be48ec5fd8c0717c62e442fc82bb26f21d2c37d8581048e2da262fd23b193e437445782470a4200a462f874b0ea61e842ab8bfb1846301c5f18b690be2160437d4c5f805223262908208915f180416c88c88aaf0e642ab88ae963f18044644a7983ea1ba41c79167215122be6068cab088631f237ed2f7073111ee64f8b0d00fa2c2423d8b050a3e00ac1da83990f3243ac58983f9172e0f8c5988581048e2bca23dcc9f16260fe41dc8b1309ba289c23d8a7907962c7a23dc09903ba072c26e805b01aa03ac451442b885611ec5928b0d0dfa22ba519c53f161122be59b8b2508922c1237ecc9f163e1bf458c8479162622bc58484d909ba0ee41fc8a32915f2c4c04c81dd0396136426e83cb161229e407588ae8dfb01f426d84d9239a10d428780ed167629e45848b13003e0fe402486fd0f4e2de223dc47b0856361c8e88cab087e31f2624c4d709b611bc6264bf5882602f40f9927501b92f8e29f8bf49717096c1114aff806a290e029806e8f7303f4153474585762e2a23dc42b08f5155e26b84db076211ca23dccb91b0e320c23d923b0886304a23dcd871906327c36786bd09b613646598c670bda17545248429148510ae64f8aff2436312462f8c130056327c28f8d7d190601f436786bd09b611ec659842b0852155c2f68a428aaf1754633442b8aea147c26d84d9147e0f9421590eb0f721e6440c87450732155c2cf447b9afa320c30780990b2e4e145f184d709b6072c0e9847b0852290452286db0d0e21243fe91f1035224025f1c09909b6136451f8a4b0856072c0e984d903522f8c481835d06ca2b4c4e882d917454e162cb8d7d1906135c0e581d309b213740d485af277610a45238a3712064e1452453bb89ae136c26e8901148228d4521938583d216dc20886e5105e138a62fcc4900fa35f49c2851f005610f462f83bf07321e8c38e80a3272b135c26c84ab0962291a9c2cd7d0132135c0e581d309b2301c23c8a47096206a4481482f905e176a624cd7d1892313c21e8bfa95ff35f404c81cb03a62c9458681a5163211e49c2818b15fd4e1626c8902a6f3148489d53438c0203f416c82a6a65720dc4044c9fa3a2327a66dd3b309ae072c0e984d92436336a993c04d0a8a0eaa985c03b240e4a02979d10f23994a963db8b96a3e707bc370922323e6195a940c6c50d7a135c26c869f0981494e1fc8a38915f03541fc88aea47714dc9125193802610d28b2c4d909ba454e04a859307e9454630082a6a28f19dc262511ba7661a7a888c4d909ba0fbc1f680110a1a0e92344d2810d11437626d84d92309435e300862aa08f02fc94e4ebf8dd2459405f85bb2655396637385b703e210546fecdfd071d3866372841d233a382e41785dc9bfb48ec3c84df3a5021a2a6c3c4db09b233426bec5ff2399336e0d184c299a303fc21a4cbf89b21374657c58707d924363398175069d23ee26784af0c2e13948f9865291f3243447d88f8991f1bac8a84c89a5e6157262cc103086d31560e1925297df0aec1688cda97c301f42ba93bc97b71b242f64bad8b0e0fc25afc59307e52cb628d93ed0afb4a641044579807600dc01e801d0026004400785190a7214dc1cd85330af2111c2be8b2d1aea33645af921f0e9a437c6ac93ed1a912cb60078011002600742bc84470afa2cb4223851904121d2c3d287530e221d3486f8dd127e63782596c00f0022004c00e8579088e15f428c8b2d04121d4c388871b20da0f1406a8063000e044c02e809c965b003c0088013003a15e4223857d01e21464104874b0f4a2cb45d6853f077a01241d686f908ae01f42389046975b0074104874f2232406489c9024970303540524b2d803a) (q (ReplayFast.packedGroup 6 0xe408f54698c16145aa33c297061919662ff86288cab19643558654a8cb05ac21c546381a2077aa1fc465287e117a4e5c61b1395518630d89d6a8bf41747f883b520394b7608a8926a4e304c4938493b906e4d04329863712751a3696e868ca8bb04fc420545b9ee63d541da8f449a8f351c80883b91fc906460898190a8b312f492b545793ca194aa2ac9a50826268aa29c46909f5486690c84e2a8a30a4c893544f9dde0f0c76d544d827e0c42986c4df261904d609a845891b7044c08a88da8e6f044c39b4b0980924dcc5848062a89737743278de0a893334c6ee83c31b85511e14982e2a88b10a422c544389660d8c3cb40a5825e0c6488180a4a88311a497b543f827210e2a1ecd471ff150ee14991c6a8730a4c8e381cd062150de09782f4a86b1b9427454338dca13828d9c4b90939429e8d990a6a83f507c6ab52ffa5fe0532a18c10503bd440e8818150a85f1a143408f8ea85b14c42998d3ea85715141d7542982ea05b421c5427804644ac1de80490e1950960a891030ca5508e09f830e95f72bec3a55421802e01aa9ccd3990e9d507e7fb83b7204550760e28464a837071488054199e8a34541db8f54a82f079c1b1882ca82b040c21c46158c2a1bea5f7c02917de4f62889c02901422fbe9bf8208961f2fbc67982b91a1506be88983e4832306440d78192836300b410441538d861aec587414f82a606c40a7418d836e0632a09c321141926b6371927090fb0c7c18c89ac90eb21f443a9411882221ea938c1ed24e1503e42c8310a31f0144233435182ea0d42882c637220a463aa06c0470e051d5e3ab855ca14f359c8538d3aa81735246b983b51a7d058e0b18700a7eb262c9fa895ca813394469a8e8aa80f004400a806ea80b18dc0979168a803014c0288310a7fb1b840f784e88ec31d8410b50a98eba1eb48ac4797a152459c3cb53f58dd24a5c3cb40a58c6e195a050c0a500060282381c02500c61c0c8c153f382d20d32995d32b0cad20a641b8828a79b09a42e7477b8ef64f329f7c1f703454fb66448398a7cf03bc3ba53cd906a194a9e1c50f0a160be45b7801705514ef629393c295a717e45694c599afa31623b2c2b50ec91dfe269877ea25f149489748e98e9223a2988c0291659307603d8c1c91c30aec47048fb8dae23ea5c0c01f17012d3e28d8b4ea573104c988518f83d64ae27f1c381231d35062a38fe2992735046494c23820a308a5a1c1f316851c260168708991f0df464753bb8a364fb287dc52521f544e628d913889cb133c27253858a5a4e12578c03115e1490e0fd9242a4b3079c92c52d383f64b4a3cbc6e90f2d42fe26c90bea70b00c41cc53258a7e15047594c3b8a3e30ea986c96d082625ca3e9c07b0fa54c2e24183f2a607430c23252ed83ee4bb297bc64526194bce29883cf23e94a062a385490da5477e30082d70c51445e2a59116a39f14cc88442f58c6e0bd28e6c2391219464e25d92eea32305ac24d518583f613d28a1d143078a0ee46a15143a0520eec6af5125a24a0f041dd8fe0a24b35141d98d3a9fc7160c29785169c2f385c454840f1471385e20c840b114522ae70b8419082e22aa70bc8a90836293269ec2cb0566385a69ac449089e3a0a66dcd351a7a35041de8cda9a7b34d46498d37077234f269acd351a823f8c66d4d35992634d27f1cd41078a3f7a66dccdb1fe935061e08d409a8f351c1da83b320d5351e81983bf204935061e183b72041336e1e283bb1fc5324e6498d55076a3502649c3bf0766351a474c8e9158d308e0e981d1180f18141534bfb89ba03140ef4baf83da05325c8c4b11cf52da62c98095097a0fca5aec5c50a2d2d0e05d841d264a4672422c6e910890ff605e84150b6e0ff2559c6010c452ab6049848b07e52a7635d86c30d392a6626c9302952707e48b94a8b87f228ea539c4350a1e4f1a3bac5f3051d1dce26d84d923264bca384c2c504191426019912488f74ecc98543dd8fe646443ff410f87ba35f426b84db021e11142378c7c821f043c57943dd805a14840878b37191a136c26c84dd08f62d0c61182d1088e301c8c28435239a2e440768019002e144c2f7851507ea2fec1ee8a8b239e0b9c113828f0ee6142412d858116d111ee0168521021e043459b84db09b2113c1da91df16ba461421a91cd175e03b400b85130bde0ae423d828f05ce08a21eec521009208343a587a50df21bec1ee8b7888f71c243ba410f821e143c8e68539192614dc940410f966e043c59d8037240e42648888521189a2b6c631847b1949043e0868b3709b613648a190992222425454e8d7d086a004c903810f021a42545398a9315662ab454c852117c21fca54ed2f7153a111c66d8ab2a5ef043484a9111021f01242908115021e08343a586f923a2313403e8adaa28747448a14c93992632e42238c82992711342208c92a3e32de48a3c7ad0ea5450e8a18d7d1932113465551439932110463e512b80462322892c05316193326077828e991b14fc59b4c5fa7321e7259bd1d118611dde3bb86fb000a4a2a598c2d521d12c6616a80fd162700e40914b0d81ca01a2584c7130f5d2bce8e88c0c957347ac1ea48058856327c55c880515e62cc2582c2f905452bce2908af325d22c1457bc03127c52bce1d88b09160a28ce29b9108900b2c3464f852116262bcc5198b3715ee) (ReplayFast.packedGroup 6 0x9e447c55918642254a713ce1f1c62110c7135277929e49dc9c248f9ab2251ec05783a507aa23e2acdc2e52a7e0b7aaccc2e52b2f0be41715575aaf255d429585212121403e29085270a5a403aacac54d044d564e2a68263044d56462d881529f03564422784451f0156467a884471e8d563eac78ce119d2110c679558fab1e113c2228d62ab1f34fc2238d38ab1b119c237558b80725362ac4c7b307c5561e0ba91c6ab0b14bc2b35583929a0d54462555d85be555e188832ca97f047c1714e758da21b3ca3782e305ca50c4196829305f654e247cc2790496026436186bb1cea09d4122815301621a7c35191092aae531c250956519b652fcaae86e3145a23e44fe818f86aa063aa5fc475297d56064ad88c306aa252a73ac6bb01ce13e425c934d0496038405780a91ce955fe2e2916d29a939d636186bb0d3e187c73a86c908e255f68618466881b25d4206896ca89f3d1468a83c31ee548ce4a8896912c6259c37181f524653b7e72883c119dd33f676f8cfd1a020efc67f4edfa89e0f1476f557baaf634bc69183bf1a5155eeabd83c507863e6aabdcfa307823efaabcc0470e1955de28d8525200955d602385270e1b008c386820caae7401c844844320e555c6233956f8c1654429cbc07b272d55b6293820caad714b45f74fa59a623f647d28025187649dc1054eb38092011c75955698baa2a2aab3c6210a7552ee0f694baaacb1b0c35d869f02a65582ab1c6c30d761a8aab0c61f16b9557e3728e0aaabb286c50c84171419556e483840d11fd55663fa917b208d063e0ac818eaaaf1b0c35d890d2aab130c3515553823251e2aa8d45b077e0ee47a0548586325212aa7c1ed06425512a5dc1ef2975484e36886cf027e484c585554d9eaa2c2468a552d8dc654b41c7554b820610d2aa4c52717a5522e2ad85dca82b1b0c35d948a9ceb1b4436794149c9f39d42218e4eaa8f14845f754938d861b24a4955458dce0e3aaa1c52d15ed550637385daaa7f03f408f553d8a9a145a76fc3c11dbd48ce208923297231b94919482982262e422ecc8290bb154ee37385d8aa7305dc0ef5537838a075407548ebaa6e0d5c1b188eaaa6f282c1aa89108e5f1cbc0a555358a1e0a9aa99c2a905c554c62e595310c3e5462a98c6c30d761a7c0a9861f236d49a60b79268aa5f14d486b489b90c2226aa73c6d10d9e163412194e7011a077a8ffc617095e47fa99cc619267254b69ff8654a6832164585524b809a0862881c13122064d02447c4b52495218e086814c90c32184431835d111d1fde18f87f6aa57478428b55298c3e0b8a47ac35906b623d2a7ac6e329e9549e01980b4832704440c9486186ae0d8c4305525a7fe4d02a91c2cb1ce154860f681e310c5547e7b790610c9e4172a8ec5830b653bee70e82b91df5546e0fa84e8aa33160ca8bc5b10a2d5456a18801aaa271b0ca5e85af02a616f2a88c1090871543e25c869caa1b34841db8f50aa170c7c1908882aa130b1ca83cff9204a0edc6ac55059c2e2272a81c6c30d92529614994a506995076a0e9100a8570134a15406b806601aaa80c1c309f143ce2c690f2a9ff1b0c35d869e94f7003c53d54fd838a0c3aa64cd5129923dbaa7dcd191ede0eec7ab54f98232068aa7bc3b527c1360e0148d82a9eb1b5c51254f39eae3e141da8f48a9e30d644fa468d89661a32a77c29315b953b630f829705bd50c636886cf020250c2a75c23f012d53a6373838aa9cf0244a6554e588ea1bfaa71c031005a3932a70c8f313f20d7451254df86ae239aa6ec35514113c861598f20a9b73c1c15d8fc2a9b303fc08f54d786ae2392a6ac0c50805288e37086e31445534e0618058a9a3012442954cf80461c341024eb58092011c75a54cda99a3516a6783c507723512a67cd67077640b2a66cd51203a0ef482e54cb8b1a090a892d1251aa23fc41db901ca993052473454c78a6251daa62c31f1381530e061813b00b152ce28594b29e070ad478154c19e7e387415e8efaa97f417c80e8d511fe2149c1db8af6a97b187c8f148ed86a60d7c1b088eca977078c47954b9802a090aa1ecff120a210f482d419386be50f49628192a96f286c50c8411142552d62979476a96714342e754b18a4a1c0aa57c58b07e152b6043808503bd4c369868872a957003c00880d0a9530e8c66d54a78526471ca52c1cd0619528e09f94690621528600c811ea9370c64a4d549f8642521a229c42908a552760ad81c0a8db04c431a831f28d927964f28656a9371b5c0f181132933185ca425497822622caa4ac42f16154fce14d93f2a927187c306411786be045aa48c7c30f25523e07e937ca87b079c1af838a9a8f351ca1e548d885e1832a38c90d098520b60f38363105a4ffca38548b897e1a8aa44c5130a2a173a0c6c1e3031a0e2aa43c11303da0d8c25a882d031b1e3c3c9872d0e7a0632a42c12f0c6e515aa41c30d061604ec11347f78db6044425987f6a903451c9b948fb83de23eaa3fc11328ad51f60b4922385260d323fbc1e324461fe43fb872d0e7206360c6814c88a74d2c22987d90fbd20363f4880ca8f7151c2b254798da21b3c0cb811b26a2077aa3bc5470ac551d6011870d22552d762e48b5ca8e70a6c1a654718dae185c329546f8da21b3c84d811e98570c6c0f68c2aa8db045430d9456985704441af8c2aa8d7))) (q (ReplayFast.packedGroup 6 0x351423a52338c4215a284fd55f2869351691a92310d36257416f80352a7d31262ef94b492bb1a6c17242f58186019c17a895d02a60e924aec2f502a6257413c947b07a12576025959f2b2209e413880c300ca039407480e3079e0bd402580672b3e0934ab2858d0b9e455c4ae91c7047e54524aec24d21f21aec36186a309422574a0a95a9296e29e45268c49296e175453c8f6924a63d6a624d5a71ee9257636886cf03be04a402d909e8e5f1e647638c491d1d0bd606180670b5e16c4a3d83a507a21b2406182f500ca1aec34d92351a8a012c23794230c3e019c07280e301d2091c39782dd25da51ba397c6c3286254544ae82a885eb16bc02585b128f60b9491d83d10d86030c07480e300ce019402582df0d761a84172810d286209f4ac984a12b3e016c364811f097e51e42378129284624d4adc893d05ea256c0f6872e97172e2c1cc51c19b5a3b3473ac029272d012e13c804a908b004c00b806e8e7f555c8e0832c80971b0c35d804b0d3e0b5c13a873f01861b24a03832d280201bcac980af287209c4a65824c8e7f030c033804b0e7e054ca3d8e748e7f030c032804b0626016c36186bb0d9209d434f832d2b261cfc42294390252505484fd09f228722f44a2835512a5427e4d689528097450c0258275018616c42c19407065a535484f930b2925427e36186bb2a813b4ea51910a947728ec919404b8186450c2d891f7009652d435d9553269a28eea2f840b9da6427c2058a3aaaa7450c4b0554d9f9e0efc7cf5541aac21a82a9cd2771f3d54462a385cea9272d7414b9492a28716c4a3d80c30096019c2d88e75874a0f42025c6bb009639d434d907da46a11d273ac275009639d436186bb0d4212e425f81ff04e2030c4a494070da21b3c3648471065a04fca1c955d052a038ca9c4ed3a13e293273ac04b08e92fee01b920692f714dc8fb494980a656524a3c093092205da49dd55b11ed012e13a804a8f5b111c6e2404b8626030c1d883cb00ce25ec0ff86bb08d248c427c84b90d360194ac986c9065a50e413882e709421b4402580c5080651bc73a809305c60bec5fd404b8b06173ca4483ed0a7a10cc071824728de37ec4a4804b04321d743d6893b1da602fc4aa88bf06aa251a769c91511620d5448b493b809624ec05f825107563b4a71cd07d088a3a2a49dcfcb12763f2c7688f9907ba38ca4bdc0c300ca1b244bd88451a8b54c4aca497b818603a4071806700ca1b0c35d82710d425654add82d52a2a47944bd840307d6130a4bdc6c3018609c4074806501c61aec3509595291235124aec171069d24ee221844f1c7123e68a1905520360ef46a740c384f2030a39fc6c30d761b24ad740c38e7e5444061873f11f209c4a1994b3073a51dcade40c392f623e439f81ff04e250cca5982750d9211a4a3d95372aa603ac0619595061e0f5449a922505ca183c45e893b12ba255c08981e30dbe2f1249dc1e70dc60e3c49d878eaa7b079ca5455118d764d324bdc73f0d764d3447c873f04e250cca4494b304ea1b0c35d897b0d3e09342c69510a86707fc8c4497bab7e0c4c47c873f03fe09d435d8469065a315427c9553231203aca1d84a1097202dc4a4c953117a079c4a483872a8a560a4a4c8bd03ce0dcc4a487930f161e244bd84d50e6604c44b7494982b605644a4497b92f6251c41f8978905f1b944179432aa231b24a9b953d2aad43ce09f90f2a78b153411250f38da21b3c35d86c9061e2d742a690f3049948de91b95449a8b0cb436493c52b6e11bc9099510908b0b5c9e2473faa82211439f847502a651ec47c824d0b1a09d415580d30d9254dcab293cd061e3512aa0c8f9108a09342c681532aca4f34a3d873f04ea1b241d880d32a6e0f641ea830f08de24d422b92252b3a4254aa68f729a8b24d46a24845908a52d42d88475073a54668538960a9535504aa24d459f0a3464ad88f56908b1cfc47c86c32a6e3154123834f0b6251ec36886c30d9e1aec36488450c3e0f54a8c83a52476472c00982dd061e0aa2422c2e524760f5239fc27511f21b0c35d83130e7e57040a9869f0d46093416b84a104e23514422858d28ee23e462a91c704860044a544d458b1a1aec36186a309421a7c16b815328ee0c4c13a86c92aca4f34ad993c51a89570e14991f8ab831cfcadfd4b50b620e74adeccdb12c11cfe36186bb0e7e151c8b8918d0d3d1cfe47c86c30d761cfc34f824d05ae1634ab293cd07b209d4addc6c9278956e653c8952ab6f0cb4adacb0b08dd4f16196944d08dd1cfe13882470b62160c13a88f90d8654dc62a9553069e4f1439f95370d9217241968311052e145a39fc6c90e7e555e16b95568e7f165c18986c30d7616d435084a12976567439f9581172229e44ae559dab4e25d29e2c5b12b3a4f14aca53cd8a9a4f32764c5750aee3b22ad9c96312d2259c208884592a221144b355b18a420ef4024870cab5f0cb434f95ad85ae0c42ad5c113031956a64a9884512e5569e4b9841112d956967b78d19078a3e12aa9c1f72a6e31549f79553035148660f79218aa77258c4b3841112d148de91b953aa48b550492253f58642257239fc73f27e9568e1e183b72065550691b9540a793020c9e44d63889210f46b1473f8e7e2e44461473f97221cfc4ad55a1827e11baacfc1fd0729565eacb832cab3b15342b283d491f3) (q (ReplayFast.packedGroup 6 0x10fc602867f0a32134426795f7151200cc1228b670aee168c41088230fde1d5425b87f302f2536458155f794da1794af88c170a5e306c28c8023182219fc1228bd116ce489c2bb924cabe329b4af885e4abe7451c59e55f1875e57c4af98c1aabeb092c56455f3875e2fcc59e87af0eaa092c5648b5917a157c626a84cf0baa107c3e295ef8f4a2cf45f955ed89aa133c2ea841eabc70b4486255e1807231d408f55dd88d2462aaecc4d1099e12f49188a4697ab2d645ea43e189aa13441f04a6d8bca0ebc53655d78be60aec1464cc7808232a61d48c38875f0ebc65483bf19870ecc61c4ca9875e305c63fc3b917e530860d0844716052d062f884d109a610b407680f118fe2c0a1d7c52f1842306c1d8851917e60eec6058a8919521d2c3a9874f0f4a1c6c88c83af1592039417b43af87762a2426a84d30052330c9ec809f16ce001c1d785451682014c88b4cc389aa134c20d859f223a140c5b383af0082013488b8b40995314bc60d8ca9159232de014922717a132a6530850f099a00cc3f98b031952304421f8c0501fe536421b819b032a1174a5692e4995300cc0d08c91908a047a612c08b003530861e083b3184230945474c33802e10da612cc25088630b2612c0310a1e14646218acb1922253c5f08449089e30946198a5d160d324615582d126de2c1a621c449089e30cc9f98b06984314bc61e4b358f4a0ea257bc01107492ac6042808b08091796aec85e5166a330a1efc4d509a215d41ef45e58bca3084aec84d5099e2ac43d487c9083e17442b583c919512ac657b8ab12bb2135426995e095ef17946108af726da330a57bd5d918861f143d28af6967b13542698b3c9887179461095d909aa133c21080d31886330c1e680709887576459ac4d52bae2cd42698c430a7e0e9c3d787550a4206c22f2cca92bb24e142f295d909aa134c3cc87a515ee330c1e795e295ef135426995dc8bcb576465485e514db146457b45e5abae2cd42f2844b196d1796aeb8b352bb2111464884d5099e17943cc879b0f4a1f1c20f85d114da331c2ea8cc31886135426983a70a7a159a536ca6d09a2133426984cf145628b45148485097213ac22d951d0da50f8603e83e08bcb575c59a95d9088a32440178a6d23360e64663851f1986134426684d3099e28ac5168a29090a13ac22d85e52ab95766af695d9184157b6af68ab10776310aaf6d36d19860ee462155dd967a310aaebd5d7184200f426a84cf2bba331ca7083a5076214cc66185d5083e1f143d28ca909a60f2c5589373188557ae3d29372abd31bc427955e7945e289c51695e58de2441aaf1cab12bc3310caefc04907515776aeb923b1841575eaee95d715615776aec803509aa133c9c287990f361e943e3842101a601a426a84d300820ea462155bb89aa133cadd55db8bf210b2aecc3b31885575eaa183c50782330c6108b47195105768728081046e057437c428f8bf20a3aaeac57507c9574e00f8062903b008c05a80d3103957463d795cf8eaa44aa2ddc5410f320c64866931c89cf1b94273459d8d02148c2ce40bf817e16ea4f5c2e913d60812a82d505145a104c51355cd89721d8a936c5a924d92d7e04a8b5eab971aec20355c989f2071c2034e1385a20aec70955c79b8e373c1da8de8ab8b144428685689397185c4e555c18c0e180c36955bf8c7a1b4c3038466ab774e14ad7841eab67152c11455af8f921e722fdc5fd0bf61b4aa92c1f10dc654941c746878cba12a434353198232046c0634bc3869a042c339866d08652f065e18bc103bd1ca6089814d0e52116239cc7390f1a0e1a0dec38f037a1e3c3969318aa2f16aca8b55a78b6e10542ed524183e24902ac5cf791f12110c7a4558388ca55960ea8406a483490406e5561826218d4371838f0f1e1cb43f08837175e4d2c2238652a63307ac98c522fa45e5512274c6e503e61074274522186424882aafc3b1224a473ca6643a38a660e8aaaed2810ac5308e61190a4aab714dc1d1550daa1a3d7aaa9c55b125d55069438310a917112c740476b8dbe522a2ddc5bb25421dac12c552183e254b2a8ac5ff0865540e28985629c7338e4808406d80da013c2035247882a491aa7ac1c7039e02c49f794f902364d42a70c03d073d52f62c783eca96b1b0c35b85eca947157c2b09176a9270cbc8935479870609ea94bc6e303ea4a5c910546fa08e4a843b5c7c30ed5519e29785110ac92d265a48204a8b7429ca7988551269516659593ef099550de29b85b2a863250c45d835512a1508e45c895f06ba2502475c8eb29c109a61348948a82b516caa88f4d07663d6a9e6c58d27994fce0d0958aa72f1b84a7a525383d65482511c6df144546ce33391b2a467198ca5e51c18c7e519a879c319286d4316011820a9a8b149c5c14a3b8cda4fca17ac66728b1054e322942281870e04862404b80960bd48798a3b1a8a054c06191f7280e567c15580e504e20934a659503126a3d24a7992769477030c025959f05ea43cc6a285af0b62039435d934d0b2e0aac06986c904e2091c4a48a3b05ca00d442a8935238128ee8fb85b50c3e2d7451d50f38d861aec2a38c4924661a7a6a2c04b01860bd4422959f0d861aec3648d4502a61a7c351861f26ca11d425c84710872463c03780af0b7a09c4ab290f3126a2584206945a9a8b0bd402580c30d76) (ReplayFast.packedGroup 6 0x101c26686bb0d861704aae4b0389a2133c5344aab8eaa351254dc81f0c322aac54d8ad581260fca565c6c908cd2aae40f84d1099e13b45234a9b903e18641f68a9b03b61b442034a9b9536117430c84cd03be023c9854a9b903e179422184d1099e30b452383b308d228aa531c5c128ed207e30c83af0bca120c2448acb16062a6c23484eb14c6207a553c3c1154d298e1d385e5099a2aac531955d0b821b4a531c44314c52a6e58183eb0bca0e9c1d7861915961224241844f08862c5c6438a9b00722c1a54dcaab14c613346b78ad515562d6454d83cf15b12a6e2678b07145a00d41e08a9a96b3133c4559199145a0f3c54d4b09876211d2581ca5b0bc92ba600894a09597179452d8acb0bca0e9c1d78483160618645744b07955655f2581d2252762321c2238b2895d30ebc1d38c171556119c0ea947b080d2b66a9b8466959718641d385e514b6120c89881d5158b119c31ec63d1577190428b4aab8a9218f428b46198bca18641f48a5b89aa133c51c84b914ed18662c5858f0a220e9c26884cf0c32296c1ce8a6988d2291a52ac61714a9296e2e883af074e1794266879b08d213ac2b18a69182e1b4c22d881f8886321a3cdc4d1099e291a30cc4d1099e291c30c84692b8918662c5858f075e0e9c2f284cd14d2186423484eb0da6116c643839d0886305a30cc58b0b0e13442678a5b0bda1bac26043af955617941d7879b074e18641dc83c517e62cec5474619955617941d7879b074e2aec5f98619103d2aee1d785d509aa133c5f3481fa44a2cec84c881e955717941d7879b0baa154c1d384d5099e2aac5f38bf3156f0e941ce803707b12aae1dc8c2e8f370efcaf687c50f8e1e943cd8aab233600ac5658443188630b2555c3b916792a165ae8401080e022c28ec0cd00350ebe28e83af074e1f2e01b83a48e0b16142c38496875f0ebc28e87cb0e0929de30b8a3c94e3113458e47cb8f96154c1d383d907391f2e1d385e525d248ec59d87cb103f2adc5388acb2be6578a3e4c7c90f511f2e91d83a716760e9400e881f0bca135426782d114ee2cf454795e301aa1d4c3e5842094ef1ebc3aa8b59218a2a1240fc4d314ee2c1c06a8b088e0b14741d783a719460e7484c8b3b158a2ba406a8aaa8a3b0ebc2f2851d0e0a2aec56c802b0732207c3cc4ad9875e1c1455d85e508862ba464584491962113c56c4abb8062179428e83990f321e8c3d28755167a092c5ea8aca94db56bc1cc47ab80521faa1f3c4d509a2020c2c083e68ebf1bb49a64705875e1c145448abb22551c161d78c1b0bca1c14602875f16062aec3f9475f81fe4bac5f982ab167a1ebc3aa875f005257d23afc51d04191c162f2851d09a2134c2f8844716062fcc59e87af0f561d54382842d000a03b407b92eb0ebe2e3c16a8bb4875f0e9c1d883bf07720e745f943a7875e29b41d34b7f8dda13ca536ca6d0a660ec496d8aa7077630e2536c3c507720ec496d8a8e874f0ebc2f283a714da44ac5bf85d50a321d3c3a6911921be15742818519229929b61d785e5074e2dfc2ea8a6d09aa133c20f87c50f4a2cf46174a6d96fe29b401d8beb17f30f2c1cf4beb8baa2fac59e8a8e97d713542678ba697cf2cf45d3c7a90f92107a5bfc53714da328c93c85370a320f2c5558c3d00462cf49ea87ae9683005c08f4b2f81ca2b961e5807095b34fcc5974ac589a60f2c5558c3d00462c22536ca6d0baa14dc5748c3d167a1ebc3aa8ae494db14dc26a84cf15b2107c3e287a5167a30f430c8a6d059a2b12572cb5917d52b6629b853309aa133caf34a6d94da29c4011956d0e961e9459e8aca94db0f2c56c481f8f4a2cf461e461989aa133c2ea841f0f9a1f1c3aa881b243e18642d043a7875e14cc2f2881f15ca14cc1d38cad0a6e29b465e8b4116ab00f42268b28968310fc64384d5099e0e7c5a087530f96108406a8aa7079632725a0d21f0fe60aac8648b28874f14cc29b8a6d197a0e9c90f87f305560aec5948ba7007a433a1d3c533005214dc65e85190e961d3c5f087a50f9e446462985330a6e32f428c84d509a2134c61c83a70752140c28280090b4610b433b9391190d29b60148cbd09aa134c0bc8b410e961d4c3d2871b14d92d06014922717cd29b605180071951207e1d785330a6e32f428c85e514da05e45a0881f19592d0626884cf2bb22f9c3408a4b0976293a40fc4d1099e19fc25b87ed103e09142d1857716fd29b61d7803b0a6614dc65e850b0bca13542688a6d00ea022c629857507ce43ac40c919517cd29b665e84d509a602d4069827101ca2f9c55382cd232e55d43a58b550f4a331c11347ef85aa01ca1d7ca6d0bca1fbcafa8bd10a5e305c1d78b59157757bc3a547ef8fde29b42f283af09aa133c60d8cb716821f142108b4110321d2c55d8bf90aea46545e84abb81a6143428c808b1576301461080b5003a08225a0c50d21d61f3c1ef8bf915762d046024cb794da2b245368c1b0bca0ebc26a84cf2be210843e68755196d57c653695f70a752d9e008806895eb2bd430e921e8fdf29b42f284d1099e3044af88c170a5e306c33f8b67159257e441088230fde1d5425b921f0fe605e41558073160557e62978c1b075e19fc28c84d509a6133c2d185032bee10843e287a5074e2fcaafbc0d301aa2a2403883cf18152d9e53685e5182257c460b852f1836))))) (q (q (q (ReplayFast.packedGroup 6 0x134c2688a2117aa2d6252bca71074217fc1d386bb0d72134426984cf14b2295a538c3a70d6e1aec1d085ff14e2126c0e7840694e32c1c54d83a707421a5c37a8b070976134c5388a44960f0e9c1d085ff0d761ae452cca59080d10be1d085390a6210ba534c5350b650e9e1d38a69160e48c448083a714d22c1c1d0860f171e1b0c5e884f90ec6070c5f3849b0bfe2d7429c853117692f9e35981b5037e1ab45ea947e97a329a458383a709a2134c25c8a3e971f2c1c53483a709a2134c5c7831317ce12e48d18bd097cf57245344bd589a2134c5e8c32114412ed63b183a10a6a559c0df86ad09a6273c6158a14971f2c1c53483a709a2134c5c795cd147d2e3e5838a69074e13442698b59144212e4ae44b598d661ab41d0860f0ca620f43ca81b5071d20b618b882c960f29a41d384d109a62c1c9218a3e960f0e9c4808a69074e134c5448aa78742183c35981b5037e1ab408994570626468a547c32323452a2650a949f1489240626989008bfb17f42ff919094ef294c3114a69874e2a6a425c1750ce60d321c6c84b0f2a0e320c9c31b03251f2e1b1833e899b0f443e583d8874f13341d3879a94a714d429885ec874f0e9c0e383a1220211a41ef83a7038e440423484cd018a2c1c5298a69076601c45474a6980e22a22529c3c107762fca447ca53154e305a266c3a703b6071c1d084cd14d217ec4479101248611a427c84b90c4614c420083a107be120c5208b0b146227b4a4d88f6911f29a41d38a7708020fa4320864503b613341d085fb16b2145c1d0860f0d6606d40df86ad099e14e429883d500b6223c4f84b598742133c1ef85170a6229045164a7783b6075426686d308ce123c2004a698d920e9c0ea8467074217fc23283ff0b8217142e481c7039e183c35981b5037e1ab4534924308d246cca638a77148223dc5188113293e515c506831322e529a62678972874f133c1d3897294a70efc1e28a88911f0c64a1243a7874e2d6453484692486294c203433f896a0cfc4474a5387420f7c30786b3036a06fc3568a53146223dc089949f28ae283418c87630402484c4f64b59874229a41d3846907be490c30786b3036a06fc35695cd080e294ca09947f11ed29de29c851694d30e9c26884cf14d20e841ef8a77160d2ca62988622960f13445154a77880e294e1d085c1298e290658383bf18fd17960cb811e874f0e841d384070bca17fc52a45e58d9250fa217c5e518150f7e29c839c874f101c1d084cf14aa0f7c29c8531074e120c2798b2907a228b21efc3a114aa17fc5ae43a7874214e429883a71816179421783df18a61754add45e5877e3272217d0eb075f1e649c243a7874214d465143a18bca0e9c1d083af085e294c88081c714ee29042014a77885e0e8452983af09e612e453b4a53885e294c3768a778bca135453b4a538742294c58ec6bb0d72560a538c1bb036a134c50a890106c64964962888e94a710bc1d783a1074e179426a84d3163a185c53884f3220212e40e38a5314821012538c5e50c2e10bc26986ed148929065388a40963b10bc1d783a10bca134c35d84f309721862217c42f16a929c61d2803d14e2325c2418b1d088e31ea0b7c16f00352d5626784d512f929066058443089231ec2418c96885f0ebc1d083a714822a6c2178b5d0802101c1f481d52a552ca660583b3185d290626984cf14820e8452ac46108be07543648406943f07dc8c4490b863244121c5d2c507150ebe26884d3147e0e843cd83af0bca462c26a84d114aa07140e381fb08ca1b242038a1f1216044c5944a55a2021ae435d86ed08ca559452a4b178b92101a4f2c4d1146d207e01a94d88743133c1d0881f13c929660ea846687430e8452c8b170802100c3618b23839e127a58bca590742100452c881f074e2a6c2178b5c95bf100420186c325f9296e5f0921e94b31354267881f147127962688986921f1d54ab6481f903e0ebc2f284d109a6296c30b8a5924621bb4487811313ca0c4c1908a21040245ca52dc81f0742179426986190dda2c8a52ac4d509a2295240fc46907420e9c2f28adf0dda207c52d8b17164712e4a8091b2962f13542688401146d207e23483a7073a2b7c1d785e509a2207c60b84b9198628aa52dc4d509a251dc62485c1153a296c51b4adf8bca2b2630b89769543185c5254a858c2e28c2335c66b0cde145a533c5c108090e861d08b5914ce11a41d3839d0bca2c5c3b183af2b222792533c3a1075e17945338cad150a112460b4a8587420ebc5338cad074e17945aa83a494cf0e9c9d883a716b20e842f28ac9150a2e3c26a84cf1472134452383eb16b20e841d385e5099a10c4248842f16ba2c5c22484071646299c56f81c7018a46649728aa0950b13542678a3909a2291c5c78431085e2a1458b844900722c8a5c7c44308923202564c5e50742304426784d5147213445238bd10d06293c33386a50d421aec1258ac903162414856840696b3134c2678a4108e20e843b183af0bca134c50a832113ca113458b83c919592ca619089e4962f113c2268c1093cb1acc0da81bf0d5a2792583cc390766305a581c0c5080d207e6568449089a305c8ae8b2887430e8426884d31536207c51f4a9b89a6133c520481f8742179425c84d30c33185c52243a1875e0e9c30c881f15360fb41f98011011e2c0c1d08c1714c2) (q (ReplayFast.packedGroup 6 0x2b40fd91010d72462c9aa888f2462135c117938d0ad621140378a43086a4d4402890af266e0bb442a945b05ca24d44e58f88845f4b6c05681fb22021afc35c918b26aa223c91884d701c6552c2b5822f0cf61864843905d200a40b41d98a848cf7034c0bc80a10e361d4c31382ab1486564439f93791f091866ab98619150a185c2ad898e8c33402483083bf27bd0e1630c842915410bbe288850d0ac502b613880ac845f37646f495c727be37aa056c1fb22021ae40568035045e08c4232422fa6aa07ec033856b006e440435b86b92316223c91882ef045e24d4a79896085df019c0098435006a00dc056832f065a51f49f781cd05da498c17c850b0a26188c17142ed865e0aac2b5955705da283451889fd06ae54e2176ce731a8d08be01a803700ce02b4007822f044e0c3c118c1cd034508be2b5850b0a26188cac88f8929e62a12108c295061104ce95d81a2800b2f3c5c982ab04fe0df41c0800516ca4f44123824517ee306456385750a4e487c3b48029249e1d4c33b86810e36307c54d80a3160205e41ae82db05b2237c4f48bb2800b2e4c155827f06fa0dfc0028333171a4e843a48c030ed200a40998c1f26862c0407882050e961be40268bf0826708b40028333171a1d2404c824d00520dfc1be93a118062e4c13f87eb0e9643342238b0105aa31045d98513181204cc3278c150bce56141e78a8717e2151498e4133800a0ccc5c6874906fe0df49d08c0300521fac2238b0117260b545d9827f0e9643942f8852b0ed20c5c09986fb042608d2099c38106f608bc48b4005a74a0dfc1be8005171a4e84601874900521da45c982ab04fe29841b88bb3040a1d2c3a9875121ca1c6c3c38231046e094c128857f0266084417782ed001a1ef407682a90c02307c28081830382202c1c2867b06d114061b6809d06ce19ec0f8916882670df41bf8932800b2e4c155827f000a4e945d982e9040e13fc280400597260aac13f874b0ede00140998bb2800b0ba44f58005051504ce3a581330ede43945c982ab236a08dc240800b05b6283c148413386261d2c3b790e517260aac530827f06fa0dc41bd85070af615fc2bb8291051a002c09980ef01e60bcc118825112822a9c0f68734954f0dec1be89411832092c5638a6106e22a9c4a6827910da03545ff4aa78dce202c0f681c095470df445b4a9b804e06140514a718a4e4fc46a24a418a821572510c37d06fe0b541504a0f8be6307a4f4c2e91719260673f9007088a41ca4bed5170d3d1ed69569386821f01ec37c4001986a260464f8521021e1ed41d8800118ce17541258cb28f6b260464f810f12fa304c62b8c4f146632cc63387b5165926064be8c13021e4e7464c4001821e315c6278c8d0aba203c40b87a50eaa08240008c3521c20fe4633497d92fa2a8c507954292fb14b4018897d193e08243a987a107320ed461a497d89ba043c26c897d2302313a4bec9e918ce288461a4901802a2d9a087c9811826043c8888c4e8e0310744be410f8e022a8c4c08c13021e14ac65c93651931043e570807d0e022a8c4c08c13186a00a4104875314822404006804d021e4db464f4a41964a10ac5a38c9893031c045518ae109ae260465c8d7d190611142158c99079e11d24c0c44f08862604592470195c21c0465c852b14e2313c8b28b7b14822fba544d2f9230529c63808cb90a562b8403e802904121d4c38d8a708e031c040248c348e032b8436281d31512313c8b28b7b00f635f46418701120203dc5538b2495132b8403e8a8918261c044808a9a954f2fb45d1470180521c0438c8a709537486c5924a89805214b450791830f461c74538c09f148303546334a2187f24e143cc87a521d64c9c5a8854b00a6089c9e4825b16f5283e1db8c3493d3319c1d98c3493cb56249c249819b0e320a480c0f101de2e8c86e8c82917f1bfc7c48f790886111c7a492251c511f9e29b939e8ec300ec05a44fd8fce13fc27e876104691f9e10487cb0e96140c87282348f972bec104479b83f2069a359c1fb09f51ac627491672a891ab60b581fb0976069a355c7e70fad1aa605d87428b9709dc4a943a78d561aa4214845908fe0e863f487de837f0e042e586d2837707dc05881a8836b13540da83a713c906d60dd879b074e0e840da9231248605ac2fe86b7093a188c286917525a506d60dd879b0ec60e9c1d0860f0d6613540da81bf0d5a23fc3e58a1283771e6c26a83a7097622fc3cd84b90d6206ea3e5c32128fd1ac6553879a83770e9c1d0860f0d6213540dd81b50d5a1f2a447c4bb23091f2e50987cb14791a2625c812082e7440434484f482df05cc0b7483d806630923cdc3a716a91a2634b862289e31bac31143a7899e0e9c4b9442f94b211ba1d3c42f07420e9c35b8a210f361bb437a84eb09e21a2423486230a6214e430786b3036a1ab45208a0d28264faa344c689120205ac8c892b7034d1a262698a88885f0e9c3768a210742134c53886230a7214c421783d114510e1e34483868f370e9c3cd86f5107a0c4c35d86b909a22f544f491272ade296241ec4d1099e261c26984d113020e9c37a86ed14420e8430786b309a206d40df86ad14e211a43298623107a14e429887951536283ca12805b111d2a6e0da86ad071d29c658e83a694af07fc27a49e986420c644f44a21874e295c37a8a71160e) (ReplayFast.packedGroup 6 0x1b341c0837b084e118c91d8ca10d3e1a044dc89c313b20d5421482b511ba27749e8864885e303cc974800483070bc46538183173a4e8c63c80f3000a111c58d803d221e3102178c183173a03cc002837d06fe14e43008213a78e0aa20c1cbdd04fa0aac079800503062dd410982b516360b8c01693b315ae01ec17884ff0ec90ad65ee8b75066603cc002827f2476328412690990a4e15dc9d98533194e326c2f985410eed084e1098c9503922f740c18b750666074458d81a703122a8a109c0f3000a486c1098023021a32540e486bf09ee2f740c18b75066609f4363837d06f6329c16f86a10d060c4c4fd8a0b04931ba40a74213992a072435f84f717ba060c5ba8333055609fc0eb86c706fa076c0e889eb17820b6c65386a10fd61a0c3a88a0b0f0e12c41b64183830600a41228ad683070e041be93d11896091c650857517ba0aac293820d0ea61d3c38d91190306465465341838a4e03cc00293b315ae01f454d899d163503ce07982b5173a00c4296821319422f74124818316f60bc6159820d0e961dbc872807b066608dc56991a90a0e31e462582910bfe120c076843884930bc415a8b9d17ba0acc1098ca101e614d4018852d072e09fc0eb81db0392074456b848104922dd41998ad313d631e45e085ff05b618aa178c2b5173a2f7415980f3006214b41098ca1072e09fc0eb81db0392074433b869b03062b5c2408249041a2dd43a883330f0e2b4c4f5836d18f22f040bc80ff05b6425a0c1cc95056a2e7415980f3006214b436381d1041a10f4225875318f22c6c38d936b183a12749e98b7481e70ad45ce803104263284532827f06e2329c15d8b8f17ba1fac3a5875121ca1dbc3c385010cee2dec2f9833315c246d48dc829106da0da417882f30af615fc12880f303062e82280c213194214045bdc24716e9140601887eb0ea6112464a87510f0e1c6c3a5876f21ca0ad45ce85f30576299413f837100f60ccc57091b5237246a414882f105e615ec2bf8251189603cc2808b7b16f92e3e56b8bdd042632841248b75056a2e7401887eb06661d2c87291a918962dec59f42b5a74631e415a8443194d0ad69d18c7906fa4d0c5c7421386fa084c65382b5173a4e8c9a18c79171f111458d42b5856a43943a5852500622e4c10642b5856a2dd42928031172608343a79119171e02641cb84810426329c5c28bdd06661a1456991a9192a31e452f8c4a97272e3c04c83970902084c65381d703b607240e882ad14d62f025c7c2b516ea2b5c5ee8b8da7060acc872874b243d0ad60188bdd07020df49e88c4b0426329c29282b5048a2b5c4cec07d0aea0acc90f924f0e961d4c875871b07ca028c23b835d26d62b4c63c42b597ba0e041be93d118960e5c58d82b5133a0264240499d8a4a2b5c03e818501461c6c3a9820c84272f74018844318f24e8c5ce8b8d0be6183c292859704fe1b1c1be86bf07021a04913869f0e961d3c3b7911921f6312c9e98b750aee0ccc57086fb042626725c6c2b717b92dee221844918f2120c64a4b6789b64a8a5b2c60505512d6628785b296ab1054922433d82b20cf20d9c261044d037e994834d0cda18aa06cc0d90366037a3a0c377025e1d025a8c1cd06992c9605e9246960f18fc1878311052e0cba580c66d28e52bee334875a9063142c90747818f0220c2570c5f306660a32563c5b90dca13a420e8e0a954f38bc2228f4e8df3149c37c4aa19f02389a543c31f124d2a1630b946094db55bc5854a6187964b6a52dc2d5065d053e0a781ed25b10a3e07b828e941f03dc42b828e93d3148410349e5a9665472176c58707e508c60f69560845f55bc9b582de815b07ec88086b9045e02b423280b1046102b617680b1230a07ec88086b9015a08bc35f918b09ae065c4f2813f065a24d46d649e588c6077c07f935085db07ec88086bf09ae0bb415589e503f6440435c822f015a479498149e581c64b5a499ce131e2a0ae4729480b877e202a37ec52d0a423d32176c88f03f6440435c822f26aa48c417686fd0a3224ca37ec1fb22021ae4056822f01a605e437e891685db00a444781fb22021ae4056822f05da4d5491880d302f2279410687530e3602824f2c5190a5a403c4f290128a53149428f85292121279631185130ac924ce2d98515287d1bf603a9302870b156c4ba42ed874a143ca1f409d80561bf404e422f815a07ec8c59355111e48c411783b100ca0bb4903938d257621541c24917805208349bf809c90ab14bc33d85b2870b564442a83850a3e14a484348558162034c0bc90051b8e3d24050832f0e360aac3a99378870b034c0bc83850056202e37e80a0870b56440588ded1b5a0cbca7c8435070a378a3b4c02b14da109239fcf491ef2111471442ed83f6440435d8b03111e4d54117876907da48c48c580ad016201941d880d302f2137cac8873f05da143c37f843325760cbc15593ef05b621541e6880b1bb2373c6ea95691bd10bb6ac886bb16061da41f680b10762034c0bc84cd074a159428984330c460bb419782ab10ab202c6e38de3088637b2405c0a10f7b1c6c3a9921e8ed3143433d84cc8e7f05e482f8deb205e028438b87c708420fe4822873596be093237cc02914b519ee288850d0ac918667d58fbb07f23eca176cdad1f0e3dbc7a48f571eca01f42ba83f913c908be072918525b6))) (q (ReplayFast.packedGroup 6 0x4bc0988dcea20b05d43399222a1e34b940d24f0ba8fa0a4c8608f0a967f2cfc1f9858f0d451e56400879524412c56a8b8241162a145a86ec0b30156430a86ac415282142a613993d0a113149c3d1879d0eaa44644a78b85055619dc0c150738a96411602c801aa05f199c34f502d857e081a3b5c1eb00c245843b54fd3807a4d9a6e7d0a9182904d66e781349f57181c242843a935b04c44d64c2f877e265a616c70706591a360e88c2e83d307a434647b38a4a1eca570c03518590ad61c182b48d630adc57041f583ea1ac270bce172a091ba6374951a8e1314843844b1181161d82108c1370421288607e8a20836b06d45884c01836a300254bc1b5152d31b60da8c6c98cb06d46324b4b836a2d2a5dec1b517792b460da8ad098e306d46384c47836a311a62ec1b518b931de0da8c76985306d46144c61836a31827c0c37728091a3636d868c9ef355fc581419383da064a62cc5ff18b11dfe1bb877e9e2b0594a7c411783ce045a785c6c106213b4e25e81ba9ce709dc1964e59a7fa0c6465c87f89c4f1bb49464b71836a2dc25ccc1b5173116662cc86fa97b306d45ec47b78f6e4f2270dc02b270d384e075827a9c1717e48788ad28f6307e43d84dfd8b2e2f2a6f9c70708dd07c60f895449bc71c1c2384dd583aa09b25aac1f116a9373e1d0883e9afb197c9414d479fae0aec7854cc78b8e09b2661c6e3248132f61918a9298131b0435c8c09069932e631b812f0e5a1df441b814d21e6194c0869348851b0864282828c996f16dc64e4cb38342022c9334c13889611147bd4a778de248c453b48519ce6304c4284cb18dba37cc1c44cad86c22422654c577194f00948974ca39b6e3ef40c38e369943127c24c8667099532763738dfc993714bc2d94c9998aa068a5d7c5532aa118ee0f6922f175d04d631d813483fb07f48b94c97838a45ca64ac6c30d4117d61b9815b0be90c7630d831d2a49116633486ed097e4ca40fd81690d422ad40d341b7885211640db920c91f718dc47d4c8b8cd2478a643c637062e194a641cfa108863f1a640d03d0d023ec263fc1eb290923ee18c88fa97ab197c0fa8bd498f7070c35b84f8901b18d4406883e98f31b7c2ad890a98cf07b4aa24c578dc60c84ad54c539b86314c6eb4135885204d2629c4431bc12ffe2088bfe989f485c2724c4b83e647ea621c29305b931063798a92987b0d749004b558b6e2d523b8c5f90ee130e6116824c8d17197436e868a986b01f42c08236985f074c3694c2d85b6048a615d0cd18291dc607b833305221dc48d447b387660fe44cb87b3172d30960b483489843517c1d983bf2059307e15f894e983b134c268842c9007149c2ba8803041923b616682cb1d010ad615a88ec9837008c29393f104113066149830b06121b045a8428780560a1c3e94c1783da54b260ac5452495304e740844520e93046360869e89ff07cc06d437189fe0dc2605c301045130260e19172980b07cc5c84c0383f20e525ffc5b717212fde14982de97e73f247e9843d1f452fc60e681c5034d2fb683790030886420a5f5c5c108012f9e0b28119034d2e865d08972856b0d8c15a48ed856a23b49c54bdd896a24125eac35723fd2f467bb82bf1f852f3e72082d11fb9123e369848f0afd2ed634c86930da52ece7168f4d088a3df25d1d44311752e8645e944312ed2e76149832e972705c4a754b8f9fe241842278e68971b39c422290588b07160c2c286d296fb12bc4bb4b7ba95a518a5bac31f12451fde1b287f696db19147694b1b858e0afc7e84ad785b60cba551d0611cd240dc1ee8eea94cb06848c2497f92fe104c4c549fb82320b8a4f5c79d223216824ecc5ff0871270e322832a93731bbc5b6499d9cfe113c844499780560e6247ac483098d238e55982dc805f00bc1cc40c1818a03041f848cd8056224e28f854127d91f8e0558ae88eef0ccc44982368ecb1a6c5344579873e15e41ce43fb8c6a04c420a85b7017a0fec3f184588e0f1914a26462b890655ba312c58f09120fca2bfd5c1087115ee549827a8a0317fc88f44ff85760b341688e1086e30dc415c82cb1e190dc672182b31c35026e05e81e706e61354aa28e590f26527404d417b817a13543c787930e5a1c940e0814b02f6035a04dc79110561e4c3e187250dce07c4ad385b7017a146c1fd80db0aea026c2d190d52ba90bce18a94a885074d0489341838a1a1892077c0ef17b903ce1d8839c81df03cc00281c903a20a0c58d80ef05e2060c0c293b315ad0bc69d981a28307060c459828305962c6a15ad37511da23d447140ef85062c6c0c1837d06fe0e0465382cf005a14ac1b8820d0e961d5415a8ca10d02111c4dc89af132e31e49d18b9d01de17cc19982f2856b0a0c58d8ca7059e0dc417882b486e303cc00286c70d7e1a7c29b90990d8e1afc34f82831636329c167818301e600141be81c903a22b5c0d18185119a111c63c93a3173a4ed41998b74856b0a0c58d818306fa07240e8837b26ee2b5a141c0f3000a486c1be818306fe4c3c5ce82b30d8e1afc6538283192a1a8434189d6850703cc00282b518f203fc653852b06fa060c1bf930f173a17cc15986c70d7e0e0491d937d19421a7c56b8681137200a43f58b8d135e265c141874b0eaa0bce3838b74856b329c1be818306fe4c3c5ce82b301e600140eb86c70d7e) (q (ReplayFast.packedGroup 6 0xdf430186c516cd50167a794051a3d3be677c93c92099546e7a2864f1ff10d463398350aa0b160c33a55038aa2145a98fc5fb263d513600a944caa03303421b54f9a2ce088aa79c1f7034920b631b882ca9d7516c3014ba392a225ac5d18966a9af1b3c11454c78602180aa56c203065a0bfc0ef54a58896392aa50ce4b089e4032a4ec10b003552362c28b678cda145a55dcb67157512ce25988d28fef1fdc44248a18a1e10ca432c41314251fde43287f711415216335948c9bcb11142278de4a8ff3034a3ec103086d36066bd8d8b08863602a3bd477089611347a854779e96113c7c75473889238aaa31c44f089a400aa30cd151ee60ef47aa545b8c8618fc28b545782de12722c7c58f0c0526764ce90069b9b37442218dcca89b00640a0544b85763682a12c605217550463048674a5f34be4a088d250766348aa08c3bb07823e5aa02c3c11ee94e569ca8d2aa7fb3ccc68683c11e594fb667c8ecb07823b129f5cf371f9e193c7e853e7800a2a0c1e18be4a7ab4f5469793e71a514f569ea8fad07763efa9ead3d527cf0ee41e28d24a7bf3cec68683c51e654f561de8fa8a78f512c6d553b58aa245da9d8c6eb2747528c34f4c0b8a9e302a9cac1491c754e46107827f0c0a0c1c2c18516a717117465084c2a70708a495d90c103bd4dfe0e79377838e069a9bac19f0332077a9aacb0d22be13029a0c3f721f11f26acb832e88471f2421153398c2e22b299bc5310c024762987c14103bd4bf679f82d11c390a7e14f8516a4b349647e152f99f5234a41db8f9aa5cb1a542fd52e1960e0cb296fc51f27d9322628f8c89132d205602385411029438e28f83f921c60e6296cd2bb03bd4b5e07380e103bd2176089811510b937c629085271be14b5604981dea58b05bc24d52a58cd6125a951c1890d0a23725adcb5b04094a7e342868320d94a762b4832f065a1524ad6528da2321ea2941c5270a563a32940c029164106be2ba81aea4b30b4471b524f85a23f42925c60505493c9616682b31e490fd62c783f48927124c34652479ee23ccc3428f74a48b19ac24e4347868e090a916c66702ed48862b495c5169e0df4121520380fa15120b8c17122414746297939ea39704dc085519fa6a203aa3cac79527f92c8e486956e80db2c0c036466f87d219bc591840498130a4c604517f818e09b28b3c05700aa077a8b2c1cf22fe42c42e2840691fb009447e4e8782a6477215ec2bd27cd39e600c81229c9f06540ef4e4b9c9e3a1c73c84491c953a1e21e843f1ca5393e7278e86a2c719a435050f1920629e284dc09103bd385e0fc8eba9adf0fc41f7858f093532fe0ef92bb023932aea818622994b149c103400180024b7a64fc00122cd323e00090f096f700045bd45838002160a247c001091d15fe000857e976b00045da4c8d80024b525b2c00116c906fe00081be98fb000496b4c63800256fa603c001180d3136000955c98630004a564c0d800257022fdc0010bf52dde000922c823b000408e4b4f80024a0259bc0011add2c360008c8e8c0b00043024af380024cda081c00102052a2e00092e49073000497040c38002030a3b9c001253d1ce6000919e84d7000413546d3800220e2367c00123951a9e00086a68d8b00048b146bd8002426a301c0010da5077e00081de8be3044ca42438b83ce0d541c59202822f079c1af8739022d13760198b0c89b3471c31143e38a26180c931831083bb140c1f141d38baa4472000c1dd0002074c1d98b3683a7074c93b800083bb4744631400180022bcc01b920715e62d3c000936d193e323436786bd0bda077426c84dd0ee632ac6188c7d194a318c2f885d5151631348b283ed16ee15bc3624b4f94c2000256dd39326f12a7e0c289168f7b09e470b46c5987e20645a74545a43e00a49c9447b8a8a1bea0eecaf3000200dc86841cb8d960fe495287a880034744362800103ba072c9108c0d0f7a11ec07547bd98c62a7c01181d309b213749228adb01aa491c6268cbf07de329403a87bd013d491e06a84dd11460fe46185245a4423034362847b0001488691081d324ed48be3a690df27c148869108c30852317e41484bdf84b609325cfc50f0ac920162f88c3e89b747bc18844d7a4be09cc8f7442b84ee15aa0ecc5130c51074e0e9924505561b1400081d9085620148e88b9f291e2b6a0ecc4d709b60b2c0ec4bc1ab9e205a0e9cbc10a62074c92291df23a22e7a5e0cbc123a232aa5e0c4d709b60b340ecc46f17bd074e91781dd03b2072c0e991d11781491615991d117bd48be8e882bf17bd488e18d8950a4432a7c1dd8c628acf152c2b34e0b8666382a90bc5e7231923f606a8a88908f211c47e521388de0f4a8dac273044916ee2dd8c3a8d8b484c36291b496eb0c845ba46c58942072c0e986c5034d484e26b84d91b0f48049098a468d8b128436286bd0d46361c91d91d1181a10f463e52138952293a907c4a31491480625784a3149547fe48191fb949e291c2568904920747ec48484a5120547ee25384b3149546d626c91b5237312c42518902a36b135c9ca8904a33302f494e4c97863e4ce2424c4b92469211ea6b88ee836f21243c488470fc206da3cbc3570f2d30261918c09294a0c3435b8c96a2cf00cc96f516181fa0b640915111921a0aa2887c74b2ad91c5638a9386a1b74ee487590da9b9f) (ReplayFast.packedGroup 6 0x554e08281012bea0a8aa21d55312490e161c28960a813162c1f941838eca1a6c0c14d35a81234d4a2156a586f6014c605926312920a24b14c6ef2c51163ea4485fa8b17162c2c756a392c225d420b8972ad432d74581569f890610d2206c40d12c15a76aa18ff8ad3725b44ba841510e554ee205953aad3327344ea841113a55a5e0fb8eba8afb14842be5695830629a287ec1bf21fa09aa91bc5b9246d5a4eaa18ff0ad23100c2009331038e0754a7350d9a1b25a3e4ea8887083a274a144c50b05115a368289061088e39a2b38c0312ce10bbe1778c9a9a6b502469a844b21195a2e20390f8a9d70dfca7556899f7a376c0c28e6aab0f0a4cac356879bce061473d568580965472b41c5ab28b659f2b40d4d9161559fe7f7843f1ff159f60258bb484d3302c1348602acf712f40d55679928a254c1ab8976acef11bc893862b161559d6a038a4324dd59ce5cf8b28ace300a40168d7aacdf05a480650d5a1aa4f428a9cb5f10964f4286ac84b22a52e7e2898b9ea0eb10f483a50038a42444a4fac36313e9263e0e481a292ff49dc80148c5918a263c4c581e9129921d693b8ff08e0321d44bf887521aa1c02b36cb5d080d59ae3618406920f25d4439841d12e524160158b8a91ff241c47f8411120959a61499556a8874044226900a949b241c50d8a4d28862942b32c293069a57de3608b9ca773516c9374b598a2a2d628e9c01323a51866a1186192bed49f68f59664a4db0be4302926ca1b349f409889ce8fff1ffc86c93b8accf0b3493b5665920200d4034926f14b65002b31c1c50345438e1dc90e299130efc64448fd878223f22f8c1e30be1074e28d81d2953f0b2c54f41b7895206da2fac1e70be92f0e36b8bc285e707b4179472983c61ca21f1c60b07c559862938b84990f1b8c643565f8c02444214dc66d053519be2e2866ea2c71bbc8b148498dda212291fc415247d582e304960aa933120c28683f30032143c21c46cf841e1b3a0bdc1eb02f54c1e26993068137105404d433f83c60cfa544c025151117d626885f497870c64a4c40df82d2037a179c5b905e505b60b68bc28e5304c4394480b8a3e202a432c89710ca2862986d30d12e559760cf8199193d49b62d6926d0b7a1542b2dc6171439596616582cd1c610a7e0b6829eacaf400c804844d1c995916ac8964692233d14712844f1eed23cea00960491b32444479836106c62362a52d0c106194aceb228a4714f24aca800c441294a4002b2ad5911741594e1f683ef0a2200541134ba3a5f22e8ab28c32112b5488e911892491e726fc1b288f292232444512835f13c1593ea61926aac9b472424f564ba8b60c3a14fc29f069d592608281de85370a6c1a556479e923d5c6d68f871ede1ecc7b254df917625ac1b18950a9bb249c1b08976a847537ca11836329b9537e46394df1171591650c8a4f290e2412b21d487149d0e1e36e8386ac831a9481784c2ac7f1204ab0429f84820a7c1a6554ba186118a4ffc35513fd52862de954aa01b02441214ffda01a52847fe8e4a856b0ad4a11507f9aca400c1e1907eac7b430c02c563b820615faa2cd45923d94ace50e88f10db64aca55dcabb0c0507a61ae81e8ac734a6455e56378b864f12b1ad167044d58ce2b08516ac631a046ac4fcf82d63f3ab17c485098158b62fd92caac5719a4ab256298cce180ab13d4b50d455896ab783e308714b660fb80e300ca019c96c55058232046c00d53ff877235227e7c1d10d1a05a4a8243898c6a1b8c1c493ff0cad34ae6958fcf078a3eeab11d2771a45202e015880aac43113c2238f9c9a0b34e41478d04ac3f00a456d4c91806a3242b0ec20f044a1b3e13f86ceac37005c2bf56198be6200ab0bc1ff01d558560d481ab006a4aeab09d45b173958460b784989b2b073404b90c09b1b36541478d8cac1f046c08c919eac1b4774428560b868a04141544f2f9e5e3434ad88f3aac130d3c0b6924b0695581e29a862291d323a42404283850611bab02c37f2182006c0ef810506215136a2681deac0714d47f0560185520b72987c2e31d760aa28dcc6bd023d1ce639c930e948f12c425788c6930f46e452384ab1209260eadc893d130e260c09a894aabff25ccafec4b1117957ee371818eabf3257c4c2c98528bf0c841184fe18bf6188a610d45f18423f841dc90048c8319042a855f792aa26b44bc527192ee254c4b786d724e12e865d08952a67f24e499f8972abeb0df40ef55f18dd617b4361911aabdf1afcaf6c6d10bd91d5e2a0875716c5513ea2795d9abb20f141e08f4cabcf430c01d83d497b71ae45ed55d99a1e0efc68e4b9d861e2e7418848938062224aaeac2ff0659573e35e946aab930aac31355c7a1820cb2ae0c50b0a26188aadfc3c12b5d52c61e094b0ab770aac93b55af8a5a5032211c6cb07f2108a9dfc58101060fe49df86caa963011ca5855ad86fe145ca2d8605290556ae4e98a7913793afe4a9897312da3afc48c558992a24a5c4b355598122006a374d5590dd1560e261902f099555fe1a182deaaeb25cc3ca8952aae71524323556980b24aeaab2c6eb0d3d55862fd860505c5557630482dea4fb49f44e95557a8b60c3292ac4f908e5227e7fc92551c911fde3fb889eaaa3516c188554b8b2a145aaa2cb4f22e154ae4a5865f13194e0e2a5916727052d9e36f86568d8b)))) (q (q (ReplayFast.packedGroup 6 0xf442af85610bd6178c2fd91d917251086123832f05ae0cb4139827912020bdc5ed94b52802108423786f10bda09a4a658b510621108658587070bfe498c367850b09e10c0e06b816d065e0b5c196827912020a3c12680330a1201a4ae39401160e1ae43608bdb295e1a8c594428f8a6a16bc2f085e91fc105b606b8421065a0cbc5ea80e301ca03a40328ae105ae019c189805b04e2326c3838e751f3205b49a6875f0d721adc2a2834d29aa18620b6c42101c603a4033832d01ae0cbc16b8bd504e2019464d8ad701ca1c1c12382ab05ce034c1d883cb079e31641818f9d0a1a0a3c00d90c102da090a147d00f051d0c0e21080e501ae0cb41978bd501c603a403382d700ca326c1898ae11cea1c1c30f804b0dda48d434886030c860c0c58a81df22861cda7ced00f0e0e316415582e70c4618fcb02828f80ea0a3a7ccd0d5012a2c0c36488f29ceb09c412382ab00ce038c0728df321a239d26f4d05d210a37a437c90429ceb0ec41e88b9f0a6259b486a8b92993703a407183012baa15140ef4bd5884203941268421065a0cbc06b85352d0a258c9c644919e0e0ae471b442181ae24048e9827b26620cb419782d7092210845ea824704ba096c64d936d006e14e46e395c7160d326e19782ab076243e45c94bd59202474c13d832f05ae1244196824d0a6a29a41e8803700d2571c06380532a8129a690b91ef28f637549a74491865a00cc28482452b8e326a210c3cb01ae09ec19782d705562b5c196933123a60ec4189805b084211a45a98a69047208f412f825d04b61244310927128464b4cb4d92771fde25bc214897089230bdc155827b28b6371c188861f0bf626942759423092129a613d824d1427284c28a861f14d1284e29a91b70c46258e2d596ba892349dc7d08e3308823e72210c32f05ae0cb4210825b1be5108619782d715ae0cb4126846f0c8a1c1c10f958881af035c19743e3a61a254c94b897281b30b34a9140d788420c4c7cc832d25ee5104322813f16160bdc1e58fed1cea52d429d927d23a6240402d8273288e478c1f184390b7a17b436a8963013200cc284824500d2154499a94a1295e124405a81a703c2284c1c787930e4a035c94b80d91151035e06b88a9115a2f54448496384e649b402d840114264acc0d5824d094208b44b14e75865a4bdc17b83cb0a76191493e8b0b2882474c13d8e751ffa1bdca94824d2b3209746e34ffd827e1914800831104c6087c7fe50018c8a0be414b91b720013fb619684211f324bdc17b8fed28a90e1e30b8386a8ab0cb42108f992882373206bc0d701765152a57c0331202597405a52d98bda441ca57526d849a0b8c14990a89427225c50c8bf51425258e0f689629fdb17a42f0832d0b5216b4a2d927d1fd349b41714b93972621d27ccc3131f2f254c788c23112dd3b861ab89449ceb142473a4eb1a3ba0b8a73ac27b23a6240401982452182031c58391b704d9373613d93312cc5371e8db826d047a516ca814db5aa2e46dc2a84c9b818e55025cecee11fda3ac49df8fe4972749dc7f48dc70df2401a56dc5af2a2617b2511d2771fe526b68ea8917806a06740cb800090832e4c00d47378a8a05bc317884111e2285450b873713ed210602d89ad12dd1086210832e8a8b0734188825b22ae498a210c8410842019c03280e901c60c4c788801b0122077c5ce832d027e03940bc809500ea0aac06983b1122e288c05683cb079e49dc2a28dc2944711bc64d491781ca019c03280e9026604340bc80e3080609e406983b100b6288c056923107960f3c93b85451b92185cafc45458a8a00a448b8adb0a5642425cec0e901c6210403380651739326e82f85451bb12106072824d0843091c033806501d2038c072884102661af400d92ed24764aec96c817901a60ec404b8c9b07a24bac15582d5065a0b9c09f82ff08de5a7c26f92d3195e0fdc2104d8d8f4a4c9a358c74b0ede1ac2210cd8d084249dc76d8e751b8536363e287cd0f4a1dbc38e80a11b1a4c9c6e68dbe9937161c13c852f19363b4c0918caf2d0a2c0a420c24710812e76196832f173a3c44a5f484180ce019407480e3065a0cbc788801b1b6a04fc5859681108255bc1714db580ce038c074832f1e220aac196811f05c60bf414991dd1b6a59f42d883a51c9536d6072827901a60ec442a8db507a214dc2664db58796508c6da4ed1a4ee3e5c7cc8ea5277e3b42511ca232d793bb68298eed20721dc478d4cad995a26f4469836313ad2b8603381330d7a2b82788c6bd2c920b8a6dad2771b6932b66568a1d06ca23c2656c35f19593b767888ffb1fd21dc476e4fcf9f9e068a147d6712d7e49dc3a587530ede1c6c04f8dc5051e367a782cf05051e3e72b60d1432a7136d67688e751b695afeb38820caa530a5ca9456bd829e52dab5dc6950d1e53aab31c7012ae95626acc95892a52545aac4ca692ab31bdc2c14b9d85f65924aac81de94730a4c5a88b9c934b0734b314963871e29e43c5917b115226948cc8a388823259c4b48963082256222e2c4031606171455656b982de127ab5bc2cb129d247e18c891ead6b29b423756b3803659260809648ad6319048bb50018c823ff62bf866b0c05392e7fe8e4b089a4002b57c6ed0c4d5ab618f8924ad57162c1f656a992464a5c496511fa616145488f56a7892658eaafacbb50511) (q (ReplayFast.packedGroup 6 0x11cc37882790ba20e2465a8961280a4fb49fe8577277a0aac16682cb2c4a4b2c718438984e6178c48d827708e61bc413c83b10abe158423490d506fe56b428a83892c4a58b4550942f23ba4c4a1c4c24504f217441558c191fd6022c1c4957705c90e262f1855314ee450c1c450d588e6246c23485610abe0ec412285e301321bc413c90d52c4a1204b168aa12a8254049218c74ac4b1f8c64b8073033613e286ac0990de209e42e882ab1fd6022c86a9577a4ce32cc97750d5890258fc86a4feba4ee343c7a78ec51fd6306a1c4c953071225baaaec45b091d338e1d98ce2a9fb0ecc688542f886e2a825c3c2b3170d3e56a178f950d063e32a3bc84b098151ce5418aaf0d022aa29b8c3b31a9133aeaae899890ff15dc9f8486d99d6113c6b5479790f621bc43f879710d907a643d885b10fe07a44364c978342499a5e0c897110e325c45648cd90de216c1b1887e8d8b51dc70f94731c6111ce3628277119a504c49a815308e6246c2f390a6919b4dc45e0944f11992f069b886c50ba2092c23a8bc0a6e31b142f3847526e144b68968398a9bb092c46651d9a9ba254a466c2790ba2476446688728d8b1b141ea4adb8dd62b6a770c95312ee4ccc77054bda8b653f28f9c1d51b292336a5e91f301aa343c4668cf4a3e733346d2802523e6363aa5ecd1d01aa36ba9d1c08f03bd47ce2a091f2a5bf07a448e51f39b5e4b7c6d251d99ee63d1474d88cd1b55318e999890d29792e860a9846e906b0adc1678e0e8aa31b042a846c58bce09dc48d846f02a624d48ec883504ee179c48d846f02a624d42b0855f0bd6178c2a98279048a437436293a318c6145c5d086d329461a8c31791e30942183c8f9887b2a42256a5d0cc6302a654d45d082a32aab429449353a384f2076c5dd8f7fa2624c325d0d53518c6266241ac2770bce246c2378153126a20d40398ba10ac2157c2f38277123611bc0a989351efd2e8613b85e70bd6178c04c84812c5a4e8c5d048358bce09dc48d846f02a624d441a91d98ac2157c7bfc5eb0bc609dc13c824d23b210041f148358ac2179c2f585e304f202641228c7528d60b9424082dd1fc2597ca5195548d8b1b1436093328ca320d43284aa7954e3dfaa18d2771e894f7693b8f4a98bf149462f919aa3b7073c02c430392a222ec4b391db060650eca18491ba7ba4dc413b891b2c494f769b88f851a323e1c7a48f57004a55dc9ee5625a14e504a48dd37107b5138e27190c712354b0e3ac8b62923713fc96180bb12352f067c28d191f0e3a747a485412aee0f0c5e0855cabab02cc055926eab1330c405a5573a2ee478a9f8c52727e20832aadcd2105a23372aa4d43924f955066068432aa6b17ec5945439876250e2a91c2c7055a342aa89cfd11f3e110c7e254bf8482145a4ccc2df13320b9248fc31f123d52be08c86a698b34bdc62c545581761dfa9b8d37104ee5154299910923ea564468c8f871ede3d5c74e8dad07760354aa45455ab2250e67a48d191ede0f044b054018aee306a9b8d371273309dcac8537187a6158413c8d191ede21cc06a933fa13236b28ecd1d921522d7c9e9860510954c6e293911ca5674e64104527daa863d22938d5431e5949b600b8e74a4c31b3cb1a4efd8de249825c9cb931df92c6e58d9128a4171bcc88351f78aee29c286ac5172ae6162a842d2771e91410eb5381dea00b101c066925ea0032d3c28b4ffd8a6647ba7f6c5cd019d3e7618c893890e3035443840cf819e09b27ccc32110dd3c2e94785169cfb0e540e191bc9ceb00540bb91669683003c5a04de9a90643b269ac51f0a4a3e4264dd6490551324601e83a298b316942324bd5859a3cca5c9c2bb1eed11868b3925e88bf442c22f84610a9e16925c8c5b917212d46b2482a695c3100420186c926352896123951d121a54d24fccb5d0801258e483933e91e7231c46188fb11691cde5b282a90a1e547230cd20b035513c64db835713c11046a779121069109a609f9625161501b603680d786fe0cb2056cbd7077e2f92036c06d01ae4dc4197806d05ae0aac19680d700e209c4072940709e202b412684110a22190cae0824328021bb4a1c866904d1104603882790ad60394931870708e24d3461086bb17262c0c87c40ad80e214d420880ac89e301b456b832d01ae01c413c856b108a11d497b8b53070a401473e844520e110460258962815b01c413c938c80db0cbc19680d700e203a40719407062602b401a82d515fe23cc38386b90d9201b4a03803500e209e42b5827101ca32442388f0b238610442788c20882301c413c8410815b0cbc171832f065a035c18982fd05f602b22a2ca2d14f22832056d44700e209c40729407015a00dc278d1f72ab6143495440ad80e2511c15582790ad609c40729407015a09349e894cb048616441c2860309e215142758de889e311d46f440ad80e2038c07481df288e2114a0384f10c32295c0568177090e214230cc07104f21864b3e85448c3301c4072805b28b24aca278c07108ea13c4376967d246913c6038827909e215162b583851a6913c603880e301d2077c13c8545090e13c22a2c07104f255bc278c56b070a2b2471c442192d625441ab8942860725ac1b188ba82db27e41ad8a2481af05b413c80d7065a0cbc16b8303048e1084278936d006e2f6ca00806889e3091c12282ab0762) (ReplayFast.packedGroup 6 0x2776123890d040a11a42b58cdb28461fbe93b8fa08d630b4c37686a10cce1ac4ab787ef1c9523ee6b18d39087e34fa358c2d30dda1a842d89177048e1ac419648f3881209ea358d1a5246a09ea278c4f108923fea278d075201110d625184af13b90b4e16988fa870f09b413d416d89e205b41b0835314150b4e358838705a60b54b2b844929150b4e171843511e60e1c358832d25ee0b4c25795f885a723cc12383870d620b4c7028a47144910d61c386b11c0a23cc21a8de69c0b3f442248f9e886b0b8c15581190236092c85985ab0b620e1c4798205065a516c188910d1da2545c8bb860d25ee10d417a816b037609ec10e801b07d61c047024ed18442087c95d81bb04f5381685388749bcf091c8fc95fd2b0126b6149832c8d63091c1c38bed12923f3447983130d62379c5ce89ad1e1213c627889be9bcf092c70281ab048e0e1c7e682ab05aa379c7684f099dee29e49cd8f269bcf0c4c84186171bcd3b4670286b111e6092c0d5824705a7165c1694de79bce3bdc8418a791e4e1eac19987510f0e0da2702c247070e2fb44a48fcd11e6508c358c8f3065e16ac2d8838717da3f3447982470d620b54b068df905f64784a3446b1848e092c19682e71bce3bdc8418f270d621eaa4a4c90d2ade25225bec9d30962234a4a4c34b0692181ca14438796fa0e1c479824b215a42cc0d585ab0b62091c197832d08de11d408c811b05aa516c18892ed04f6087410f801b2576545c04b9485129130962dc94a896fb23cc18989730ef357f4adc438791e6091c125859706260e1c0d582d312a62df453c438791e65952169c313131a262c4ad81ed18ce1e3c3bc82d3184a252ca958357070d0b4e086831304fa0b54496861d06c20b4a6f9c16b093129666f9832c944b23ac48691fa92934cc41f6493da7d2252247dc32f11e70814123824b04ea0e4c51282ab064623ec6fc82e3021a23cc35086630cce475c5f6909b115650f2479c2ab10aa24f4479907f12fd23ce25184af096226243d888f291f7289419182ab072609d41bd8247049611bc23a83b11bf20b8c08688fb0b6216ac3508e050d86198c33391d714b2119c85989870e02288a47dc93d127223ec4bb4e47944649dcb3f4e4587aa11d2702c6c10d922aea6fcc2d51646392a6e0c22529f24f142a781cd039e5a9c2334a258b2e09d41378a25128d351e0398e4a944b09bc1c9839106f60814123824b065628946a386a122c6198c97b8e690f723c226a3c8551a8d2896195846f144a366e3838b0b173b2e74ab74d91835646ec3dc4d478c3635ac8049087180b0f0caa14b9d921a2162512c2f916160dc407f8073024606a40b590ad001e5654b1d49ad9e52351a4a4c22529f2582c3674947ad1e24bc49688691226227e2dc8c048d53041c4a3426986f21aa2102c20504d201b41c8839309f226c434d8b588913275c469835d13690816036826f06f609a43b1820524c625240298c0b2be90816134806d040a2a3c493826921aa01b413a8205151e2eac48091d307620e4c123837105fa122408a95431b351cde5ac9259099112263b1837b05da1224ae68a250c050816036839304ea0dec86a82690ec60cac4d682ab0ec609bc9b082751202474c1d88383048e092c1718b230e6e573417682048e6f0dec39b8e17121a1322102d67124ee366c6c88205113e1d447688b9d0f0e061430b836e9b7f0b341658e0d1cba39949df8dfe8ee33e6c76d8f0f1fce1dc47f74d9b9c9237e47028e47277e39126c8cdc11b2236fc6cd93bf1b8544b6aa18e329e430b347904f29859a0acc7954f099e120b341598f289e133f4415d8f0884d309a403650d98d821b243668aba95ab161c56a4963aaa60a92134c269076248a2134d0d512c609a47f5c32300d909a60368963048e09d413791d304d244b4123896304de09d48e982691756016c189922d0a6a477c3838feb21b148b6123896304de09d48e98269245a5a3c43a522d848e09bc13a91d304d22eac9165259921a0a9a916d2f71cd109a62378269161604fc32296a5121a503a896d26507a14356914806ca13749dc8048ffb887e3fea591cb23274139a6b06837092c7258c0364bc39fe239a42229050927b21ec49e898d03d62f0a4b1c27500b6258a7ffc5c90c81036606c92589fd734f4aa18f9e9f2f083c13f819f0332459c788c19f03322dea786d12d0b3d394611286cf0cd2083c13f8225044653e43678015002e48b271cce391ffe39dc2218e509e17502cad18fe5077a4042708c66b093d37962b793f09b931bacb134d8196fa25ca3d6cd811bca1eb46e44db39e8a110c7b64bdd90e62c3e20c8972859306dc34342b1948e2f7452742af855e0b241588e10855f390c1578f0c8ee71dcca5f8b0e983345dc34f482d92a224dc4b5882d11752f062588a789727023484d4b0f8ee63c2a499c5a12292329248dc0fd180d11ce0099500871311cc1c48cda88e724cc2398277282511ce1c4944f071253741c4944f08e609dc48d8a7792a625842348f1092670f541c4c5e704ee564448d838904ee154c23982790ba229dc65a847102a62584a028af118320aac9658bc1191648c41518073172624cc1e08b0e9833149c106874f223216849fe86770d022ca4a864bc18c4e2a145e08db31eee03546904a7788e6246c23482771f2d0e2613b9591048a))) (q (ReplayFast.packedGroup 6 0x187c4e349bb841e09fca57458f8b1e18a24d9c9b313760d544684d6388061004066959493ff47246688513248927d60e781c703450d1617d82fd068a1a340ef4847908e27fc4fa833106ba211a484c90906b6239a64ac36506b22822641cf15261d2db65b686028a3b032428e48f1937a23c41ac89f691cb0d4c4724c25915642845174b6781b21ee41354a0ba3de0f524efc6bb19292726b248b64932b4a5c4ef8c25132920be4b9882f12e90816a9c92771db9007600e820507a62d9a00ec01d271a007434a868f0d3608141258c272a8a282c4e4832f0ec611d24f2c275065d272634a868f0d3614d48ef861f2a2e1b3c23a84f90ec607149a7832c938f1b3ca8b4889942609ea442c5350e0e2c2c2ff93af2a2e16ac2a696ba8fef0b34785430381b2251a135cf2129b5007600e826b065500764f28c83040a15ac85389e51112462c13589e51112320c2b5839304ea0074250820504961fdc0bc8303139616c42d5869329d616d430d88848fef320c444827504d62794102824b00e6271c4e587f71ad637b406a9060938f0074641888904ea09ac4f292f7072612842d885ab0d2653ac2da8e69110b2724a2188851c32271a181c30320c1279613589e51a8f09bc1974d41833a065c0ef49e5990611c4641826b003a081409f86451a8213b42758d471ac612ec5ac89e523ae119a4f2cb590c8a0dfc2c1824b03463f3c0e790b1080627926b1c56b19b6272c4b5892511760d944ee4d478c8a0dfc00e8d4109d613b409f826b048e1a4c25f84b9176a119c1bf8949173a1c1c9309595020e39d26a0cc8308e92226135832e9107220c11888889963004473c4c8386fe0074505852f28ce4634a3d945b2be930ee6cd846e96db1b3c2e7426b84d608145b3c56b2b7929a66578bad25a62ba2135c26b06f60074505852f231a51ec52dc5492be9282e10283d48bb31b7c2ec8b6692cb21541ed482d86fe16c4b41480b83ee53d40754705ad3629a2306c35719610c0e8438d6b201237b406a880a84d7282c2b5870504d60074102832d060618349719447214e1082306c3131876429c4b2823112a10c0e1bf856b0b6216ac349869928b653acb3e827b037e46dc5b69529052e18348538cd1090e12f425c83028e0b0074505820f04fe443413582ab040a0cb4acc830105fe20b43828cdb29be54e2382c19d0e0920b6107827f2cfa2ed4131827a8e0b065c63d81de84d7282c00e8205048e092c52d826b1a820b8c382832d08ea11c417d82fd25a655c2382cd4105c600fc2b58cdb105a0bec17e847508e213b4275870508ce55bc144832d08e20dfc14a82fb05fa2c2c2c19469090e12140ef8603018e52ca135ca5b14160074102826b1906565a135c56b04d6566466d882c84d70cb423a8471168204fc32284ed09d62c2c14484c9044e121c242826a94b7282c00e8a5b097e11d26a0c2d51a73378c1964c3b85aa30b2505ca0b040a0f4a534c8bd12a654f44ba4a0b840a00745348c8305c630ec155824b065a0b9cacc8297052a34e48ee958f1bf6215450596bf258638e269cc24b040a00fc123846928b209ec8bf8d4107a9320e123824b033a065c08d832d06fe31ec0ef813f05fe365423792d30e0a32ba63dd4f5263209ea61dca69003a12f425f846f18760b8cb5a832c987716c42d586990d260b540ce81970232046c196837f29d604fc38381df0a9a4822534ca5b040a091c125832d14d200fc1719599052a0bec1ea852f23a24634a3d917f04f631549a8809720e52fb62a087ca94d30cb4102824705aa2fb413d83d50a5e29a25f6c20504960f54297918d23de54dc9a74a5b803a16c42d586930d32296c5f6827a97e72d3c8c64bed865a53aca2d8263236e0a5ca948b070c1a1c1c57481cd08de334498591b294b7012c524d4eb0659291e82d906108923fc2512c5b122ee1a82304c609266528462d88a10868b077c1a28b5094231a8436193b4941714b4295852120212776aa18fa691f728dc5248415114d0b4e36196b0803b0b4c00e9185003a0b4c47d852f28ce48c42d948fb85a61d8c125801d0356296c125801d03560b4c0fd81a9215a08140fd832f065a046c95d83d508e21c1c10e8e128e0b50cc7f6827a8d6345fc13d44f1981a472200ec2d30ec60b4c10282470d62007447d8705173a13c45f647059bf20a4c38248fb91f62e746a348fb85aa37e414a8293052e392c21b84690ad6508cabd88bb022644b200ec01d065d1c1638294231c091c16a118fcc803b1ac4123801d11f613c43828e0491f72fb47e687059292508a00ec6b105a60814123801d0e0a0b8c155832d10aa0b9c52388fb069631ec1a448fb91f6508c5f9912b0e961d4c3b787a118763c12382c32d048e243400e82ab0d620b4c102824b05ce27743828b0b08e2282c29791ef28f6516c18881d52a6e0e1a505c3b111f6508c5f98af122561d2c3a9876f0f4214841cc8f0493bb0b8c1028a0b048e243410284690ad627724ffc9ff14212776a11957b12c1007619689dd05c62d0415586b1048e0b9c5238a2510aa320ca11833108220074290820d1a721d2c3b795d71e26110c7914d399e562b4c83c4a4796b2475a4eec6b113ba291c5124c83a11a402c2219076948f091c486942289b7516c26d4a2599063f5a4eec2e305560b4c10289dd141711c48e48b9f07a9) (q (ReplayFast.packedGroup 6 0x261c821489b820a07a409a8b5911820c8c00e853720ee0b8c123907f210d07a6082890705ca48ec44d82ab048e230413781050762165c4b984cb03d224344818a2283d325cc0f488c5113e37ea44dc105120e16c4172922511820e540e282471cfa16c417282df020a226c360866719d60c3c8f791eb2d6a0f5a44dc8c1072a07141238e7d0dde0dec082889b2a2e266432186cf061d226e35084a105be165c44d86048e6f0a5414b873691db5a3c467cb752d5123060828dcc916b2f545e8477f84721ee239bc5b12a2e46dc10f824722fd1c16a46834e856f3cdc7c482b71dfd13be16282bf058e390a1eed51b1fe9084e6908d0f0886345a082c213020a1bd48d1801d20ee14dc2d983dd065641e443c43dd8dea0dec8d1801d0a6e16cc2c18b5905120c8caee8646820b216c082429dab2229da082c73716ea084c3bf8895020a24048e9824704f621e41278b59054e47341768cad07b90416082873716ea1dfc44a824b053a0dc48938704853b084c3bf873704f6093c123810516ea22544b285370fce16cca8e83dd056a4a3c0e181cf04da0a7427a43dd9c3a3b0c79f83dd1e610a7629b951d048e0dfc5ac828927220984277829d16a1041639b82130efe2d6408291d3054a21e2082c73704261dfc082887986e2249a082c24710aa2d6415282a3020a4a3c2d9853707ad1cde3bf889505c90abe15794c0853b0a7439b477fa3aa48ec4b282138426462c43c8213116a225416f82e5048e1dfc91d8b232b1522d643c877f126922c67c48f37059e38a243cc89504262dd489489268e0b233c6d68f37030a38a2109c5b10b560ec4109870523462a3c00e907704de091c1d280110ec657345b682ed124e036430d81151b7e390a382c2130e0a1dfe44a85b10b56516c12394ed2a2e09ec8db821f1baa0c3a382c073112a091c3828b750efe0dc45ce8aa08eff2dd423482308e0b084c37683c916ea16c42d5945b06fe165c13d93310efe2ed42da87048427084c42dd59105370ec453b42138426468a09ac13520ee007429b885b2d1e0dc414d83a5001e004c5998247187521deb2482a090b704d444a86ef20ee0dec00e859704260a6c1e480d9128e14dc2d5945b0efe2ed48db846f292a130a3bfca25043e284214dc13520ee165c14d8729928e23b47f1429b84de2252109c32b026b225483b801d06260c8c1098537074a00442d586ef05c6004c90286a109720fcc250824704de462c23482e304fa04d48de829b02aa27e4394885b03ca25b44b7877f1271216e45888c1116a07aca2a472990b621e44358877085218dc394413592de24e44a2813512e1084e83b8aa3112a1bbc512851322c60c8c00e853704260b8a551c01d0a6e0e9483b82e30d26128444a83230dde0dec2cb8013048e41d45b28907113716d44174895954636d41258247003a14dc91d81ab097e16cc19789f52b2e331c13d48678ab22f4a430c89b10c222541aa88669b6b36d44d5d25d00390bce4d589bd13260bcc4ea42318462273a6dacdb5065d08c611889bc9b6b2a8c6da83b1062629da6dac01d1b6a2a8c12385370b66430c6da801d0fce091c13d824f2476508c71d8fb31dae0f747e850d994a2105451e477f817a1dfa861c90d251e13240e184f49b6b2a8c3768247003a14dc91283a505c6004c6da89df0d424814acc827b213739641364db5803a14dc912909b275236d284dcaa30dda44040e4869317e641826dac01d0a6e36d413d507f8fce50dc2638b590b0a49a48884fd79c7a0b447eb45c98b9210020b3c167012d2a8e55186f7048e007429b83132a3a16cc5ac9077213641fc850837103e9428683c82a2a1372a8c37b801d0a6e16cc83b82e320f20cb2843c213121a261c82d507f8b0a0df487a960920f30dfc17e858295472a8c13d5075a66651c27f1d24f1c752a8e1979075048e41dc2d5801d0a6e2a8c9db8db49547277c127832d2b323fb47f18701154541de91d801ca0eb0cbc34c83810d262fcc00e923b0a6e36d66da832ca0c301b41ec5009a012113421f8e669ac710246b14db58b56516cacc95291b69392eaac85b29947392c6515043a012414c805c4471cd5233e46a8231119d402673890590882419a7fdc4ab149527fe668816b13fd099e13382229f9f416c830843f20a12dbe5ac939f13f21c02599cb330a262dba7d3c01328413e8686c84669f3f117422d90429e5714742034f298dbe053a791c37d054131f663e81a2907b147441e84029e27071c8804f0998ea20f2782c6ed24691fde3fb957a9dbb0a4cafb834a9da349b41134325800a0c941d983c115190c9600283251529378e6f181aa9cf30d0c48d4e759c9239b41e18ce69cd303545f74e59838e13e261dcc3b065539469e896909c9706240c58d7e9c731a3caa24c4d8d1e1a546264e19880e45949bb4e158236430c6a04e13a63227d2248c49105960acc70a4e0583f204ca64ac1ef1cb1242664a89089bf724544b992df1161214621988508bb71b7c2ed46538dc2194a6fcc8f7095628aa5aac9cd13aa221c5aa89bc9bdb0cb4ae383109bcf06a48dd900c96db083c13f92310dda13b43498e5124c2516c0e78aad08062db26f1c12301f606a24e0cb9113811e564c6879512bd366e8ee84f105c536566a08b4083eb275444389bd03ea274a6b5c0ab0166006a4e3c68f0d2a) (ReplayFast.packedGroup 6 0x1c04aff882e846306fc13b80c2837f05b40df832f065a0dfc1478888837f05b444a85e90b5a16a42f085e7037e0cb41bf945b046248ec7f4423182da22542f3806d07a907d62ab8996837f0cbc0b6418391c60b920b6c16d0bce030c42a92170d1e1a542a481bf27f22fca0b6c1830a6a05b412381f524760e9416e80130c022acc2d785ab0d1e271c118827b142646dc13682a9039e4c8a118ce7d072a52f415441f5830614d41d881f50bd216bc13b85e11fc24ebc366837f126a0f4453b842f07c507d60c1853502da091c9c6869b0b561a544e3861f03ea468c13d91b7213507d629a938d0c3e1a5434781f508de13320fac5170c7a054c0df827b07aa39f460191d323aa58020c1c16d05ca0b7c07e82ab048e0ec491d80c30b5a16a413b85e107aa47ac48080351e564ee41f889350462276a0b6c1f502da14d446c81832d2a17f41ca8c0304de468c0e18629035a144c2ff86012906048448f89871f0523662f485af0bc203bc98f45fd83ea05b40c196950d2a13cc13d838102da5a54347869517e6060c5ba81f50a6a092c2fe81ab11b218a43008d3d1df523660c18b7516fa3e0a2fed21b07a107d60b681f504ee468cb4a8395038a14d431481ad08de17fc23341f582da07d45ba83b102da249c2fe85350496091c0c18629035618048d591431df517f629a807319624dec31486270bfa300c2d782ed16ea23cc53b888ba61a55d20fac5af0c4d05b60fa85af04ee05b45ba8a851f1116ce047966c82db07d42f3827716ea29a4394816d08d216bc2d944e5950a3cfa0b6c1f50b5216b42f485e7049609dc2f08b7514d21ca42d7859708de4e5c31e89bd03da0e3c3c987fd02da06ac44584e511b23ce20b6c4a126aa13940b64a69a4762eac1ea4a2393aa221c20a89cc942338fc7018cdf1af2148473449ff9ffe59b472c846e93c30d7450049dbab2250c221ac43513c212a44ed49b7807a566a445c0730e522df20b6c88b03d627844df89b702da35f24fcd32f0e51270653d8f08932b0afc5c345e581f617924c8c2792d0925960b58ed284cf0154133494786f658a2495c0b12d2d248e18c8cb89207003cb1e48ed8a624a72462c1cd27151dae20d876a9183022c59f48b586ee4c1a44fc2b31c15220e4ff850f239118b6394862d214921e68f9964a8fcf01ec3f3423580f64e1c8d882348fcf00a45ad473786f60e4c1378dc08d4f4aec0d441258022049230ccca32d1110ee0d3816502d610ea2d9c883126224ac49186172a4916268558f508b0b449c23744bfa3e60c32247c42f0e011166a498328820b55bc21984390e0e098408140cf95aa4e8c17640c38496030c83b810503ea06ac44a8e1703f20c8c1718c8327422d6425f87e7120e5a32061c24b019e030c08281f505be0b940fd8f152346091c63d827b0702123c2d884590dda12fc4ef8b64891f0b9408d828916b226649998af30d8616948bf40c38496041406781f505ca030c16f445fa15a42ccab481a88187046c0fd8f152346091c63d827b08be29a42c390b10b9a030a22fd1f302ce4a2400d4231a4ee3a5c7628f43277e3d0209ac5130c7e520a067c105019e300c11881f52476046c15583b1048e4ad416f81350e6e24d44cc93a10a2642fc22f88f30e0250c222fccaf05da173422f4135826a033a1f5cdb31eed033e11881f5020a48ec08d8b59019e2a4c35c86b7048e092c999885513320fac8f98ab9061d0fae0fc837b0b0e42c40d480012cee0f6a067cb59046207d4082923b0232046c1d882470496161413d83eb019e4e7a1f5d0b3215a059c00d83eb251226621f5c2ab129223cc3808e46819f14348598b59164e0b7c37b82892476046408d90b10b1226640679317061e098c10e848f268e0fac38095911ee23db421e8f44819f32bc8d385cd019e0c1c301458985264ccc4868c630d860bb422fc45f019d16161238b5903ea2c9c11881052476046408d8197098224344cc85850a5e09ec06389171a8256841ed458596b20a249cf8e4b0cd61914b26423185ca07d608281f50462007429b85b30b121614999889520ee2d6430c86f5214221e230cc10503ea08c444a81f920ee092c30c457b841e09fc35342318462249a22fc015045108c608281f516b208c485287b902d218b412393330d821b0c22f857b03f6030c0ea92c88af70c0c998870088bf07d45ac8231214a1ee4082824726661adc2bd4311aa863d42118c72903ea2d640828247049627d44d2831104de2dd444f81fb0d5a4cf421c823108d2117c9438462913f0c44137872911d90c46082824b13ea1ca40fa8b590b2e0c440fd91a30d5a479475d933d05da10e45ba8aa10a6e54742028b5513ae26f41ab89b4913726544c889c1137d1ca6277965925f90c4608281f5049609ec0fc861883eb04142d881f5003a41dc1d2800f112a1bbc12581ab0d2612fc4d2826f0b6216ac2cb832b28b653acaca83110fce1ca20fac105246204146018b751136300c0fa489b920e0c0a3f3c5b10b5606acb3d89a50d3211bcab78fa08aaf00ac2ab4303916a0b1c5e84135820a300c13d4105820a241c09a41e981b2249a09ac135118209bc08281e90b2e0c0a0f4c073026b04140f4801d026a14dc5b7810503d204d45ac88c106460a241c9837b003a14dc2d985830c8e41dc171824720fe1f9c44d845b254a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c0d586970d225512046d23104f209dc046888a81af09cc92f408d94920234a5191e301ae4ecc46b40d7a4621bac13b85af22de0234a5191e3149209cc586933524be17042b0855f0762174433b838923be035c2fd8517065a15bc3838a5908662ddc4c08e4d1182401a4c0c02518be26025bbcd691a76538c62f4b0d84f244c40e781c703b6327c4fa4a498dd616bc04694a30d46478c2b0855f22de09dc91281a1033a065c12685e304e62d7c52484011b812926524837f2c3a0e2416d8326949358b4b1a8e0a8c4b0dfc535961d071102369d3862504f201c4046462584f2189413985af0a9643b492f813b002a48f4352962b2aca3e5c955408d8c4a09dc3758389196a571404685310b7a37ec3488a48811b16bc375916f196a48c404695650d8211d4428d43f10a118962e0808d0b5e1bac8b7862513ea09345af84048c4b02349d386eb0132120431291e3169e48f2460c02d1b65189604688c1015618945f548c18b8216bc375916f035623049bf8404811b16bc375916f04f2391c046921b14264abcab18b0d0da6392c71c80b3033606545bb8e2a9c97391c0468dfa9c8f16bc375916f04ee48c4352962b2aca53fc0d0819d032e4eac3638665049a38e411682731b8211841c483131d7d38e61268b5f217a1012046c1a1274e16bc375916f0d2214c41268b5f0bc609cc71c8405011a488271ccdc11c5714c42b491f503b2382e16d83889bf71bac2d786a30d4a14c4a5191f51b8209dc6fd838915ae2fc44764dfba2ba4d640d54dd5839e05948394dc184f21bac2d7827722de3704036923326da01c417b89012946157c2b083ef29420914b224dc1a6da09dc2d7832f0b7d306613b832e8b7f09dc9188c190da2170cab185c10b7e3704126822d16ea3afa6e0c279033e0664b1a8c9f0711306613b92311b7e37043758dd52946157c8f1962d25a20dfc60c4dd584f247d46e6c071071137062b08b7529c930663758c190a2e58b42b491af0c0200141d88bb1132a49da6dfc6eb0bd936e65ba846f0dfd36d603088729b67149c9594d7d8a66159a69ec90903bd2c769b591d70cc61a724d8c02926b62e0a4b1c9631c35262e9c38963a55a2e123f4c11b007d0d161a289628bbf1a6cb0145a78dd614c434785a70bbe4b9480047e18baa0efc78647df9e6a3ce421e8f2c8ed7262c3ef4647883606f22b6c15b245511f613c807086771bd41bd85fb0ec626c452985ed1fc218a42af86910c062a3c3234163817616e43b540f586421b7c31a85b9017607ac1bc813109a6553c2b6878f0f261e2c39687e10382201c0a8934b010211f407a833b00ba017c0b147df88d22c747898406837b07ac03086e3064206f492041b98c6a1974214934b0fbe1f843f48809037248324c5c6bb0d9211a4a0e46e18dc21b7c4c54c4f83de313c0a64ceba4ee36947a786f91e852e2e13c856b07622e7c5c58d0b19d64db407180e501a609d40368d3d2cda3e1c7b78dad1e923d5c29287b30056265c7b287a321f21c749ec8ecc9a7b09d40368d0b19d61bfa5c5cd0b19d64db4072824704f2034c00e8f6f1b5a3d247ab8ecd005614b41d98b8a9a1709d4ac84ceb84f20f3c2b54cc7876649da65cc27500d932be0f781ed143132ae0028ac12ad62d82651c2790eca2ed41bf8b27235d3266866910e992f14c46554c95a1723e0a644ce871645320e2d7801c893b070c24e4c7b82da26aa180c3010449259e4b389370dc23252605d167181526fe23a8d6685e709e4179489b84f2226c0f781ed137d318e0fb81a90232046c5b24c5b98b64d14b434c5b9c7636e40c38fcc898f471c42584c698773a94abc8d2297ab07dc64c4bd197a20f149ff4bd1a0660eec6b94bcd9ab241ac1de9024973b402482148158baa20525c3c3bd1b95242622e947c891324242444b7d8a8208622a8d4ff0aa12dbe5cf92ca96db4ca4a3b4b65a6a235021a3c271068d2d6e293924d1a8926ce33488ef8dda1a7a472c9b311de0d7c47246e992a624644b686e912e52cfe4c38b3e8d1b50544b04495812612543464347a01a0932048c0910d1a16441a34b55a4d603aa536ca6d224d2cfe8318d532b62407a599c52d20252b7662d8bcc95ab09e42b54ab99e96304c71545298a52146c2919010892b12541f94aa39b5e3e449018f6883b3142c0ec426384c6531a53cc53923bd23bea7888ee94d30edc72b4a138d7e4bc24e9c2b3059a342a259c9d70966274a4edc27913b527fea2782c71e15276e8c4953a923f14ac42948f39dee3f34793908120de227e2bb889e91c71b1c34f48d98e5a4afc92d489983da07ac44c410b83aa042c28e449f893e476cb5c48a9a4ca0f4a44bc89714f222a2134c1eb04d1154634f85511831138e0f984e28c8316fc32048d793ea44c246acde105a235fa44acf23249512666b7849891131d8c19742c991ba235446b86d70c2e18d4164444188823d1a14fc019053e090a442c65f0cba280a417c54119111cde95d949c8bfb0d2456e91208aaf0cb41c4428f84864034046944c8463274c25789d6837f1f8c64b416d82da0a3c0df827707260074118853706f64e3471c84cc87c73f447e284471c750a3e0b681bf04ee00741e4823107220e4c13b938d0d3613e400e923b049606ac34785ab0a6e477c1bd859708de221455d832b0e6e16d430f951713fe) (ReplayFast.packedGroup 6 0x4ce0fb806700ca04ca082c16d016207dc06985af01b6007460185ab020a00d4032824701c6585495d92b50eca1a640dd804b05be20b44e48935195506ee63e8b75195504160b680b1020a1a6c976410582da02c4082869925d904160b680b103ee583c0b680b103ee16bc91891892b3a16c42d585af01b600741388c030b2e48c412392b503761a4c08290a513f21ee4a4494ea8377091c95a85af01b600744ef81bb1846249a06dc0db247610222aacb1b1135102606d925d02da02c45fd8bd4820b2dd444d40db81b6041429c88d68247091495a4105820a036c29c9231035659ec4fa89a5074a09340088013006e2da44ec81230aaa102412084e1958a11ba204cbd5131e06ac34b824d081212844d2967b007e48c423789d90c1e119c58586290c5e2f6c15482dd0e020c4c4b986e109c21fe441b86528aab036c29c83a507be00dc01f83d8881318042fd932904be532a091c539080a10245ae94cb0c024ca2082d21b01b71a9408292250a1a00f406d824d29fe00fc6df812303aa076c85e932901fa2d9444541278d4a350485788e2824753fc35280db049a2da4202803f1b7e04140cb819d021a1284918812306f609d460181df0e020c4c094921912e5048ea7f86a501b609345b48405007e36fc08292250a1e00f40cb819d045a48c4093812304e256743744123a7f609ec35e81df257a08ec09190c11331049e0ce84a124620c4c03680eb1255041635280db049a2da456c94ff007e48c44fa8127020a1ca42028dbf01b21c040368bd488cb0cbc6dc4105a9fe2b6406d824d024e27d43528b69007e48c42028dbf020a1c04b4c8bd500da0b92093c6ef03f209bc04881a2820b036c8b58ad9020a269491888cf08de55c41714105934a00fcb468ab708ca228206dc6a515b245aca7f803f2462068446b92790a3214348b695f101b62984200846f01621c0406c83b108ae4374233956f05c627540828d551a96339c6838d591aae15540169618820b008c945876f0f4a1b7c082906b1cda408478e82bd22b2049a082c0230aaa4dcc8129023202a586478b40db95b200fcaf8916b11ae14348b686a5243a068405894ff2462036c86e846481b710ccb4684010e01023606d84ff113100fe01f824b007e2b7404688c1016202cc08280ab24620684ab18b770a6215ac1d891ef255e2dbc15582db180649bc62f870118a5317e28e838696ef04645b74add96ee0234460803f016204149fd85310cf62e7ca3d856523de2c342a480b1246230442e4870115b9304670c917495bb02cc055930315ba10eca1e4add81622b725bbc08d007e02c4059810527f614c4055867b0ad651ec2b291ef161a0f3c5f88dd5034e2b760e381f9070f09141c34ad98d723042082d16b007e023433d916d011a2ddc01f86a50332067c05893fb193e2b640d0916b29fe02ac05988c124620414377826f0d3e1b0420083d3016211bc86e84672c363c42082cb9f07624fec13d84090e02036456e917f18a604148e596b507a5314e49a832d28612dde046856a95bb09849c14ad9848a00fa428c32f28760cb201fc8c1011a48c4428850b0a1e14bc29886a5094215ac1d8803f033a065c56c80d304ea2e2c1388b772c6a54dc63195912b560cbc31681531b712b66428852f049a2b74137808d0a1a14c444594ff0d4a45ac5af84a124622b6256ec03f10a214bc29886a5011a53fc1a3827b18a6300a445c25d18bd0d1e9fd8916807f02342b583b110a214bc298916b049a2d7ca7f850d118248c44fa8347007e0f3c202870101b221d201fc8510a1a14bc1a389a513ea023429886a5094245ac1268b5f29fe2304918803f15ba05a44454add93ea068c0fc8ad9880a5644495c7012b51222e95d900d04b601621a3d3ef12560d1a428c08d10a22b7456c93fb1906328c44589170d49328e046856b19060f3c428803515b22b7412685650a920ec48f788c1180609ec8f4823b002e49bc091893505564212641c08d15ba2b649fd824d28f62e7c42888c118a6300c13d825d0476328c8b5824d23ae2d7c6414ca3a8f6159433d8b6f161a046c08c90b320e5320e601827b081248c4380959107d5314e04693fb049a2e7c2b5867b118248c40bc888b166645ac5af91d719060f4c38083b108de2c2c19582ab18a649dc4d88fe6990710142048c5fa17a26e413d4ad9811a15942a4856b173e2144460923112ca2e2c8eb83d317162b642374b7786fe09fc00293cb065a56bc5404add811a15942a4856b28f62e7c33d88511182320c0b68c0312ca475c5bb8765176a328c56e800496ef4bb42b5485196ee06ac4c789a513ea59ec460808d246215948f7947b16de15245da824d10a22d7c01f8059080a381495d93ef0e020cbc5ba891096ef06ac4c789a52cf62304046923113020b8cab7856b0aca21442a48467242521462b58565173e0f3c2a48850931f07444c74a4982da15aa4c0c6970d222d3c2b248c1a74e14cc46b936d1182300c0469231130209346138a4904f608f412f9331275606ac3808b0d0e520b944674b0d8d2e1a442fd900094934eac5ea48c1811a15ac9b6853311ae23044c0c16d24762f52460c53311ae230412648d781660e92460c533011a15942a4947b276e4db45cf9231048e0914613888b0d4a45ac9d58b69287e2f544fa840508661c04b46488b96de)) (q (ReplayFast.packedGroup 6 0x9c4931936126c6038c032806722ae077c18288e705ba22848dc48e781d20394138936100ce038c9b1806524c6455c0ef90c1047e01d418282751a162e2c069811d02660d4c6d18f3b1df6587a471d649060a4b5400d48c182e246f2458c113022a22ca450c25b005e498cae082de91375174536489981ca09321aac37506a9225614b813490e30f1443843018d821ae43678300911721a4496892f1686244a406c6b905fa2252330c37509560d5633084d110190d4e478835511ce0d4c469435586aa0d7c4da4477a43e1d4c38d874b21d600a42ba807d07ca4944051847714fd11ce23983a490f328c4506836124ed20d6069926b0082214a3bdc56b23ea0e221fdd3e116f20fec9b945d7878a14840a48541218a1d2c3a690cd21be4c742ae90f30c6e175c3bd48158a6e2cea3f6c0d52b7d1e7e0b695848e7f05b403847038a4244ac1de922e8363148491781b08cb31c6c8a245bf8bc63caa08eccbf023a073463e45a38e06001c54442f797160bda294c0d51029118e03d90cb0e3244649c080a306ba2e12141c531161a2ca20d6c5770aea3ba2091d5d116f100be247810501b600fc0178f4f1f220a0caa1411b8eaa2af2017c48f005e046c06d8da5007e3d3428d867717061d3c88c81ad0b41046e01f848f01b600bc7a68f2d0236300c0828463035a275450d83530246281a0d6c5d51e8900be2478677035a00bc14182450a521754018912f0aee3b2a294c5a110421e849c2446381b616fa141c48f01b62eba017c1ad016602c4247803f020a34d408d80db24623cec1418e2d005e0ec42df8c251ee500be01787a30eaa5ada141c1a126ce3e2c21e8f7c835b123c01f81051a6a06b4918867702f20a0c6d7802b056e3da44c58ecf16d2118c3cc87a30f3e1e743d2871d0fda446405180a10b46168400385030ae214a45af803f1f1619dc0bc847722de12dc36a92b907563d6a294c48f007e106c7b9446380562c241cc4283820a0934247803f020a34d433b81790a52168c40c88210f4a1e8414182b71b56438c6d342838506123c082803f1a6a19dc39f8b690b260254ab190ad0356118c85f83f28a53123c01f81051a6a0a0c08d86770ade15d4294873f16d2558c85681ab1962196423190be8e7f36a47b083bf0baa27ac4cb465987e63d9a294c5750ade0a0c247811b020a1284ab190ad035632c423190bf07e610f47b14463884e5a2c17a936b1ec506b6141848f0236041406d8f871e9214940d684631b5a1cfc0d592b71929118e06d848f1e9204147c38525007e3e141228ecd006215dc3f08f6e835b1bfc0d680db1e923e1c29286ff1b5a1cfc95790b30cb2118a0d6c0b3015618a40d685ff2a950a0e01f81050d4a123c06d82831f0e14a47c480db1e921cfc6d681a122651cfe33b8179056e3d945b489631d990ade03e90fb255a4a4a141c48f056e041491894ff1606046c14186eb0d4a128460195ab2b3a0c0a15bc2b72462041401f8ad908de11d414186eb0d7e123c08d80db0e7d1fe641a8f031c611cfe1ea873f08ce456c852968f26de244239fc1cd038a075486e8c7c856f48c4082846f22d629b2141d231020a1cfc34f86630cd2123c08d87f905060adc3dc88b08ff348c4082811b1806123c35284a12b551d9665891e48e7f0414247811b180648c434f86690d4a12844fc95aa8dd319949394653abaa42cc187440981623c420ddc941252e252a08dc11b05ba06ec25e811b007e041460180db2462559c172861f0d2e1a44329846f2d6a1cfc20480990e921d943fc4409837648c408284bd0ca6300c374847507620aac06d824d16d210223fcc0b1016606640cf8001071209ea3b2d531157608f412685951fda460239fd3e929ae587400b92bd05511ba6b5a89348ca706ec08d80db097a55bc60195910e7d155686e89a4891f300cac8446d9e8a2cb47a041bb820a558c01f8dbf023606ac05580b3020a47b4ab192af007e0aac60180db246206ec00b91d3268e24d4a2782dd28624214084848e8377046c0d581050d4a187c9bf91ed2ac6300c16e80b30156006c122838704f64ad410e82a8823700fc08282ab1806036c918811902364abc50981bb016202ac4dd819b032a57545458389120e24d4117d461286106ee082811b0d4a0b6495790b3061a093499486210c3e00fc1558c03126a06ec069827904e24f4455192ed070906ee082824d2ac64abc601803f037609ec12d823d2a0506ee0829563007e36fa08dc19d032e068408c811b007e300c06d923115b608bc23681bb01de501c54541bb81b6300c23683b1055606ea236c10508da06845b4824c88db036c0828c032462564423a81a107620aac204cceb28610bce28e8402845f467c72283db214e3094a098f6e837756448424105837604142d79231280e01c4071896505da08bc201953a845f06ec082940700e225941768247256a09c412588450b5e036c01f801d180616ac2d885972462102401a8a4300de21e402882f3045e2b142368c2112c10bce150909d05e506ee91885af020a06ec01f8c2508ea0e1482e41bba46204140fb80b113b609c4204960f020a07dc058923113b609c40dd90ad01d506ee08285af01b6007460185ab0b2e48c43b281ba881304142d780db003a300c2d58597246247b43b2895d037711d45ba8554820b05b4058810517aa) (q (ReplayFast.packedGroup 6 0x53da37ec27700d91ba602480230412214c38181eb0e961b7c5e295ea83bb020c0ee46a78a4217548738a708d1b09147064683a6da394c73886259cba18161d995428bfb1504023802311921d2c86682190e9a437c3a987110a420f0c0318a410dbe31fa2edc5d525d23a322e3ccd3170e37722d3d0271ab60ef483845638a5e312452d856280d701ac576804f00a24dd22c4c20f04fe29ec02a805726e9155e0e781c703490eae918862683bb43ac3d2804907f207741d54387870e16247c74387870e3dec2218f4a870f42ac21f8f46868f068435241d78b8e1ba20a5c1d7000a0e1c0a5855703420d1a2abc14b03ae02643a4837f06f601cc19682de893703fc9be434784fe1b1c1be86bf06f64fec06980e50162092c34e942317ae2fa4a588a8283af0e1c1c0837b04f64ba41a3814b03ae1b1c1be86bf03a20dfc366837b007202c4a6c953f00e6560c16f849b0626119c4c38982868f1afc0e491010d7e07241bf837b165e13e40d09279244a2ba403983b10a32499c155832d068d0e1e2ab838701dd155e35f824b2bd913f6660868119750e1e13f820f06fe0dec17b8b470aad052e0a584fd04fe083c36881db0d7e0dec1c3824b0bd9052e9e584fd14d6034c5e3921b000a03940a583c3150113f607786c70d7e0e041bd82f7168e29ac31280050ad62dbc29683b1055609ec1a3c27f06fe0dec0699579126a2a020ced1d5024f0d1c093807102da09340cd8195193e1afc36893fb0bda0bdc0774127848e09141a38901033a00bc1268127253609bc27e4127849a00bc0ce921b068e240403890ad0b4e44c413990f913c6090c6f3837d2b22049cb2345a7a4360d1cac8827b266201c41d891d325d60aacb4d9430868f486c5c5804d04ea5644346419da43605e40cb819d0b4e0d1c0698b8b009a2114a038a8b11d20a0488945a784f201c4480891707020df40b6802f049a13f64f18242897f01340b64127809a00d48f583cf079607ec0cd812722c22eac15584bf08ae11ba124cf951e7e3ce433f8f3c824f019c0268917079607ec0fc803500d2013c028805b1e5a3d2c7a8868302da04340938a1d0492293a25fc3b1097e49dc7a08e971b4a45648a39378897f3d34780809f1e7511b67d889b11b6d108e36c86e706d10d1629a85a7189909467d3806b08ea51ac028804f03f6393a0e0d13700fa4e220bece57088e40920b3c25f2a21052e13f8a8105022f4a099cd210576340a08ecf331f7e193c7e140e384ea0cbc416832c809b32e402640658c0a0d12026cd0b01ca2e2c069804d00ca3d6c6d39547048e3b1a04fc2b324ed01d601493d880cf0ec4aa14065809a059c08e8d0b01ca2e2c06980651b1e3a8474982471d2a3a3c159807b2c3d019602681671a160394032806700b60ec403a8d9d04f209d41238da31b3217f419982b3129a25044908dcf03da319c16e878f021a4c8203ac04d02ce342c5c580d300ea3c0412395471d8101d602682471a1603a4071806500ce2e2c069809f16c23b3c76182b32c3e400c03a818500361af4700409f9a162e2c069809f2a8e3cea04fc33302ce342c5de806500ce09c413a85fd122a0de4099404d9a16027c1e5804d1f0d04ce68580e500b609e41d8894d122a25041288dcf03da319c3c787930e5a07040a5817d021a04cc45b404d813e0f2c08e8d0b01ca2e2c1d88dad01a601342118f5b1d32175428d8541279e3512211d3111f09013674d8f731eaa146c02684fd00522fbc5f68d4500fa51bc5ab409f823a342c0728b8b0762027c6d78dab1b62363c6d281718baa224a04fcd0b023a0ec40b88b8b013e000c69a93e285c34f4c5dc4171823a0ec45c58d0b013e000c7a7846d1e99027e06981711e9e3d3474b82e10a361504014809f227a1c5a170cf451e9e17547a641719a6a4bea0b3c167023a342c07280e901c601940338b8b01a60ec40b8842305c236aa211c0e301d212fc5c584231ee63a847ad8f9103963da2211c0e301d212fca6a84231eba3dd47b583f912d9108e07180e9097e034c2118f6100fa13f601493931a89108e07180e9084612fe9e980952d65108e28d80291a8a4c445f08f5285c336bc6d38ac11b62363c2ea96490846006c04a8da882e3091c0b3c8990762019c0328d0b023a481c5c580e504fa165c0b380e901c6034c655964900360b84b248b8b01a613f425f82e70bb6115c39c81712b7621da2edc4fd0dfa4e145f7872e89fb3d34aa38ec4897f1bf49c28bef0f323a3c6158ec685c3369c6cc8d8f1b4a4efc9c28da90f32024c3d290cd22b2305422b82e70e71059e74d8f551b563dcc76585210052013403d820909fa1d2c3a682530f4a433486f9159182a4f8498487810bb5047645080e500ca03a4ac980e304e2498c28985110a164d849b18d0b00ce059c12684bf224e555c09b82e1023a50bc288850b2d7620c2170c06704e20b8493144bfac92238c4208b5082cf019c138926302ce0b8628583a482cf03a4072827126c2019c931854f00ca4d1c45080e30a164d8c17088e302ce566c12689c715650b865c580e901ca09c41e8936100ce498c2a78065268e4d8c44d88a12b26038c20384bf0d4e0b8423795c10dda2124b5546a781ca03a4138926311422e2c1e880652b26019c9b0854f097e4d1c9b1889b01c6101c23791b90d4e12ecb2948a181d2) (ReplayFast.packedGroup 6 0x14170c3cb079a0a04af78537156d0a0602693fa83cb1b4400286bf07020dec548804d079a12fc61b40ad8a5a00ac10487532a861d3c88c871b0e9643945f781e51c35001617080ad050231ac0568c0500090a0600283c1050213f4240814b15d6599c5614281800a1fb413f40ad815a0b84002827f2796092c140801d0ba20c945528a6f105e2a52192c00505c202b49e5873b0503092c5e38ac1006223243a987a11776083e28f8c2e815b0b841ab80ad041e2a94002827f09fa1fb4635420f815a0d5c002827f041e0df41c0837b09fa026412693d1274a0e24140832504f64d0c06985a315062a444ca9202864b147c6028a8314ea0d74548428184fe2aa42dd8bc8815b0b840028281015a550a140c00505c20d5c14084fd07020df404c824d27a20c944c7435d830a26c2192c37d26860d7465d8be917520c9404f435d86f601b41be934306ba2ec45c482ad015a49da1aec37b00da0df49a1827f132a1b642fe93e518a22f1c92889b105d219dc0bc835d11bd1b6601a8b9524ee480c4d883b101a605e47d3811e8bfb027c1d883bf188a480c4d880d302f22d0498a44fd932623a21abc2e1000a09fc1ab8749090200c40a58ac315c62afc5738aeb049a0b342a085f3045a200c566435785c200141be838117964f441ab84fd197633145548be90786599a27ec00509fa17f49f395428bfb09fc16582cd198217f455744fd800a253c93b87530e9e4f9c38d911909fa31441e18a9089fb09fc03e857521f62a6c8ca84fd0bfa51ca1abc00505c20dec1ab806d06fa0b841bf89f90db24f946608be50d02494236cc37f06fa27e40029277000a0dec1df959117750d5e65d8cc517d2599c192c3bf18dd0b864d0827f06fa0dfc1bd82e111d22bac5618749157e0aec9d28ac105be0ba446589a9134e0d5c01f89ae85c30dfc1bd832d0db2001429682e115062a0460f87530f420014192899685c32684002837b13d6179c126959117762f2417087b3176d1cee1bd806c8db3016c00283252a8507960f2911d0fa64e0470d8b85096a1b6461e873b26ad27ae1c0837b171609ea4edc3b1113526f62bb888e934302644c9c14b090111865a28460931f0dec4c791429323152c6f441358b7a170c09a963680a7014c57f804d23d1061e0c38e411b12062c742498380da0e44000496586ee18dc995496384ea28324aec67f14a125362ba807d232a4ab454d4187830e06240c28dee830f36f40c38fd4928358847e5492f83f2068a495cdc3030a3e6a490c1e713cd2456b2b94630896420a481c3b121a923de02680688f0339d476f8e75078a1e02478c8f1078229a2478cce319cd23ae1d8856a91cf43943b785f30eed238ea9d923112750bfe17f94f891a7497c1ea48cd814e065486092d68b07145c8bb85830d452316a4c83a50022004c88f489f8a4e227a047c08f0a3a0fc245bc6ad259921de0e8887691430054481458d944250920d7c527035d059e2c681668adb149489b44ab895615b2366c6cd181520a63768828901b1b2440641b380aa06ca247c313091d19062af864091372e2c038483d806620f244cd55d2a01224e1558b66911f1494786487783865a9a438c469118921860078f2a908b289435245c5839e171223fd5431b490e8623f83a12695210634d8e3c9053199ca874817807a43222d9c3f30b660fb2409c5e717e51fee5e88bcc8dcb10fc67440e38b5e139c00e85b1244a0c4c4b0816d020a09d445e87fb02da041445e875f12e6038c41444e792c205b40828275009a139cac886e5117a0f6c3fdc953178229dc4b946e582da09d4ac882470496041402680d30b62489462a91bd22863cbc08a8e1c89cf25840b682470496041413a804d09ce0f2462a91bd2286564479b44e78aa625840b68271020a09d42d7859709ce2dd40398b6f0e52234c4ea89bd1326079c91b44e78b6225840b68991048e092c13a80d30b5e15945cf959123de1524273868f0d2a32ac30144e792c205b41238b2705be59f46448386894b09dc13a889d0b2e28bc4d591a3184a139c12584a1234628b437288f718061ec451884a514551b968d184b11459139e8d18a2d0dca07cc27387fb10564d7c13789a0901f0afc93b478199de0efc6704739804600b4673472f8baa306a046c1f324ea0232312c5210a5a3fd22edc86111d6106442345a38786147c2d1457d9ce215f43128e528afb176c2be83c91d011a36011820917a61d2c20a8d8c8afb176c2be856a88f311e486d45db8d1a176c96d8cf28d1b176c3978cf2895b223c96383a4835f01f46a281af0aea26c42568b5a8bb71a3474685db048e38322edce8b22561d4c38d85db1b1639c406a80748d1b3a2c2ed8d8b22561d3486f8e710d070f1435345db8d063a2c2ed8e708d07092c1228e8d280238322bec6831d1a15f467982790ba21a346c5801f250608243a9874f0e3644647388b8101aa05e42d0867704ee2334721468d8d1a1a0c74685770afa33cc38bc5d118351a0e341824b1b151a0e2be8cf304f205b42f38e8b10e239c22bec7391cba15f44bd86831d161c5c0298dff1cba01042e88e8d0f020ee473847818a422904407881710261e943aa911921c22e0c89b859f07ee362c732856f22e91ce672e857d0e5f0f2c740471784f239742be803700d115f672980310d063a2c29085d10afa)))) (q (q (ReplayFast.packedGroup 6 0x10ca47cccdb0af223e20d1c2452cde068a1fec1f129220ff2521d1a304f5169e9d385790b4d29061e48325079e0e22140cb6f0dd60a02512c527249a082227bc54b2aa21c1c0e2847109ed1b966ae857d0dca33b2510c57f08cd00060e68000919b4abcab18401128e2102002c0051199204e002881285ff001417f4583800a160a4c1c0051305286e0028c9a942700148dc4251800a09421a2c005068901ae002806a8ac700142b14473800a11ca204c005081128460028b0c850700141414981800a2602503c00518c50196002806493d70014ae7458f800a163a484c0051211098e0028262851f001414749c9800a3e7a4d7c0052b1126a60028ed089e3001427849a7800a36524d0c0051b3526560028d40932700144e44899800a22624c7c0052a89247e002954092370014a9a4917800a4dd2474c00524c1237e0029500919700145a848bf800a245a420c005281120e60029648905f0014a3e458b800a162a3f6c0051fc11f9e00295608f7b0014a564785800a535a3bfc00529f11dce00291668ecb001496b4001800a00023a4c005193d1cee0028c8e8e3300145bd457f800a15fa387c00517691b660028c8c8da7001460346d1800a30c2363c005181917ee00285fa8d7f001454c46bd800a2d3a346c005166d040e00281028d070014545466d800a20e2302c0050da5180e00286bc8bfb001430141df800a077a2efc16d0499175e2c9824c8b9b0014a3f45ad800a34f22d4c0050dd6199c5a7427f889609fa2d1c0051726090a176c1eb24fd065e7b890670c9e418a068c00516d603446464097800a092c04b89f5134a0bb42f485e104f205b42d685a9080e0d0496981fb238658ec5628470819f0cbc1c4409788da0bb42f485e104e6092c123827902da16b42d48277019e00148ae840706824b4c97781fb23860fb40cb8d4108e2025c70a813f065e53e41c440cf84f205b42d6915d08da0bb4139824b0b5209dc85680cf0682168c06680c92a0a11d42e6832f16ea4c2c45f40cf800a071c0ea824b25a6033c2f4910104f205b42d6915d08da178413985a908e218f42e681190afe119a2e6c1c704ee09e43b28b6b065e03446b1838888db09e439f42ed8b9a07ec13c816d0b5a0e7412592d30bce16bc13b81790bae1d94176862523b211b22ebc24b0b1a09e40b6824712c20aac13c80710bce05e42eb45cd8b1a09e40b685e70b99175e67e87e72891173603884752a31168e00285e90bc2177a2c6c27902da16b41ce43418f7a54ea193c9012a4d097e00282d501fa20342dd832705f60be45c98247048a27942c6825f0b9a15ac5cf83b10f720d0c1a095450c061a7c545947b0a3214cc2eb8a852d3a21cc06a85a28baf2a144ba969d19b237443468d968b9b00142f18e79166d163616a89e50bd60e4c5cf877f04f50c9e16a858d07260c9a2ddc391065d097e002823904be246a2d1c0fd101a16342b582fb02da35d42d18b130499168e002867b048a0d0c1a08cd9169e180c0ef85652a2250b41ff8d4d1ab21ecc6a4458da17616342f18b9e89fb43cc9a48c8689cb14845f644818c3e188428b43cd96ea189c27243b98d3a199c58e43818a6a1804a9785170d1e1a54367437f859600b43c2437d856644ea1bdcfb9087a3e6a1aec5eb0bc6179c2df8beb080e00cc0e7824d0ee642a2192c5c12662401203ac3251c7e072c71990f7064a38fc0e58e331af201d49b68cde80eb01d47208d450ea61c6c03a8e411c6e4514003852701aa214c1dd8e34864b38dc1928cdf225601d4720874d21be4eec71a43578d064a646a24325839638cc01b8bf91c75072e0e58e36850f1494143429f8a2e090c336829e85c32de49c74281800a58b213fc4490af9076e1db94d0839301d40ed8e3f1716337c720852704f2034c71a827f1afa37dc0e48bd284ff076c71f8b8b19be01d4720852704f2034c1d88bd31ffa37da0edc27f19be013403a8e411c6e175413c81db12d109fe06994271c69079629983a483b70ee471a407580ea076c1258247142238da0edc1db17f638ca0edce3700ea38fc290824b1af2091c701807b077e4bec069873e80eb38dc03a8e330397181471a4075a6da072c9748cdf1af238d471b80d500ea012448f857c80eb01d49b680990792072c2f3853702da31545ea81db108221520edc4a114ae038c8ff939f0512491203ace370bce4db466f85370ace37dc0238a331af2072c01180d500c61c3c38c8075048e380a0e5d36d039507460028345192d072e66f8e3503930eec71b414b8b9a09ea077d2b107a9001635f86d1000a03bc0a581c924ba49e496041c981de4b6c002414b800a4e9c077c00501de4e9414081cb03b60b840f282ab0296001413f837d039207441bd82e505ba183c178942304fa2bf45f28a830bae2f5a140c1db2bde0a020f2c1db03960794170c0050d8e1afc88d41e58396076caf7837f06f64da49fd91af016232b45d841db83964ba400241cb8396016c61381cb00b645e400286d10d7e05b42f680ef879203ba0e5c00503960b8454a41cb800a072c1708a6e83971b441d8800506fa1afc1c081db27a2091c0e583cd0bda0a020e5c27f151a2a440e58aa883b700140ed82e11519076e00281db05c229f20edc1db0da2101c1d8800504fe1afc9df81e5064a03bc1e492c1000a14dc57b8bac864b) (q (ReplayFast.packedGroup 6 0x157c1ae84131d6e3fc480e8c150eb2253a209d65108263e622d3c5e3062609cc24784f10bd6204c549893504f20e242d3855f2b5a3e641c488d70ade179c2e887330e8203543d345a786262a4c49a821102a6504c2b485490d7a194c7d585a689e309e42b085331b99123e2f583131526152c1399265102e123ca0985690a664492247c5eb0626204c549881723865944139893525ee152c113813b064a06cc13c8f990bc6123c2b087bb132a13c43f684131f9d1eee189881d05c9104e20987ba903b123c3f648178bd60c4c4098a93126a152c13982270276005c0d985e30bce123c40b8561103a1fb418982e4903b265424992ef2b69205e2a58227002a571491e8bf705ca090c4dd824c902709dc5ba480982625112403c105255d1fc634886970bf90d460ad8159142e27dc14983508fab1b8c0a747d182da0e723e7c1f317fd0456089811511a118562ba8209144a18543a547bb92aa517c4bc4051809e01444d347a7983637aa3a1c17703bd1d0682f8a711bb11cce66a8a711ad11c667fc8fe5077634fa23bcfc11b6e11dc7d844939132237c2bf924508b6124a367d2bb0e311ad61568a0f19490d7e088835f00e917e613a82d7065d16ee367822682cb00bc2fc86210a7216ec197860105460a9c0b2801310b242fc9a1923103f21bbc8b9898304ee5ad41e98c25178516ee01786b5256a17e429c86210a6248c430085bb048a364425e90b701fa4bac30080ef2d6a546235ac169256a00bc42882451c2d1a3e86384e88bff1e04165957a8bf3180431482d7005d161e868801316a503ce07989648a0303cc99541b981e606e2134c0f304d11356079916889a703cc97f44d181e643ba267c0f30e8112de0798f80888b03cc9ae443d81e61d0a216c0f310110f9e079873287c303cc35a43c381e621321dac0f3100d0ebe30f862116b90ea689a94a486fb0f2ca7043459ee23e342ea8f8a856f189c13fd23108e907d6b2b891504fe39ea032c06506e106d629885fb0a2d03ce61480f318c1048e07f857b24cd03ce0798123180206d42988c6d076a29cc3d283ae836b03cc60081b5152e07d41da82f718d907d60da8a9703ea1e943cc83c2836b0adc09181b518ba03cc6008025076e0ea43d2879907c231b49d7834506f90f860798c012ba20ea20fac0f31802048c2678a7303e90f0e079938518010ade0798c01056e0f3c6368a730f4a1e641d89384856f0ec409181b518ba03cc6008a9707aa00941d487a5275e1e6415b837da33631c215bc12304a31a543478812836b03cc0da8c0081e7048c9d980f2836b318421e8445036a12dc3e887a704a106d60da80f302462e6463282d9291d094653984cf01e6048c53f8c6d079e4bcc5c5825115dd07d65a592f318d903ce0798123056e06d40fa8b9901fa180416c92cb18da550c1e192eb152d07d656883e718e207d4091837d01da03dc62e850107c10df656883e718e207d409182b7036a2f64079852506fa1d2c1f087cf085a297c62e442d89a2134caed43e7885a0f9c62e442d8f7607d21f3c2b703ea2f6409181b5115e2e6407984d109a603dc2fc842d0faa1d549bd82db183e2ef20facbd918ca2b440c580f31852207c0798ad109aa134c296938503ea1e640038b34856f03cc3f8881718e20adc6368c2915a203cc01583b50b0d0ade09183e718ba2b44079881718e214942ff802b0a624ebc33b86910d2e1af45ec8517030a262c15b8b710b26311a40bc3e718ba03cc3dd87f1889631923ddc1230a6a1a6c9d743e7888a03ce0918c010a7203cc1f343e187c2311a3d7c6bd0ad118ae25d816b03f606921f3c62b024630040da83df024614e461483a5006e2a5c1f381150f5e31843aa83c9218a31b21f0c3e115561eea315c1232436300225bc5f901ee30721f3c4d509a6577a091c12307ce31dc6388ad10a4612dc3158c5d0fe2300422793f303691fc663b812315a242642998c6d102e1fc40da481789aa31845308a97185247c4af147f182462b4425b8c7707ce31c4291862b27e63172315c443088e300463081b5007649e453081a107622a5c614804915d220722bcc0e5138112de63283e718e231dc21f8449089a31746008c61036a12dc5308a96896f2d1c636802329c20ec46148b3d1fa61ebc155890e82470f9c63b8c710c563194091844d0369048e614857918ba19fc2248c0118c213545a384b718da048c54b462b98ee0f9c638857918ba205c60087f1188e18ac5cc82bb185249dc40fc3b114e91fc626a87f0902f15e462e88c5188e13545cb87bb0eaa1c742bc8c5d00521fcc90f8b4d102e06d22bcc443180231849d48a6118da15e454b83b1225657cc6144817855605e440b47f1972e1eec3aa852315e9133e26a84d3285512de07f84d1099e207c9758179055612dc3f8921e9507451c8624a81917e47522c3c587233529f624385ac8d8f1b1c27891d708b612142fe4a75876a0edc636889b152d161e8a08b3c87cf092c5688bd914ea31dc53e816d24ba1eac3a58247180243ac3d2844316e231741f38c470b0e4c2c88a8c2914ff0ea454b4a7d82da31dc92e8c65089230023f8c7550fe129d663b824b048e034c568852b17de2dc2539c3b516790ea626a84d300920edc1d4428d85d20ab41464a6f95e6232a535d5431a1d29a64cc82b485030a043134a5b94e6) (ReplayFast.packedGroup 6 0x1f143e387a5103605bc5bc91391a9905be89c901882833edc7ed8faf1a660fe42ea8ba716e5042e8b68447048a042c820902b20f6358432c8ef4821706b407d8819021646547e4410b835a17548a640fb81f640fc8148d5f03ba3bca07dc1ad01f6042629f86130df503ee6a190170b023b92041c1a1011a4264286916d0a324874974803b21a249e49ce873901b2091406d84c1116e08343a587530eaa020c96780fb088e415480d81ad0c2614fc3a340fb9cda399c7038e570a7e2012041c57d1ab2409482c8049010503c606d84c0811f1a041bf408381e2111c006903d01063bc2046c141016203ec0a084bb21321434285921d007643440b7808f011a03369868beb120d023605b8245121a12f425d84a10132033413b827317d61e5404681bb0f2e3214271895a819b0914066890d112612f425d8109018e09bc13284310dee26844674109848a243444984bb0342128404c810905ca222a084c4bb097a09140ea80cd2c5e243444981a109420264085817d0b9e0bcc08482e3111505f620085fd0812116c619410b87261bda066c1d509761924360958c811f00ec07d816f010a0504122890d033212ec0d090990a1a1464285921d25d2434493c83b1273a0fc404788c507fe0334085817d2b6a0a8a0bed33107ee0aac33f822b085e2f6c483817c8463294420e8a4e82fb1ce4106874b0f4a08c415a817d088e4c9c75c42b5a0aa406c5bc8d4e846339b46738b791cad05be07d81410342245c25d816e82eb0b94171883905f60aa20b7c55508dd050607d921d25d200ec8689279048a052c0ba8a7b016a2c4463a816f010a243411889af0b5a21c4650868902820ad417d837105c6122438942b585ca468c15a83cc846313b426594ff15b2251c1014175807603ec0a590990a1a142c90e92e921a24e7406980e101ce08c40e68aad090e12340ba827104ea127c112959911960dc4197830d16ea2b6415a8f2e846303ec90e87650076052c12290d101ce03840548275121a430450d837105c60d4c389414b823e1794af080f90ec903ee01d814b0462047c07c80fb0eca31d2118c14b244a143c286939d24f248ec90d803b02d60d1c0cd823101560bd48e480ff0b5a115c234932d0a3a023c1559257296a1c046c090651aa6418c80f948119490bd60b5919109321b0435b86c3248610ba118c16b01c2039c05385ad232259ac24c414ba4f2092c122890d029609e407080e7016202a41388275273a00ec84c90d10a161434352823105ea11bc27c86b70d76125c20383f085eb579c58586bf044a4112118c50f0b5a040c41786a905e611a422d94b30dee21da0a5c245121a092c93c939d0076052c56f823114f602d463a816f2c22515c04292390c0e52d486884370b5a11a410187010722224cacd84b3032d08c60a58adf048a2434125939d007637cc17a816b01564dfc3569257034e181ca5a90d103f21c04449846f0862006c45087c905ca08c40cb414b81162c448b2937f034e07e484c850d07e23044898814a87770ef41dd8e6c8e7f3f5c16582cd0af91cce01682cb16711cbe2ea83c5145d1a9e6a292990d4d1c4ea4b80748db7044c45e467f98ea0a544fd44d3a1b222b2252d3311ca10f0e7e083bf8cfe3ef20e9ca63080105fe3da911c82e3149c4d840458eda0f0a021ce250086387c0b88533008a42646bb4171808a35dc0218e1f25d2010c70f80451aee00ec1cf80431c3e05c429c8e2d1c5e17540228d770db6337412280231c021ca443f4171808a35dc02190991c3d01160b88e2d008a33742528e2f262238820b8c04519ba010c9b68e1e808b010c70f80451c5a4ea47144045808a0d5c71740458a4239a41238e008087010c71784a519ba091c1258e0102fe35da021c525008633741e093d72305010e02280430baa276c71640458086175471685d1270a49dc3cc82ab0f4a01146fa81711c021ca4710932707ee059c1404171a70a1e7488c82ab0086175471685d10e52598433b9210808b49dc2a591710e51010e0228e01008609146bb40458062010c6bb824b1c5e15dc022888e808705c466e80431c0205fe03d852d11f9010e0b88cdd01aa0f040218e2d2b5e4e146fa87a31c3a152c38e809f2cce4a04707857d266e388a0b8c0431c5a226c1e78e28813b0aac298867721ad01161d98e20808700ac1cb83bf041e1e7488c8043094a38bc0e981711c023874408888f227216842be856f1c4619dc04a825b26c2498c1218c431061010e57c8cdd077e147c06a8769041e1e8c38995d3000e010c0228c4f03de02740bf84d282e3387c0b88df489cf1a145124171877e05c2252c4bf1c4a25ec70f87191c5a0efc4bd8e1f094a139c43c8e1c8e332e2c39f46db879638a232ccb7307f21edc3d445818b021cba277c4ef2ab5194e38c83c126e1169e06a85271706214c3a980070cb1104e32982e5244a1434a70803d0826169a329d3a905ca48eca5a8bdb244a143c122848fa666123c4cc45a787620b9408c8c4104f229dc2d3808f226243e42ef45a784f20bcc13985df09e308b475f448fabaa02cc4dd90d105c9104e1898c412b2102367cc9651261a1e5436d808c86bb4194340906684230c4c2f58a93126a123c0a9821105ee0e241e48470842317ac18988131526470c24784f1126a08440a982e704f20aac2d3889b26da))) (q (ReplayFast.packedGroup 6 0x3d5a0b3cf6f035a34647ab83b317164e143cc87a502ce09bc8c592651d3a4c9c1fb870082cf0e5c0ee8f6f035a34647ab83b3270a1e7488c879921ca42147c38b8b04f6093c0b382451d9a3cdc2bb966106b608ca0b3c1ad1a322e2c13d9331049e0e5c0ee8f6f1eae0ecc84282ab1f0e36b41438ecd02ce0a0458d41dd835a1c6468c41bba10a44bc15582b305961a1477f8043291e3e0a0d6c1ad1f0a016c076805b2a9106b60d68f871ede154c02d81bb07b61bfc1ab933e837706b47c3855300b61bfc7b795a500460d5c8958dad0ea61e848cd91091e9106b689f8f6f01aa091caa38ecc82fb007c28d83c50a51043e0be816c81db3dbc68c802301da09141258f371d9a3e1c0878f890fd61a043a791192cc1043e9d980ed821e36b40768a491f0e3464a7d85a6821f043c6d6816f8dfe4262087c2791a323dbc06a887281db3dbc68c80ed1e920f0493e40ed9a32034c0768ad502de3e12076cdad003e034c1d885a71eae3e1c024824700c6533c7668f370e160aac165810f008603b499641978b2e30e20becf85009a3464069816fa84e3d5a0a5d26b2a6d050655c8c130881035e02b95b3026e04fc06b814b028243fc7fe8b9f285d035e02b80d6829714c402b84d68283152c02b925f222e03e40ea81c504e209cc3cf824d1ad627aa083d1af0652010a07dcdb512c103c63299506819b03f416a932c811b03943a4408794c24ea41d883df073e23e41ce925d0ff6004c286850f0872021c04695e508e9023645588290c2e4ce420d8a50810f004c21c801107620d041f888290106185c2694083802610e4a5a8efd2956020c2768a7c810712749424065837a254a010c10728c9001601d90d1273a020c00280fb048a2b940468065004207140ea8bf1247648941a380870c06143428782ab087245b420180cd0156571a010c0f100ca023401d80fb048a001404190d1273a426497480210a1a143c35282ab22da05043688be700360bcc21c8059018e052c066c763261a3604066414b84f64bbcadb4141838e07e402c8d6b0cfe0cb2078c005010600ec86890990042142c0d980f1033607e43e440f183be2bcc0ca80f081f702c404140f1a7860b8a002c03b21a200145308020810f0df40104005800a0c0c041939d00760b9491d922506fa06841a3819b02321434287808d087245b420980b1048a03ec900857b12e613e43b186bb0d610016041803b14c243440108413007642642868a61011a45b4868802101060b9408c82f3033601942878005048a1c0427c86b90d6e123a042c2a10c120a92002c0e500ca023404180a704f200ec97490d10d4a008417281952a0a00143b2813d010a1d8cafc8935049102164838f792b39020e01d8085016a020c1e59114810b0394041c08300764344078408380760214072808300ca1d8c86880e101ce27ac072959b05c61f2441c964f06590216155803b048a4e745888c75016a092c04292792132298486884030a1e023403286a50872021c0a0959b06261d8c14d4141a3fe0334380827704050336829906701f6402a043cc75087202d40428087135e284c0ba834f1d5e52d427c87011739020e1558065011a4e740698b3f011a3de48c080e701c209e401d824500ca4e7447f92e921a2020c4c389eb0dca044c7048e851d061604730402180ca023401d90990a1a45b407880210336249c08590e9214a1b6407088890199042e1358b31060503ee7de819716623bb2010c0f1011a426428792e900ca49e4352937f004222dcab7843906e2040c21a81f916ea56aa010c065173a023484c850d22da0194078937f0806143c0a080212d3209e40664021a73a49e403292e921321464046850d22da1a941d884df08d203ec6ae8021021505069bf8bf106e229bc07381fb019903c6039806525d21a940468083213214348b6851924f20ec49ce8b9d0dca008c078814109be11a407d814b0c2e05bc84784b50591052e08988dc8283008c97486a5213214348b6851923fe08343a5874f0f4a44640a0817d029601d42238fc682fb41248188b732115052e34089d68283423c8259139211903c635280f123fe1cfa078c3b109be11a407d82cb05a205045e74083a132143c52d843908ba31d4083876480cb023493c939d0076434484c92e9243a14348b680830986052c264846909da13ac03280f1016a31d44d789b3010a0bccaf880d902ea22f44e789cd13aa27444da85b70dbe1982078c0f111de19a44f281fd06a60472078c0e10076012c56c88ef05ca0b8c334817c80cb023404184c309d613b4264803b0296426490e92e921a24e74286916d007657c4a7f88ef080219a407880b5135e02140ba8065144503c6477866915b253fc07080f105ca0b8c0bec17513264f0c36880592c0903c6a7f80e1124e019615580650e51020e04680f10106068404690990a1a45b428c921d25d200ec868927907624e7426f8469116e48c407d802d021503ee2be807502fa1a0407d8e77149610a452240fb8d02175407d8ce50e06395207dc575149629142cd84291032091407d417d9cc63a246788e5b059a05f2085d16d021605bc8278fdd1aea424481a82cb02fb2a0c5b9416f828205bc826903305960fe4106874b21d6091477c416f8baa05bc0be81ad0e0640620d6c57505964fc20becd4d07f235220b7c5d5083e) (q (ReplayFast.packedGroup 6 0x11dc0c694b689b71bbc2f5867b173e0a0c275856b276e0cb41d882ab05ca297420089352b3a50c2157c0fd2659069e32f860c813f027c157416ba34607e40b587b1012e069a257c39300d90f0e4ac83c312ad12ae41992f504ad0f0e25586af10110d1e49a832d01390bce33d84da814f0f0c7e14097868e00e404b8a65034206540cd84af01fe4d9c16d85af014e022c1798701011a16b41cf8a468b5f00e4257936701fe0d1c04b8a65032a066c34185ad2abe16bc1918275184a259a2d7c19b032a00e425793672a0a1dcc598832d2b8e2c1c38391c8895f12bc19780b102320b6c1a38097032a066c2d787e30d0616b22d7ca65034230947e744af84ea0d1c04b8a65034200e42578c25073e50f2257c19b032a023404b85ac868f306413c8195033619b404b82db04960d1c53281a100720aacaaf85ad073e25fc2578a2c8b5b0f4c87b83d8812f025c0d0846f11121f8c01c8b310336068404b846f09f21ae43b181952a0a1dcc6f64123800a0f5204bc1a103364374091809708ce1ae427c4097812e11d2091c09708ea02ac58c80b10246025c0d083b98ec634e204bc03908d20014058816d0762066c0ca90dd03be06842d78277072616b42c180ff26ce0ee428e82ab0e0249dc04b45af80722cc419781190af630b22d6c24500722cc423483b10162066c0ca90dd03be001405581a104ee2c2c19582ab0232147493b87011ade1dc204bcd811fe5007612680970039162e377916e878f220c6f942ed80c20bb439383c689a71b342694001838a000217fc1cd05fd027e04f87f8892b162c24a441f8ce2107a2cdc0e51201075e2d581d686130754184458d802e21822c1c2db00e6189c082923108de0cbc19586ef22de4dac585453795b253fc35286c72b1914a66048edc895b3024b3244a9807612b20dcc4a90371135e28f87e088230a4c20844d3a1fa23a225fc531142112c650393ee89470aac316446d93921732184c1c512110b065ba893505260c22074c815097e01c4074827504f2435417b846d00b6128c086803500a212c416089350d72191492a44b1a82a25a4794895089471ca4172944316ea3e4c7a6844f0085014602891c488db128c236938c89471a6c34a84bf20fa01c224ecbdd12c1106620c84df06822c0c26f84a109461064afe816b0d8646440fb8341018a040c25080b1143e1274a7944198946137c1a084a1184a170420c86670dd64c041f484d30bf6294c28b84b10b5222f40828dbe89a71bac2d7869c8833134c20c84af895e28c2269c4af1159128e251827909a6105c90744a389a6106425188a689a7128c51544b5a94e12ceae186430c7e2c5209ec8bd096a3fea09cc04d018a492409c813d0295127e05989bb03361b62049c09311791276a038682873b05a41498842834b22f40398496812701cc1fc408383f622f201bc09301da024c01b846912de517c2e54037834a024c378803704f207244b0839f274e0e741ef88f900225794287951f25b2020a0d2c09314c203b2049c03704ee55d201bc279093a00dc2e0930c806f127413c930d006e4ea40e485ed0de636fc24e8bdb000a4cd45f59131085e073c0e381d5118a024c0d29654812700f407f8092893b00dc13c808704ee0a7201bc27910e603b401b8b0f12c103b68c58068806f09e401b936d273203b201bc03707b1126613b8069ab22027201bc037120e4c3499a8068892f044c021437186c20dc2247c341160630920e4c58d03910eee1dd8e56871b06ac1c641c98a6e1f44125824704ea497429b83b1009a038c62a82890e0a48ec9f788bd2286044c0e4448da73a0e22244c52b0a4e41b2243c0e5064d072e16282bf039511767568c151fbd1106391919c886b0c84a624351849a177c8fe433facb627dc50e83510cbe0cfa218c55f2c65107e120834a8827178c0da4409806200a46e140938a3a006c049840487ff00b46c143f9822601d21e6c27926190ece1d98ccd0496347c1228cf90766333468785250712152c2e8911d10421e849c283cd076248f21e6cd0f0ba234841098449089e346c021849b055600c443f43b38712343c2e885e71a3e345468883250f660ecc68990f919f200ac4de8d1e877b497caca85ec8127024c0ef438d8c3222f21bec18b11790dc636e838d0d150d3e31085828653144c28782272aa10bd630c88ba85930b8c19742c399722b92160d67512690a860e395ca850f0a8414342b58306189a150d2db07960a6c96d83cb009a01b413b89071f750a6e8c5806c850f4b6c1e5936d006e43449f5428180a201ba115c20b041f0c64507406f91ee01ba0fec1ab19ae22f20eed1a308e906eeacf816716ea20b40b3959f126906b61d880e282cf059c071416f88ea02720b3c6990d260ec40b3852f0f5d059e1d8925d2829043e35c86c10d924ccc369409f85860b042be409d813e05bc04e409f813a0914766824b1f0e15dc79b8f490062027c0dd409d813a043c1238dad00523e147c38f57165a3dba087cdad005206b468c8f6f013a3e140b3810f11921d4c4bd87a1041e3d220b3c09d1f0a3dbc7668dad1f0e17548fb409fa2463d2204ec1ad1a3202749b68f48813b07747c38f6f02ce174404e82451d9a3d5c01885770766223a04ecdad1f0e14941cb8f3703fa265cb339085013e1e747c48eff223202742d041fd8766) (ReplayFast.packedGroup 6 0x151cae285130506152c13f82d70772009423a427f804a48f42a5827e860f1954a96883b11721f943c483c285d30c1c16e4251ad5e163a0e5c429074106d669b81491c91009601281b503960cec17483b304a24c349988a4104f509460e581b505d20ecc128833b061a0f3401243b3ab3e5642174c33b039606d401285310c1e154c1d9827928f62c0cacf82e887670cec18681cb004a09441d983cd879a528c3ad43cd8dde09448b88701162e032446643b38676183c2a98caf2a5a254a19dc30d07621d8c14e430d836a00941d8860914820f348d1829c839759cc2af89e3082506d60da81cb2ce50ba6657952d296d072e0da91710a9218245cf867b0a6251ec8f785830ce2009417481cb0bf209d452c42e98ec648c495388bd22860fe20dac313004a0ec430785e30bd6157c0da82e912360c34234833b14ed0c3625082790626154c1868277112e5484432430d8bc610041f4803f09850ba633885e30abe17ac0da85310fda4abc30241cb8e024cc413d8401128e16ca012c0252662181c29881cb08c60ba48b8947b0cf62e7c2a485c9160616cc13d89472ce50ba623b8a40855b16e436f85dc839700942988313148247bc8b88549162e07541878f9c804b0ec401282ad05d2072c93b42e9855a009418983b10a622ad484e9276855b0ba401283cf079214c469b81491c922ad4156939923dd0ba6012860707920ec47fb880f1f810ab669b8ead1e1e008c17482ad19321172012c607079e0f241d88463061a0c241d98f610aea3d14012852507321e7488c8ca70b3e50c433b85d105564842186c4770762160c30483c9061a1234add8b6e891b39247f38ff30e663e6a23bc583079e17442f185eb0abe06d42b7873925a20aac9f8446387920ec47ba8ff70b0639bc9c287a30eaa5adc7e043b387923d1401290f91d960ec429291830f3a0ecc6d5908922e90ece2318f32861b19ec304858322ea0e32184c30d0762181c68f809d079234546878d110a4a4e143cc879d0f4a44641848cf50d964c9c68983f721f233e42bb8b8508f619dc2f78b288613152c1849170861b14c41ef877a861300dc1d940eb9a3e2f4c75140d78612123428780eb007e035c23b82a681af03ac287852f29fe2b64186803f132209c412d824d01ae29ecad9448d8a5e143c07594ff15b20cbc186c54b007e09bc4a3925f21da26a400b805707224c12184c30905be0c34137832321d90c3618482df05c600fc23b852f0d4a03ac286830d091a096ca35824c891b1abc00a858925510c3687f848c81af0c345ba80d68613143c07593c30b5e00fc23b82a72b320c14299852f061209dc13786ef234615ac29b88a8861303ac9e1850f007e11dc2d782a72b320c1429786a5061212362a581b304e2269c92f430981d614bc286848d0612093413994b9222d123601f95e088ef14bc0098019002e497c88b8271016a0932075c52f0a1e152c64589b9091a53fc35280eb048a11dc8de81cd15b226cca14958c88ef322c29789b90a96143c24694ff0d4a03ac2b58eaf0a6600fc45482712a4e29ec93392152b3211da075c56b0a660c24075827111511236334897c83a70ec413c81d30a96179c91e803f04e6322c92f90ed002a5714121848d2b325784126448d8762074c2a585e7247a178c13b86eb04e643b492f813b002e322c369832f15b20c320e9c683076212342f195c504ee074c20984bf0a625714375832f065a0b5c27b847483a7074c13c83b10bce00fc65a86eb205e473c63a95e1076209e4038843901f6563a246c1d30d060ec423e848c82eb0b8c0ba82950da21d0a341c5a903a60ec48e791248b530ec423e427f85ee0f7c1c441d38762074c13c93a71b99074e1d893a704f20ec4038912527520ec413c807125f2074c2f3962b04fe1a0a0e9c3b10bc6571465a86eb097e14c40da85a90b66074c36c82d705b606ac45e861906820ee427946d9876214c40e9888906821b641ef83b11136449236cc58307191b368a4820c8d7f113c47844b3896617f235dc07311b6010a358c32f008507be0f7909e8d5f09ec92f95951b7d13966948ea91f7e008c02384e48d5b512c6f046a99fea3ab43a28d368ce31a64338469d950a22c42be46998bce181c0e486958c262582349d613065919c63388c7a8d170e441014689aaf6550a341c277228519fe157826a8ce316b413c89aa893b127413c96a2882717ac209466d80e62174021412382460f62330c4152125194e16b86268c93121434640ed8ca6226c1e780ed0c9119665ba81a48ca7226c1e7829b0c91158e0b685628c932e2c4838b8b00e20ec417b936d2d25190e197809c894f079c253899e8c7f35148959068843b003c00a821d24dd18b64818cda8c270ec466d80710c1b336c65c82752b225052304c531130259ca303c5ad02d9180ea7083df04ea0b945ba92dd0085173e2d6925c8b9b4e5479b45cb84f25a8ca19840c8b5f266415145ad839216b402683d48b5b06b413c885489b715248fe44778dde0cbc0c6cb75013903ae2f586ef061215ac34b86ed0a9606cc25083cf01d606340fb832f16ea01cc39495aa831b17ac2b583cf0dde0c24a9b86ed0d720634ac643098a9609ec12d8350831b0aac2a581b30bd6101c5cf86ef0d2e1bb435c870f09421b5426d83092b32043452e91d7132a561c45e95912286))))) (q (q (q (ReplayFast.packedGroup 6 0x1143a590cd0a56154c4ba856b076201fc040826f04b63ab4023821505ce0c641968f44810309fc7fc8f9b0d02008c295891d01ae3ab402387cb0a06289203fc5b9055a209c8bd825523422f4a022c5d11265002e00182471db5000e7cd80031fee19c400583dd00063fdc2f380450ce201fc7f981bb0ac501fe0058ff90a56000c7fb86711e8a14bc2f391ef205a1d443c3874b219a011433b82bf0496370c22e818b062e0dba022c0031fee181c022800b0ce20bbc1ee40458016000c7fb86710bce0f72005c0031fee002c6e1804500fe02042f085e90bf6581a040c0031fee002c6e1804500fe19c47a282bf04fe3fd44f4874b21ca30d47f38535273d01fe3388f45057e09fc7fa89e90ea21e1c33b869b06da062c7f940458016370c03d80031fee19c47a282bf04fe3fd44f487530e360cc41998f0f26860fd2005c00304963fda001c577054602040058d371f36065c07280451e8a0afc03f8ff904fe3fd44f4874b21ca08dc8d480031fce32cc2738ff280ff15dc29383ff21ca08dc001820d181e1d3a022c00b1a6e065c04080970619002e7cd82a30046149c0d88f4504121d2c87291a9280215dc11985b9046e01fc00387510f0e1dbc86687a5010206046e18bfd057e108c0058f0f01fa01140da8505043202fc12c917b05c23f7a0dacf45057e008c29382090ea21e1c3a586fb04d23fd413f8ff9036a094a134c53f1fbd094e340836d02f2425a022cf45057e008c29382090ea21e1c17390b71ff21a0418b836880170afc11b807f0016001c119877705160a3417585f7008a09620dacf45057e008c29382090ea21e1c7fc868106da05e415341b1804602042bb85271f3606c415582d505b608347878ff911ce1d2a0d8c0810a4e105c04081811b863e6c04b8039004615dc3f582cd0e96239c8678f0e8303008c151938121ca1d2c8958ff504fe3fe43f58f9a810306c404081b51e89020672481811fea06c469b912b054615dc3a590e5046e001c11980812702149c3098853028609a20c0c313054615dc293855304fe3fe416887f30e961d443a790e50f0e44641198f9b0d0216741bf83690b72060464e41b19c920b1c0d8827f05ee2e3a0d8c2a3005a149c7cd82cb041a1d2c87293811b8615dc1198237000e46a486687a506263fd42848ead04a615045be8c3f0c723fd45fe8fdf0c2643848ac81b10dbe4a843df87c10efa0f842fb9308858f392401682a30aee149c7a282c5041a1d2c8729381046e46a46e180071fce0b1c13f8ff51f36039418a817913810c56724802d058a08343a887870e9643341b38463062a2df475642c788023d12153c0391ff20ce4a6c8ff3087e3fba151c2a31ff20a9c7a282c7194a1d3c88c8577232a3e6a19cc1a10072566a153c41f0826370c58c8e4905463fe420f8331088e3fbc9d082e705463fe43f9874f223215dc20f8331088e3fbc42c8f9b0b3a1b7c19c874b0ede4e841e18ead1fd634dc8668bfd054e4c742a1863309a10a9e1518ff90fe61d2c3b790cd083e0cc41e18ead0a822d8c4028d371fde3fac42c42a3883e0cc4293827f268618047fa8e49005a10ac7a282d7160a0a9c1518ead0026005c17382090e9643345b1806f1a6d118e28481b48857104c6e1841f06624d0c13f8ff51c921c243a590cd036a142418c845c883f3c3c1998f9a882f04341898ff904fe3fd42c18fdf18421ba2209c22d1bf905160a281431e8a01b469b44019fe206d417b83dc87ff20648ca43f980f61d9c3e943f5953639221e6c86f00c225421e1c2e705f20af478743b983da04bc43184fc87674fd4b28841728250a8627982a109e90cee7c98d210e063d7a186c035168201ba179d5830dde132a147c0730d3909fe1478275061a181c13f828f0dde00948c58677067614c4179812104de0e54a3d85650cf607140e384bf0a921af48f08b1715f6251c94883f50e02247c81b905f20b63bac828852708f10e86aa18f44867700441838025061a07941e9430d85e615aa183c015002201ba179c277051f56440128121013905ce6658ce50df233c209bc2731151048609083a107620c3401281370abe462c19782ab05ae05cc9d98413083e5b020b9c0250742048409b918b15ae0ffc19782ab0abe17441868671117a044c2098de51cfd04de0128121231614c45cf832f065a0b5c17981c502e50486298812104f22e2c2fc91ef04ea0cb417994c3038a075409b8b5482430e84090855f08260cec16b830d004a0a3c13b841f05560ec49d996c0851f009418681210742157c209833b05ae0aac1d8828f2a7209dc1d9428f804a0c3419d82db02420e842af8413051e130c13b867106260cb497b85870cde09cc278824c851f316c45e412186760b5c18683130a62183c2a991ef173e0a3ca5d832d0e0e0bcc0e6813704fe10dc4c08121060d0a3e29885652b820e4c4c7833b064614c42b285490a7a19eca3d8b9f23de0b5c186868b0ce200944c089470cd250fc21980ed130e35948408ebd1d6a008c29388f30f96093c14743b3883e450a1d0c53123ea009421583a10ad61bc4a0d88ec874310ac1d083412ae90e862b585310ad2144c8fa82772cda0754476433b96de07649688412861b00fc13f42839e323bac828905f113e3eea13fc5312b82278c2098564828305040214025804a15ac012923d03b2) (q (ReplayFast.packedGroup 6 0xcd421e80bd16f2372a0cbc76f159e065c9ed815f017210f20efc5530b8d024617f809103bd0746a8b92af0dda0d3c35241ad8d3207240d681d10c26038a068ccb101a108661d88c9302e20eec673416d82da309210bc46f013908568e780051a550036095812d001907de22784431ccd076e4a08074823f21b469d41038d7e03c2073cf0b089e1e02060c8df0afe116c32440b7829239b2031c0e70eca43043bf4007800e09e41388275123225d44a985b903da56441c28c9c808f0e5c020c6132a8500263068960800f001c0268123009a0024003827f008200146a84041809a00246ac8003089e110c67380471a9d002600380410012038407381030b5a000c10783b110690106003804d024609fc2d680090006083c06981db0081011e00380b1015e5362020d01b08864092004c271000e16b41d880d30012010442994cf28ea122429382c520d204847ba4041800a0134020804700c63ada004c04d0b5a0ec4069800910a601047598063a4be048a004c4890a4e486c7374007809a16b41d880d3016e001c7378ce70a4e214c0248e56800f019c02680b70e7209c42d680d3000e355c6698d450ea61c6c590884f1a96354c4628d4f088e3564868801100120134b0b943301820fbc42489e28013019c026827f07b214e446295370b5a11bc2eb8ac4800f16b41d880d3000e122410488530e96002402080491d6605243b78f55204a088c17c82d105ce1dd478b40078b5a0ec4069827f023e1d4c3888063000e01248108dcb2046146c54f8fa8823f082431f8df0816f02dc033c0670005042e13f83d4816f01342d6839701460934085822d243602da06fc53900e64b4465880df048502de1cb80a3007a09d408f80b7126232b479081f701fa467a05bc397023e028c01e82752a6e315425894232a7e54dc62a84b1118e09e44ba8271123a16e413a895f0dce07b416f884b062626241c787930f161ff48bd84a704ae263405b9616841f0e5c8c385250a3e09fc83441e18c2e46b20ddc06d2865045608a8074836b0d8c4bb41b1966609fc807418ba4623aec33a411f800605c405186072756042c08f80db007a0606acd8072823f036c352811f048a00140c084c305e624341a982d527e60a0a0c0c75f037d047e06d86a5007a093408f89b311de164485e830d142613b41ec411f81b61a9401e82f3023e5364adb411f85e6418208ec11f29b203e4ac6410b8c0e0a1c694802303023ccc0858fbf1f820ec4086864f023a14e455a8f07213a3ea45128575031506067e0810b1f7e146c1438d290762043418980cd1f523c1c29f912b0dd206043a585f3187e3b520c0c53f050e34a40118fc10a3644ac374874b0be60aec3d2880316f24d047d8410b968e3eea051c171000619dc051810b0796060469486071f8206c429c8ab3275e189c7838fb905560b6c7998023041e55b20c0c0a30cee06d43388181028906d608580a302e2000c1e583c90c0e19dc0a292470a722acc9d782bf036a41a46ab8f1f20ae008c11541b58d0a3c6c82983190d69042e05181710006181c0858fbb0d0a416a0d8c145077e3f0a085cfc124360512051c00302e2042c051419781ee0a42051c1970aa6028c02d83d8814748ec90d80a3009a2a020d7c1af1f7d065e91d803d032e07948344197a476065c90d80a3050e4db40d7c68120d5065e02d93ab07b1062e28d90c52b621ba43a5874d06321e9486f86b507f5042e001921b0215060616d86268217000c0b8818102161a041e4906b0a36409463983cb2476028c33e867909420ec408686e90e06192c2e983b50fae1152085c10b03020f2c1e48d291f7e3ea428d853f24363f0c862874b0c221664381410b807a19dcae4810a830348ec01e83a50a72185c8364171a9c2000a0a2d29f06b9035e5428f76817f14cc2b440a39aae58c4694407f85fa0cb203cc00f0022089c288851309b2090a03bc0110745002e29991f48007002c7fb80451fea000c76d82451f36370c6a2874b0ea6433438d8077049e096c03f8ead0a82085c003804107ea01be01a806e80ef002c7fb80031db609146e18d450e961e940228ff501ae3f9c87c915307ee01dc80181791256392407e933b1a6e2de47ef407780063b6c06b8fe727a20cc45af800b1fee09146e18d450e9e44647cd80770b4201e40c589771232389c220897280f3034c0058ff700063b6c1228dc31a8a1d443c38f9b017e51e41b5407780063b6c06b8fe722a64f442c9800b1fee09146e18d450ea61c6c2048f9b17fa19dc3408ff902e222f4051807700f2060472481a31c2e07840a283e70ca61c7c7a2814901b9060616c862682e3000c76d8f9b00163fdc3408ff9048a24ac1b28e4905b2249a06bc00b1fee000c76d82451b8635143a590eb081215d40d7807d02e20f9451291551fe501fe022800300fe3b6a05fc0451fea02fc69b85d10e063f7a05fc0031db6091420480451fea23243a690df0ba2370c00582791fee1894538850301032efc2ae407f849e096c354404580163fdc13f8ff900063b6c1228f9b1b861eac3a79119008a1744408404581da02042a58ead1a6e3acc29e802300163fdc13f8ff90a56000c3e58f9b059a1a0402285530ad625d41d8807e810309fc7fc8d3700163fdc7cd8681059a01142b280031db6002c7fb8f9b04fe3fe41668681232e) (ReplayFast.packedGroup 6 0x20413c8699079e2f6c13b802f23a6240405685c1266a101c5f5883d1e562dd40e781c7006a1cec2508627085e59dc8ad809f2b5502b613c807701024c32029c0ad04f21a6402982730a12240416e926326c209342888293048502b662080ad016e00d413c8901013a0d1c10880a724dd02de01782e5016e14e415a40b785ca02b413f83d108f902b623e80ad010211ba056c15304f21a641e583cf0c8252d45ed8901016e128405f80ad006a049cabe93a105bd02fe34c8a3b266605a41228241069a06ac28b90b70a7502de0a984571882020434c827900ee11f41d883cf296a2f6c49a80b7015a4ccc12289f51efd02de34c82790ba222fc0938e9f1f1a3d6412485a1251a4562056c55508ce4e8416e40a78d322f6a050c699220d020623e82772b22020417b809c811f1b145a98140810300dc1d88277053a0f4203fc1f7171901de050808f0d3202b4053808104e609dc2f185eb016e43dc17187e7049a01fc34683430b224a442188076816f029c05081e8810302b404780b70792029c1cb80a1010209e413980d905ca21a4492891301760bb205bc08f26da0284a6440ad811e09fc001808f2a8602845c782f7015a113c07840ad8d32028406c85d11cde050c2be40a1814202fc05680028143042405f808f016e009400180f70d3209e42e8856d0b4202846598c8082131a6404780b705ee02fc001941f2a8502de34c905f017e000c05b82791966174481b856d01ef046c41140b7816e416a05fd3ab011d02de047827f09421a6405086a512ed029e13f808f8d320204047824d1f7e029c15582bf05960acc7b98e6d1e3a00e404b90ce814f0204047869920d23bbc2bb85d12779023e34c808120d2174412280bf015a355404783b1032e057c7b980a3016d023e34c8273010241a42938245015a002c01482090e9e4464047903b27a20cc43a8878700063efc0b88e6d059606141b683df035d02860a280a6811f1a6404090690ba244da040c2730102002c290808f17061d3c88c80bf03be174488e8cff0e063b8a040c081011e077c29085d101ee00cc243808d1c0e15dc03a80a10afa042486880028213154c04080f7090e02340ef808f1c0e15dc2e883970062184c447408d8336065404640f7811e02042a981df0ba2052407b8699000657c408441498ba205246734109814625da07bc397040d02062a9808f03be174404080f7040e000a07bc521005a08243a7911904ee023c2a986992be2077c29094b504f21744084931b16223b8476a40818a4200b4104874d21be09e42e880f70101081e55e874f2232550c98d8cfc821344dc98d8ee68143167416693c0811f09140ef85210ba2002c5c1874f0e9a446486f914f014242a419880ad0762000c0ef800b017e154c29085d107be086408487fb030a023a050c0ad076205c42e8852103be002c5c1874f223244dc3a9871b017e397c6a58fb1030a02820efc69903be1a641158f750416081c00193650c9e41b2050c061014108ae34c820b040e000c16181df83be355a105c69920bd081e34c9023072e154c30985210ba258e49f041df8d3217443819022832f174405f815f00161b5c1898d55204231a46a2874b0f4a012453885030ae615c41d686350a01057e005914b1a8905263818e5682133ea47df87031a5102b60238109015a1a642e8800b0292113c73741498a5a2e0c0a3c74f22322e6a084c27f072e02fc08440ad872e02fc056804704fe04260789542815b0e5c02095430a5a0e5c0058029017e1a642e880ad041a1d3c88c92f91022507a056c60f028e0b342a9810d0d32002c0848ed5015a3f020a3d543072e02fc30786990ba25064a0f95090287185c499410981b2097c13540bf8dfa02fa07bc53d24c64c9205fc5a92a8600dc00140b98d320932005c00b072e102429680b91b560c7c10687530f4202fc9c240cd806a0a0205fc00b017e334c1db8dca817f002c1cb8dd905ee184a05cc00b072e02e405f81212892550a05fc0b919a6002c1cb8de1017e0ec4a2480610ad62b540e99338817f378400596671b6d02e686a83b12a86002e6ec800b0172486c6e140b99b8635fc0058539004a4d946ee8cd31b9601240a48dab23be368415c8142801737846e1800b1bae02e45a384471afd02e66e18ddd017202fc15582af11a902fe6ee80bf017337840058dd70a56370c6d086ad01ee04246bf81710c0e36dc1e58ddf040e334c6e5874b0c9a008c02495b10e061e944708ad3169207ac2e9937302be0cdc05c88b4801737842958dc3084e002c6ee8147019a04246bf81710c0e0f2c6e58ddf040e334c29f874b0e9a008cad880bf0f4a437c1fd96191b4103361558fd311a902fe6ee8dc3021235fc06693c68017370c6f08b4707924db41d18d7f19a6004c3f9874b219a065c8ee956f0c16116c00580bf1b2614f42a3931d05ce0aa4226915f174a376a0cbc3c90746003c6e5876f168e35fc2958da1039217cc15e8ddf089a0b9c6ed88c51ba615d423d95b31b25051e1d881711afe370c2268ddb24ba377c016852b088e375c4628dd31b9614fc30a41099bc2370c2238dd7021207246ef41099b8600b42268ddb118a374c2ba8dcb04161d2c29081088287370c016820b0e961e94290805b159e14e40a48dab23be36840ef870d0226051c0a181971bae4ebc6db867706fe))) (q (ReplayFast.packedGroup 6 0x103405b8041009a585c0d9850b04e2315402a827511a64894a79813a816f0104026961703661444285953703fe09c462a877f2aae0154aca846104ea02dc46983d909d6489408094f50277564436d8042820348945ba83a50026069475d86d28083040413a8935008204ec05b404184ea040449a827912ea07fc00380af0162050c0628245049627ac02188b12b360b7413f90d1164601020a1c279000e103409dc3b1053a0272080c27502a6040435c934d10b611c2080c04d06160c3c09d8101029504f629c921b056a14e4311813d0c4e050c51d89e3275e12848688011000a2cec90d83970c1e0c4c5ea89f5134a2b140a092d303f613ac1f982f10fda100c0aa85b5029207ac0af8a45140228d436b81a7110a02f450a84b7197a27ba0afc1eb0262057c5018a09074e06e20afc37502be28dc05e86351496221436b84d482bf10a441f86ab08a1052645688a51122229c36b8354828714e455984a107be486c1cb860f117a132c26484690226078c22a87db0e62050c18991bf109601d44f08a44828714e490d82b4827b050c45e8539275e046c00280251676486c0fe818702260e3403a8149027a0ac49a987632285052674183571b09050e90d80050355050629c93af13c6138208dc699271901c6026807081cb182c52e40cf819e348c97c9542819f046c69480e5028214cc912827f1a6601d416880ce828300ec0f280e58286008c69480e50282091c6988245199e1a9c0438d2a828b09e44ba414384f2008c69480e5048e34c42ea897481cb03940a0c6891a450396072811b839234c2072ccfb1a5215dc011927b1a4900c601884d68123096c180827b06460e441c98267278a0242067c075199e1be469380cf1a5a23149d4827f07c5033e226827f1a6500fe0678277007d033e13f80ce807f033c0e986992762026407284a1007e322c08d40cf819e1a64af840cf807e09e419380ce824f25cc2718872819f0f5434c86eb04e600fc13c8a7b24f2500c56d83bd04ee033a08dc8bb12a257ec4a141158b76088c3489598807f00fc13b802f15b60cba078c32f065a469424040e581ca1a6435240e58d3209fc6e440bf80e60452040cd1f24ee175468793ab1a3901e6026953718aa12c40038279055609d413880bf01020c4c338824d01ca01e4078850b0a1a06cc11282272c2e0be400a824310a244141a686c3080e47fc45e840b296e131c3f7836321e2293a078c04d04e20c0433882792d42282c1268279279a09d400385670c1a03c4247914329be4a9c3f889b281e31834003804d04f2008cb11872f1f4901e6040827101ca19c412680f1009a31541d29225001e088c5f180792b3103c60728081009a09c413a953718aa12c42858539044e2d043e440e581020394078410984860064574953281e3013413a953718aa12c413c82ab065a12b40788975228619c4003804d01a6008c2ea85590ab634c45e98eaa81e3013413a827901a615942b585190a660ec48a180eba4ee30ea072c0810ce20934026827104ea54dc285851101ca07fc34985a281cb001c13c959d018a2c5a040c04d0102142c07280eb0b5a173c3bd40eb817e039413f80810a16144402695370a96592c4cc85471606534c16f82e504ea0934abf823f0d7a44d401e80f7009a09e449a856b07a611a427591dd070d039604080bf04ea039407580f1016e0ec4084829d0ebd04260038279009a25d428585112a6e592c62a84b1126a428c45e81b512a503c628596a101ed03ae072824d01021444285804d04e254dc62a800704f2153458180eb03fe5672075c5a32cd21dfa040c08101cb16b405bc007009a172a040c0bf009a09c4a9b8c55096203949738517010208941138b411885020613a804d2a6e0b0428c804d2a6e315425882ab01d6020429c89b705c90206003804d0102576493b80b681d71464003804d04f2034c299856b076211fc53585a701d50396126804d04e209d4a9b8c5509624f44078850d0b4642f412181ff002a089c08480e5061e1b2420280f682130134138824d0a1a090c008953718aa12c413f959a81e309d407840f7800e09e4ace40f184f21594026953718aa12c4ac8827912ea03c400340e5800e09e449a80f112e902fe026827104ea54dc62a84b104f2144c2878b01017e225411289350aca0392078d1432145039613c89752286013406980231a1a3a549ef8866817f013462a8b010a2a144c13882752a6e19c41268243002a089c97040b7800e01346d28d0f1d2e05f47a64081809a513c7a7804d01a6347ca068ea2809b2e2c040860d009a258204fc00704f20eca040c04d25b5010655385d51765008e01182870081008e0118fd9039202da011d3d5016e149c0408d2f00463efc04f8975017e091476c82090e9643ac0728853082a4f247da8b11000a12a448340bf9f7e169c6dd40b78d123e8a040c6991fb234bc0408dbb048a3b642bb871681031a6404c8080813f027c05b8dbb017e16b451940bf816e36ec7ec8527013e0a1c69780d3017e214c072c0491f5902fe04f82870762085205bc09f01320724040409f817e02dc04f8d2e817f3efc7d180b71a5e03946dd80d3048e3b64296890501d2553205bcfa31f7e0f04aa1409f81ca02067ec8dbb1f7e01041438d2f27aa169a020c0411f45014e040805304ee0632040c47d00a6) (q (ReplayFast.packedGroup 6 0x157c2b082f7168e0e2407882770202049c08a40f181e216f2093c0ff0d8e124a08acb0b236904061d8829d08dd01ae13b806b065e0b54196847108ea34e409f854b036604044ca92ee820301ac19782d51a7217ac5a08273077903c6b1b85c3026a0c148e08b6b044d01ae17b8b470712152c012847108ea03c403580390302068497740f18de201cc5b5924314da08a2035c54b2b8a09cc0c98225044e5144a5c402180d600842378099824200840359231090e048c238406b80d648c4243806b24621bb49d982d7055604848c59101214e070c8e396c080d71884090809901e2133403540f180664ecc16b861f05b60aac01081210ce2558c957824500da121c0be84af0c2607e421d8495040902669d982ab024200fc85383db2d4621d2010c09901220b5c31082db0ce2155405980ab048a008439b8017217e2b1423386650d92201c2ca89170a3a4602010c099007e048491880f10202024430f82db004204543cd9574822b0264059809105b6155430f819f097a245c21c8017022a116c3f88265075e065208ac0910c3e026416b869100421a5c0cf84d30e0e00fc090923101e204049d983db299a259a078c09901220b5c30f82db0066166c2aa80f1004205f2078c0330e6e463c0278917100d026604880990dda04bc16b82db01e21a4408a8707065a462c04c846901e2024416b82db025e1bb434881150e0e4ecc090860f007e25d436f862d117617c449b4115822a098c3c240f18122187c33880990dda091401f81d10d4614443b182d701e2045a080c1232d45026604c8091036a047416b861f0c4200fc08b81270e0e04fc0808261043e1b440a4851702ee075c1f4959d2ae9049e1968099812219c4122812f27661884090832304de088c0df809905a61d6a04cc03f013212843f883af2b3a049a0dfc6710646121c01f86c10d924abc31e84c30b2a0fa4ace81230c5a259a0dac09105ae06d2048c091036a059408e8601054a0914486813f101a276423341b58cd209141a54091807e06d40488116817f239405f41bb89222712048c1b5012204748a8812f13860cac3838b0b2b2a251c4ec41b5812204748a881b48123059404881b584de1162048c03f065619c40b28707022e2c2c2c581d913b2005c1134009805a0022003c0070121049e0038126833b001c0ce416d800e05b2068c00701a106c600381be835f001c1e641a7800e1d820cdc0070ac5065e003866c832b001c3674193800e0d420c8c0071485021e003808682cb001c0b2418f800e177a000c0070001061e003925282fb001c4c14175800e176a035c00700d5030e00380c282e3001c47d416f800e4c3207dc00701f5057e0038f9882ab001cb4d4153800e474a0a5c007120d052600387bc828b001c6594143800e499a09dc007162104e6003950a825f001c53d411d800e31d205ac0070169045e003827a8203001c10140eb800e21ca070c00710d5034e0038880818b001c44e40b7800e228a058c00710f502be003888680f3001c4464063800e217a02ac0071121012e00388ac8083229c003c063000d00263669660800f0024aff8041062609d4adc800704f20024ace8275016e02bc4ba80550132256c461898d0dce064c496804b0b1a230c04c8245031e23044a5405584ea19dc0049654809b0cfc45e4009816e09e44ba8245008209d4004875f000a07fc07089eb065a0cbc42495292b8605d409082ab22860402004c275008202c403c92350d6e1ae452b80410ce2002402a832f000a06c408b82ab0762013406980ea80ab002403c92350d6e1ae456a8055018a045e020832f065a28e48a1400981c201e452b8005022e2b54004411783fe010402683d513d604843e4405584f201544ba4101808219c4003804d004617547d24079828a01e44a940c5800e013406783c5004501e625080410626031445e8101282e0d8c3c9873d00f202640c840c5917a28740628101865e0102062c041018a13248a180f7935a212a062c04100f202640f384a1062653a43c9873d032102de0208275016301e4197405592c60154031809fa93e22f202ac0551461018e02080b1016e279202ac06300aa212402082751ef206ea031c055109248c46fc86ed008209d4189800704f2238c5068a2b0dce044c08b863b0716271409789fd009627b433484b280ab28b402082750626018c0034041808209d402a83b102de09d402a83b10082027a02ac0c50162015432c40c5809a01540208659143e03da02ac055000e09e4020959c816f013440540a99782590a02ad591013a015405482ab2b2202dc08080c5008211ba062c04d2a6e03142d6804104f22c0ca6a9249159623d41588a4d068a0f249ee410180aa02a4ac880b70082013405781011606048c364813907920094265811d0d890406ac88041042d02de02680b1143d02a6ac8802f034a01e402080550152286401788bd0b5a24843c587830f1e20dc3be872d0cee013404e83b9000a27c42c284b504fa450c50280cf1e7a3cb4654833c815300bc3bc40638832151202ad41302de0106026827500aa02bc0588041024609fcacd8658808309e42b580410c061832020c27904e2010402a80af0152018c0588275000e504c05b85c51276179424b40b784f215ac4ba8055000e092c13a9413214602c478294de80ab001c02682792866) (ReplayFast.packedGroup 6 0x40c86c85d51a3a2d1c15040278062343c0138d1d029243dc0678d21059e00c468781c91a3e00243528d1b021a06ac17292a2804f033c0048d1b031200c468781c91a3e1a142ea8037117a036c52840098062343c0e48d1f00124ecc0a48539199a347428d85d50102010c01380cf030a05fc0e08cf91a2602542c983f3117a59ec15a40818062343c90d80098062343c0048029800a0272004c0090062343c01e808100520ec4a704081855643a40804029999a00a40188d0f0392002468f8d210a46083404081468013010c69080311a1e00240648d13118a111c68b40c9999a00c468781c91a3e25340674009808600c468781c91a3e34842918005048a173467c84ef0d020022018c0311a3e032409380e501ae0aac0ab8d1481cb00c43038d1e806300c4064cd1b08920572018c0c9072e084c01880e68193032468a80e502b2126a072cd15199a039468987b31a21039e0728d130aea3334015839701ce084a072cd15072e03240ae860f042603946888101198d05761cb8d210292513caa140c9872e0324687804302ba112c68d415d9a1e00c42278d208063343c0ae80311a2905760a48d0f028a010c06782cb289e49da018c1491a3a0914764803082b30aac0abd4fd24ed039e0a48d1d09ae3452064cd0f01921744073827f1a42033c475966681cf34742ea8d1481933334687802b019e03242d088110cee34840a4944f2b9249da064cd0f1042208c3d08755270a489ca1c944f004a3482057c27f275201a203dc07b0c3602ba03dc61b1389017e36b8635101203b40db86870fba174c328405d806e0e22006c5b901760de40f9943501922e4456380e70fea200402e805f22f64684419857700f600340ae81570e29003626783e716c600343ae4157817605640ab84aa831b05bc03b41819fda045a0bbc0fb019d05b607d958e82d702cc3f440c38d32030a035c69900d5059e03b8116829304841844143897605aa0a0d1a300fd04e634c8efc820b04148b741358d3217b2099c6992bc9049e338816682371a64144411980fe14da032c06501d5045603f96408223145419441038462012a080d523026503fe19087d481db1b5c0dc4045a3ae0112073c41d0d1e13fa06bc0ed01ce19c45ba862701ad03e634c8117048e3fb2073c0e701db044423a80ec81cf189c07380f90d3203fc0e4867100e2576207fc435083604e207cc69905dd02be057841b13a9039e4e581c90ce2504c18840d98d8a47241c3404d809a1a64303840c80a304e40cb404d849603b407480510c0e013407380f901b2271207cc607163e06ac17a40e780a203b433880e7060600940e485fe81cf01440738619035622ca073c04d163e181c92e800300a20114073405181f201343388607115e0c0c157805081f301fc02680730d3248c40fd8b591b21014634c856b0c262492026c0ed0c0e072407f80f90d3219c408a804d00a211c48d18101033608ba026c0f901da072408a84eb09da19c48b986070392040c026411581f21d8c08186070ce2000c08a8f7708923dc208ac671235e488c30991fd09b6152c185404d81da19c42388101122101160268044820703e4303811102064decb5786711ee213e40fd80730392010c2258002822319c48d1410381da00940e486132445040689391ae81ff19c484e40f98ce2427434c859712ea24a405787cf125903b603f867101f203b437a818c81f319c403f8201031903b6880807e81c7087c08b40c9883a312c274407f8c0e11d434c80c902da092c123828900fe19c40c9951e81931a640e480c901da449407140c98d32181cb51807f0ce2547a03fc24b0d32181cb51811b020a1a6c0058fbb06fa416a022c103008901be998959c80d301fc001404d84fe0bdc9b68b8e806b1a6401a806f009a482c034406f809a00d434c920b20c100d60378035009a09dc03683d2815315842af9572806b013434c806f04ee0cb4036832f024200d42e890f722620c945f59095039e071c0ea8b0709f610c42b783e901524ec426040a9855606a44c393f1210101be24c804d8d3201340788a40809b1a642e085ed0daa482caf28bdb1b7e00d4037913117d610bc0ea8141118a56440028557006e0cbc19694472152450c45e80a9009901be34c920b2bca2f6c2e08dbf006a0ec42178e4517d601b402988f52b220ac445e804302224f7201ac03500de1bac37886f32ca900d607c80350192299c04a818e806b01bc37986f10d3217042c6950516ea03fc01a803d020201ac72241018b821634a82806f0de6190a07fc5c10b1a541403786f30de21ae49b3842f0c8503e603786f30de21ae42e0858d156200e400d814301f203fc04680970232119c0808465244904062e0858d071209cc469406f8d3209cc2e085ed0ac2157c080806f21ee44c45f585bf031e03242c9829e80df1a642e085ed00d6163403783d282031a642e085ed00d61634037803d07a503c601285610abe01ac0788c19020211bc22d82e32ade19ac3464101983203c4012806b08d23ac2078cc191ce60c8c42d95b480d7009403b85d1168e0bdc03583b10abe158413b80f1065e0cb415582d505ce04042f585e3024e56d426f8af11666045409a80d5084a1f343aa820c826b2ccc93b820d1b3e283c6e2411595e22ccc93b820d10ae3412080c097023a51aa078c5eb00d6)))) (q (q (ReplayFast.packedGroup 6 0xac445e81131cd5005e050897301d62fd44b640018796019c1e5806b08d2005c0198001060e054c02780b50ec60234ac8808e802f005c3b1806c809f00cc18384dd016a013c48b40478c0e014c0e48047000500fe338807f234601349988166806f254c025803f03da0c8401b8a3d011232dc2a983d708d2261201bc76b130900c62ad80b680534cc401a402180ba02e2004c0290d2e00c4082800904fe00849d98145023a15e430983d5093a091448691510375008634d80290062120c004827f00424b441f8848b006e471c30086290a72022c24e8613012a11d452a409588d65a4a045c0310012122c01b91c70c0218a429c8029090609fc04583d12b6a054c85a408b8c0203ba01bc69b0012008412692d1094a0fc2010c0950499002613f80370d2e00c40828009028a008416e811d2766120c014808b048a597c585846b1785022e34b8031020a00242bc93b307a900de34b8031020a00242bc93b3005212740b783af07d212fc1ea400980621a5c34d824d21f20ebc2039331094a071c8a982d722e60022018c031005200dc2618165028a008416e4037a5a22d7c34d916d049900a60628099234612e45af92310d2e46040a2808b025e45b4420851125a200a401b40998972031404c92d122d9031625c80318d361cd2004c009006101ee004807a81830024071406f801201ba003c009000d02e600486ba816f00244ba40ad80120942054c0090321029e004840c81430024370408980124362041c00902e10206004815480ef00245cf406b8012052a032c0090cf50176004887c80a700242b5403f8012294201dc00913e500de0048180806b002408b402985d208a200bc033090e06640be400f835e4a5c0de80b0801309dc01488bd007e00d40fd86f1002e0024189800f0d32254c0f686e3071e053c3c7810d0e5a3aec0a88129026a04e4a73824c806b48c40fd86f1002e03ec8c99453026a16d44bb897101da25ba014c27700520024189800f12a609cc01b803501f500de4a9800906261b8c089814e806b00d4116818e806b0fdc01a808122fa248201ac919124245f48cc4029805209dc01b803504e6268a01bc01712c225b4075806502662c3a014c01700120c4c1278277006e03ec014896d0266127201bc03512d9005e0298561007e002401b84fb038600ec2af80172bd2178c2f5918b065a4bdc2398e110d66048405484c8802f01740048053007e00dc8c5832f05561acc00b83b100ee04840078699117a267408f811324ee169c6bd405d807e00240298037002e4eac1e94053807e17ac0048313007601c402e806b1922470c8c59101030e22f41968953038e03ec53392f700a501769d382770076003c07d805d196a5714038803f00ee00240908699065e0cb415581730106071c94284710c8a05b43468113090a062c45e4083807601c4004800f01f61a6403b832f055605cc02e803f0bd6178c090816d0226020c236405d80e2002409093a701f6047a029c373224a03145138a2913ce04c40bd403f80ee014c24e40378d3203c2004c277001200dc01a80ac806f00dc004805d007e56441ea855f004a01ac04486f115421b142f181b309da11b2044c00900a700d40c6403f826e0f6a004c077007601c401f8d63001100fe038805c807700ec01a8071011200fc029803f064a00ea01fc089006e00ec0508089007600d403886f30c26504c01f408984ee0cbc0078699049a42a407b8b5e80a74e9c1c4400984ee03ec004941312da103c075403f81f6009a01dc00f21f202e201cc9d3019d00a64a980eb123202ec661400f801e00a4029848680531bf40074017879e0a6a007c0290076003c00b869901e20f4a00bd0f70075003e01d8029001e01ac01f801704ee571465a8121065e0cb4171829305fa1a3433a81772326450a00bc475001f003c0449124801f09cc13b803b00720c9403b8341007600e401483010d1a09142f5854b18b243b417c925f002e003c090803f2bd244048e183a31f56070c1a480a6807309dc01c4089a39e00ea01cc029065e0cb401d8121011253bc14982e300720914ae38528811300ec014832f21ee0cb40448077007e02dcae2812105fa0b5434694112c1a442c24281f4816f048419790f706260b8c04b817517450226014803b024200fc37895e92202470c8e781c3038a5714196832f095a022417193f3224a029e42395128113048417e868d282212148a19512807700ec0918694807700ec93c8035031a0014359403b805209dc196803f007604bc13b81a7011204ec139927905ce029c65684112845029e1d886990ba2033c011912b0a421d5c3a690df0aba14f41138e911d563a9c2c08076805309dcac8802904e60e2405380b70bc617ac13f925f0d8a005c55080c1013902de053803f0d32032429d80b681930e24a279271014e09dc139803f2b82189c1128c4307aa1082053c38904e600fc01c80d7019257043138225044e0b6400a80a72949035e035809c81930e2413b8273048a03240d98227093e2d02064d44f24e20e2401f85130a9a153c0648017044215ec5348949121a0e1c01f84c50de204d2064c03904460ea4055812529de450a05bc5d10676060c542408181a6411c05b4031a39a045a013cd150013009c02180091a3600c468781c91a3e033c342803724363484352804b12ba) (q (ReplayFast.packedGroup 6 0xd44a9832d049e0b9c371802701fe07b43f989e70e961e3c866876f0e5a20dc15e81510cae3424096863305f2086c67b401f80620ec402980710036009c3388d71000e35cc00c800f00060c8c067868104de007c0f5804a803f00c400f80a50dbe02da00fc03b00f2058c4cd401b8036003a003c00f000e006e18991a32b21001e307803100320aac1d88071001e000c02980270ce20b6c16b8d71019e33bc6848527005a08343a8878713c6359c0038d6d0d0a062460b836e800f0ec4029807100620064067800f09da355401883b100e233bc0898007182e254a003c02719de00b415586711ae2149c10687510f0e1d2c3b7838306460d9c1b7865f06661b5c680800719ee006c485841b1992141c9f8401b803603cc14285710a861bea00dc06304de068a00cc3b100e2003c0018053124e0064018801b059a033a00dc6271ae500661d880fa801f003c01883b104de006405b849d00c202c406985b903dd00660298071137d003e1d880530062564403889bf093a003a008c011008e0114303824d002b09bc008825d04b6005400c803d073600cc164832f065a0a5c6e34019a662096c00a823904ba08ec1cb826f002211a40008003049e00640198081014657e200cc003065e0cb4ae3805900360a544fd94230102139200ac0030279004613789532662019403b83c9004a181c02284690002000c0089591009207b40fd8037003e10cc00a84a1003205ac4938a8506e2008200cc26f17be4cc400c808107d50066197801d1c263c5411d95c72089005606c832f008205ac22f401180060fb41f88011002a006421b804d258a012435b9242809b000c25d8049ab22254c45e94872bf1011602280250091011602680c304de11a400180ab01665644022809703420924afc404d84de00142348003023a51ac019832f065a0b8ca2391dd2846076a024c005008f00041ea4045800200cc3e4832f065a571c1718295018e4112020c32f008226ec3e440438b6e434a020cbdf006900fe16f955480671ca41728926805707ec0b4884326460e7411c82990d8600ac579826d00ae16946b5811b049900ae0658d6b1c25007e31584bb078d005e0018627051d004e0f887930f8648fc2ba801f07fa012405e83f9046a1ffc09585f50135002e0018ac880132a3c001897712e203ac05b89390dae19740f5805f06ee18dc63c892312de2584216876b0b6e25b2001c6ed000644040e1800b24622dfc250918b16ea00ac42881a4800748c4004800b000a22f40018013007e08043b195cd0942044c00b8469021600ca01fc0090016004c91888bd03c6254c08e909702262dd402189e70f1e024c1af872d228646fc4d98091139d00260058009246201cc45e811304022dd43584021808228fc18e89d08013002437684f909721284009800b24621b6c00b84690066005c91888bd03c6002c37684f90db604a425080030c1e009401091a30626053439587d908aa0e5c1ea402180e607345ba802b020e010c17d91c680131bb427c84b9094248c445e800b0db601cc00b8469007e183c004895306be274422989ce8013005c01f80212346002c001832b04de002453c83d480131bb427c800b0012011428780ee808b4b44aa88d63015900fe00b8469001648c437684f90db612e42508013006748c4039857d117a1bb434f865b0c3627444e7815b039500860058021065e009400b84690dda13e425c80030026002c91889b9004a4ea403988bd00ee024c219958f0f5a02bc49380d506b20152010d231009d005e005923100e61bb427c86db0972005c012857d274e258465a807b008a01a200bc00b246201cc36d800312c21e040438218800701c4000918b001601b45ba80028027181c2d8800b009a1bb43388141002613e40e3803f038a070c9188247237a005c2d580f90702555c02880bf0836008200bc9df080d004e5ba81268017002c33881410026564409340138016181c37680170ce2050407c89c7108a0b9416f86a1018203f4902400b8016004c3489231117a1bb40f1803312a6183c19093f70c5e17f4a988034806748c445e860f151e02dc36f85f1127100ae01988bc8027002c91888bd09421bb44d9869f0cca198c01581b1002600ce4a9914318ad004e54791a300260932015d231117a044c376869f0cc619944d982e300ea450c54791a30026481408e824c80270424137832c8017002c37692310ec62dfc27c81c5038e4a9c352801308d2545445e9143022601d490d82db2b221f7a009c6210d4645dc2388013162e029c45e9143022601d47de936b06f5004e1ef839f23ce2a740098a20802f029c023400b89721bb433386a1035a1a8a001c09d00030004035800301024cc4054400381d200041e583cf00b60c4c03684af00d602dc1c884690ec6033436f80eb010225bc0f59331220651b43078617124e14ec1718977064624f42a84001800202dc036831307960f3c02d80eb03d609bc48c800d017625cc06e84690e4223644b7400180020f2c1d895910741000607480010006002c1c6819d0d49002e02d800b0dde300c8d18114801700248d18395038e100c00b40038796000c074820f0002002c01583b107321e8c38e91a30065013e54381a4806700cc06684cb165624ba019c153060e002c019817903f21cec5a687b122ca361c81c4033861a) (ReplayFast.packedGroup 4 0x4b4c007801504d6006612f83d4802b19fc493400f800e181c002824d16be0cac2c1800f0002005401e82af01a2358c570401599a209345af8b6b0762249c1ea88d3150a097c570896f13ba020c2148f24800b001c0028011015100160028007001e01cc0008927002a00d40fc8627214a0f5403b87b9094605a42308ba0802b003c3138927000e01cc002826f12a601bc00a8607021a14ec85280fd003209345ef823d047227e4b258129063618ec05b4019848a35ac042810f0439005613f8302800b001c3038927000a0abc126803f213a037c00a806e801f003c0178072801f000c2c1832f065611bc1c9813f0231001e03994e100e2249c00382b7003219c402980970fee1a9400781768033014c038802f056e249c4ff896b2d5a18741884007800e0adc00c802f03ba488c4e583108033006407e81a1003a203400d899504ba00d41c98475248655bc9d6401b85f60caa00cc92700e203ec01c400f92d60d841ad89fd2536254a006c0b701d6003448c4007801e000c1d880530032001c05b855b0036254c010815f003d00860078019000e0ec402980b70ab6006c3238952803f012c0f686172a59006e05b86df000609bc8d18023151e0c4c030804b01c2034c31b85b901e619e42ec4007876201c40298031000e35cc00d8027003e))) (q (ReplayFast.packedGroup 3 0x2f42db923f0cc2010cad38b25088a01f42ba8559002618c40b09294802302dc0028953001e00540bc801108d2246407a896e802b02dc4a9864712c1003e0018977013e254a006c953016e191c002800312d657e42349441068d001e035800d12e5000e003800300d6003c137800c801f000c4b94007800600160359574800301cc0028d47000a025c0038607006a09340fc800f000200f415780d11bc62db42524001800a0cac0078097006a32c41c980070c0e09345b5846f027e2c2c0008707022216ec8eb8673252100060028097000e181c12680010031003e0028097006a07e40038607049a160c000892708d2) (q (ReplayFast.packedGroup 2 0x2c00088bd02860022000c0050006005c1d58a8525ba15f4000918a801b526c49c400581d600d400780050022003425d80b712a6553c3c688250006093c01489710102004c0f0802b23b100460088005230a003a009c953016e553c3c8882b0f261f0c392878b064207b43c180b712a61b9c4b69679128a) (ReplayFast.packedGroup 1 0x1000a09bc0034001800a000454780030016002400680b70dbe17c449f4009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38094 : (runProg 6 (evenMask 217) (s38094,get4 s38094 0) p38094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u42 := (R (R (R (R (R Z5278 u20 20) u38 38) u84 84) u102 102) u106 106)
  have u60 := (R (R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102) u124 124)
  have u44 := (R u60 (R u42 (R u12 Z2258 12) 42) 60)
  have good : Claims4 f s38094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z7758,(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R (R Z5674 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6543 u104 104),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u113 Z2947 113),Z7070,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4804 u38 38) u102 102),(R Z7844 u44 44),(R u1 Z211 1)⟩,⟨Z1242,Z5982,Z1242,Z1242⟩,⟨Z2321,Z6659,Z2321,Z2321⟩,⟨Z3195,(R Z7166 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5159 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z6130,Z1376,Z1376⟩,⟨(R u49 Z2511 49),Z6790,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z7575,Z3321,Z3321⟩⟩,⟨⟨Z683,(R (R Z5298 u20 20) u84 84),Z683,Z683⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6342,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z6895,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3579,Z7677,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R (R Z7779 u99 99) u104 104),(R u1 Z37 1)⟩,⟨Z963,Z5738,Z963,Z963⟩,⟨(R Z2052 u38 38),Z6567,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3009,(R Z7109 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4867,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1282 u81 81),Z6015,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2348,(R Z6682 u44 44),Z2348,Z2348⟩,⟨(R Z3226 u94 94),Z7340,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5223 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z6154,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6828,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3394,(R Z7617 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z715,(R (R Z5464 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1761 u97 97) u102 102),Z6434,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6964 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3639,(R Z7693 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7806,Z88⟩,⟨(R u86 Z1058 86),(R (R Z5803 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2143 42),(R Z6598 u99 99),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3061 127),(R Z7126 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5067 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1300,Z6054,Z1300,Z1300⟩,⟨(R (R Z2395 u102 102) u106 106),Z6706,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7411,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5247 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,Z6255,Z1490,Z1490⟩,⟨(R u49 Z2598 49),(R (R Z6849 u99 99) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,(R Z7643 u99 99),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z5539,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1831,(R Z6474 u44 44),Z1831,Z1831⟩,⟨(R u127 Z2840 127),Z6993,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R (R Z7716 u94 94) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4756,(R (R Z7826 u44 44) u104 104),(R u12 Z159 12)⟩,⟨(R u88 Z1161 88),Z5915,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2237 u99 99),(R (R Z6635 u44 44) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 Z3140 63),Z7148,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z382 88),Z5116,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1337 u94 94),Z6088,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2475 u44 44),Z6738,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7452,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z6302,Z1513,Z1513⟩,⟨Z2685,Z6872,Z2685,Z2685⟩,⟨Z3519,(R Z7660 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z758,Z5583,Z758,Z758⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6518 u94 94),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u88 Z2889 88),(R Z7021 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3719,(R (R Z7736 u44 44) u99 99),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R Z7762 u44 44),(R u1 Z9 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5679 u38 38) u102 102),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2029 u99 99),(R Z6550 u44 44),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2956 113),Z7078,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4820,(R Z7848 u44 44),(R u65 Z226 65)⟩,⟨Z1254,Z5991,Z1254,Z1254⟩,⟨Z2329,Z6666,Z2329,Z2329⟩,⟨Z3199,Z7170,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5164 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z6136 u99 99),Z1388,Z1388⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6815,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3326,(R (R Z7583 u44 44) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z690,(R (R Z5306 u20 20) u84 84),Z690,Z690⟩,⟨(R Z1628 u24 24),(R Z6406 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7681 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3828,(R Z7784 u99 99),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z5755 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u42 Z2084 42),(R (R Z6575 u99 99) u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7113 u44 44),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4872 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1287 u81 81),Z6022,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2354 42),(R Z6687 u44 44),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3232 63),(R (R Z7346 u94 94) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,(R (R Z5227 u20 20) u84 84),Z512,Z512⟩,⟨(R (R Z1443 u76 76) u124 124),Z6159,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2549 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7626 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R Z721 u94 94),Z5510,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1787 u33 33),Z6442,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u86 Z2783 86),Z6974,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3645,(R (R (R Z7698 u94 94) u99 99) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,Z7813,(R u1 Z92 1)⟩,⟨(R u86 Z1112 86),(R (R Z5808 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2153 42),Z6608,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u60 Z3073 60),(R Z7130 u104 104),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u79 Z341 79),Z5091,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1304,Z6063,Z1304,Z1304⟩,⟨(R (R Z2399 u102 102) u106 106),Z6712,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z7426,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5253 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1494 u94 94),(R Z6266 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2622 113),(R Z6855 u99 99),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z7647 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),Z5548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1858,Z6486,Z1858,Z1858⟩,⟨(R u127 Z2849 127),Z7000,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3691,(R Z7720 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4770 u20 20) u84 84),(R Z7830 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1168,Z5943,Z1168,Z1168⟩,⟨Z2273,(R Z6641 u104 104),Z2273,Z2273⟩,⟨(R u127 Z3154 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z396 88),Z5133,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1343,Z6095,Z1343,Z1343⟩,⟨(R Z2479 u44 44),Z6742,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3274 63),Z7462,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5274 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1522 u22 22),Z6312,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6876 u44 44),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3536,Z7664,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z762 15),Z5603,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R Z6526 u94 94),Z1911,Z1911⟩,⟨(R u88 Z2900 88),(R Z7028 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3735,(R Z7743 u44 44),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7767,(R u65 Z20 65)⟩,⟨Z934,Z5716,Z934,Z934⟩,⟨Z2038,Z6555,Z2038,Z2038⟩,⟨(R u60 Z2966 60),(R Z7096 u94 94),(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4840 u38 38) u102 102),Z7852,(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),Z5998,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2339,Z6671,Z2339,Z2339⟩,⟨Z3209,(R Z7296 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z471 12),Z5189,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,(R Z6143 u104 104),Z1393,Z1393⟩,⟨(R u113 Z2530 113),(R Z6820 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7592 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z696,Z5420,Z696,Z696⟩,⟨(R u88 Z1649 88),Z6412,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2744 113),Z6922,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7685,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3832,(R Z7792 u99 99),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5760 u38 38) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2122,(R (R Z6584 u44 44) u99 99),Z2122,Z2122⟩,⟨(R u63 (R u60 Z3019 60) 63),Z7117,(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z5058 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1292,Z6027,Z1292,Z1292⟩,⟨(R u42 Z2361 42),Z6695,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3239 63),Z7361,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5234 u20 20) u84 84),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1447,Z6164,Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z6837 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R Z7635 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z727 15),Z5521,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1818,(R Z6450 u94 94),Z1818,Z1818⟩,⟨(R u86 Z2797 86),Z6980,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3660,(R (R Z7705 u94 94) u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R (R Z7818 u44 44) u104 104),(R u65 Z116 65)⟩,⟨Z1141,(R (R Z5815 u38 38) u102 102),Z1141,Z1141⟩,⟨(R (R u42 Z2157 42) u44 44),Z6618,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u60 (R Z3092 u44 44) 60),Z7134,(R u60 (R Z3092 u44 44) 60),(R u60 (R Z3092 u44 44) 60)⟩⟩,⟨⟨Z349,Z5105,Z349,Z349⟩,⟨(R u18 Z1308 18),(R Z6075 u104 104),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6721,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7434 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z5258 u20 20) u84 84),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1499,Z6280,Z1499,Z1499⟩,⟨(R Z2645 u99 99),(R (R Z6864 u44 44) u104 104),(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3493,Z7651,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5554 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6495 u94 94),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2859,(R Z7008 u99 99),Z2859,Z2859⟩,⟨Z3699,(R (R Z7726 u44 44) u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4774 u20 20) u84 84),(R Z7834 u44 44),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5955,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6647 u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),(R Z7157 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5139 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z6110,Z1355,Z1355⟩,⟨Z2499,Z6746,Z2499,Z2499⟩,⟨(R u127 Z3298 127),(R Z7473 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R Z6323 u104 104),Z1553,Z1553⟩,⟨(R u49 Z2701 49),Z6881,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3557,(R Z7669 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5621 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6534 u99 99),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2920 49),Z7034,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3749,(R (R Z7749 u44 44) u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7775 u99 99),(R u65 Z28 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5721 u38 38) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2048,Z6562,Z2048,Z2048⟩,⟨(R u60 Z2978 60),Z7105,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨Z247,Z4855,Z247,Z247⟩,⟨Z1267,(R Z6004 u104 104),Z1267,Z1267⟩,⟨Z2343,(R Z6676 u44 44),Z2343,Z2343⟩,⟨Z3217,(R Z7334 u99 99),Z3217,Z3217⟩⟩,⟨⟨Z491,(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),Z491,Z491⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6148,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨Z2541,(R Z6824 u44 44),Z2541,Z2541⟩,⟨Z3375,(R (R Z7613 u44 44) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z706,Z5432,Z706,Z706⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6423 u104 104),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨Z2755,Z6934,Z2755,Z2755⟩,⟨Z3632,(R Z7689 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7799 u104 104),(R u65 Z66 65)⟩,⟨(R u86 Z1051 86),(R (R Z5792 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6591 u99 99),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3031 63),(R Z7122 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5062 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1296 18),Z6032,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z7382 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1456,Z6234,Z1456,Z1456⟩,⟨(R u113 Z2575 113),Z6842,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R Z7639 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z733 15),Z5531,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1824,Z6462,Z1824,Z1824⟩,⟨(R u63 Z2815 63),(R (R Z6987 u44 44) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3668,(R (R Z7712 u94 94) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3886,(R Z7822 u104 104),(R Z139 u99 99)⟩,⟨(R Z1154 u24 24),Z5856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2212 u44 44),Z6626,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 (R Z3097 u44 44) 60),(R Z7142 u99 99),(R u60 (R Z3097 u44 44) 60),(R u60 (R Z3097 u44 44) 60)⟩⟩,⟨⟨(R Z376 u24 24),Z5111,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1324,(R Z6083 u44 44),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6730,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7441 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5263 u20 20) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,Z6288,Z1506,Z1506⟩,⟨(R u60 Z2658 60),(R Z6868 u104 104),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3500,(R Z7656 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z753 79),Z5576,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z6507 u94 94) u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z7017 u44 44) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3708,(R Z7730 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4779 u20 20) u84 84),Z7839,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5960,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2300,(R Z6654 u44 44),Z2300,Z2300⟩,⟨Z3186,Z7162,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z434 65),Z5149,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6121,Z1369,Z1369⟩,⟨(R Z2504 u104 104),Z6781,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,Z7487,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z5286 u20 20) u84 84),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6334,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2712 49),(R Z6890 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3566,(R Z7673 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z787 79),Z5659,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1978,Z6539,Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z7058,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3760,(R Z7753 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7759 u44 44),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),(R (R Z5675 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6546,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u113 Z2952 113),(R Z7071 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4815,(R Z7845 u44 44),(R u1 Z213 1)⟩,⟨Z1247,(R Z5986 u94 94),Z1247,Z1247⟩,⟨Z2326,Z6660,Z2326,Z2326⟩,⟨Z3196,Z7167,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5160 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1377,Z6131,Z1377,Z1377⟩,⟨(R u49 Z2514 49),Z6806,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩⟩,⟨⟨Z685,(R (R Z5299 u20 20) u84 84),Z685,Z685⟩,⟨Z1606,Z6344,Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z6896 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R Z7678 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3817,(R (R Z7780 u99 99) u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z964 u81 81) u84 84),Z5747,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2053 u38 38),Z6568,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7110,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4868 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1283 u81 81),Z6016,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u42 Z2349 42),(R Z6683 u44 44),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3227 u94 94),Z7341,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5224 u20 20) u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1421,Z6155,Z1421,Z1421⟩,⟨(R u49 Z2546 49),(R Z6829 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7619,Z3395,Z3395⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5473 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6436,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6971 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3641,(R Z7694 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R Z7809 u44 44),(R u1 Z89 1)⟩,⟨(R Z1075 u81 81),(R (R Z5804 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2144 42),(R Z6599 u99 99),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3062 127),(R Z7127 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5069 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1301,(R Z6058 u94 94),Z1301,Z1301⟩,⟨(R (R Z2396 u102 102) u106 106),Z6707,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7423 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5248 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1491,Z6256,Z1491,Z1491⟩,⟨(R u49 Z2607 49),(R Z6850 u99 99),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3463,Z7644,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z5541,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1834,(R Z6476 u44 44),Z1834,Z1834⟩,⟨(R u127 Z2841 127),(R Z6994 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z7717 u94 94) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4757,(R Z7827 u104 104),(R Z164 u20 20)⟩,⟨(R u88 Z1162 88),Z5931,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2238,(R (R Z6636 u44 44) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3151 127),Z7150,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z385 88),Z5127,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6090,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2476 u44 44),(R Z6739 u99 99),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7454 u99 99) u104 104),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨Z643,(R (R Z5269 u20 20) u84 84),Z643,Z643⟩,⟨Z1516,(R Z6306 u94 94),Z1516,Z1516⟩,⟨(R Z2694 u124 124),Z6873,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3521,Z7661,Z3521,Z3521⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5587,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6520 u94 94),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u88 Z2892 88),(R Z7022 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3721,(R Z7738 u99 99),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7763,(R u1 Z12 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z5704,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2035,(R Z6551 u44 44),Z2035,Z2035⟩,⟨(R u113 Z2958 113),Z7080,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4822,Z7849,(R u65 Z227 65)⟩,⟨(R Z1256 u17 17),Z5992,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2330,Z6667,Z2330,Z2330⟩,⟨Z3200,Z7171,Z3200,Z3200⟩⟩,⟨⟨Z455,Z5167,Z455,Z455⟩,⟨Z1389,Z6138,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6817,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,(R Z7584 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z691,(R (R Z5307 u20 20) u84 84),Z691,Z691⟩,⟨Z1629,(R Z6408 u94 94),Z1629,Z1629⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7682,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R Z7785 u99 99),(R u1 Z42 1)⟩,⟨(R Z969 u81 81),(R (R Z5756 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2086 42),(R (R Z6576 u99 99) u104 104),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3016 u106 106),Z7114,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4873 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1288,Z6023,Z1288,Z1288⟩,⟨(R u42 Z2355 42),(R Z6688 u44 44),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3233 63),(R Z7351 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5229 u20 20) u84 84),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6161,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6834 u44 44) u94 94),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3433,Z7629,Z3433,Z3433⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5512 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1788 u33 33),Z6444,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u86 Z2788 86),(R Z6975 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3647,(R (R (R Z7700 u44 44) u94 94) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,Z7814,(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5810 u38 38) u102 102),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2154 42),(R Z6610 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u60 Z3080 60),Z7131,(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨(R u79 Z343 79),Z5102,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 Z1305 18),(R Z6067 u99 99),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6713,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3258 127),(R Z7427 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5254 u20 20) u84 84),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R Z1495 u94 94),(R Z6267 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6856 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7648,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),Z5550,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1859,Z6488,Z1859,Z1859⟩,⟨(R u127 Z2850 127),(R (R Z7002 u99 99) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3694,(R Z7722 u94 94),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4771 u20 20) u84 84),(R Z7831 u104 104),(R Z189 u76 76)⟩,⟨Z1174,Z5947,Z1174,Z1174⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6642 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3162 127),(R Z7154 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z401 u104 104),Z5134,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1345,Z6098,Z1345,Z1345⟩,⟨Z2492,(R Z6743 u44 44),Z2492,Z2492⟩,⟨(R u127 Z3292 127),(R (R Z7469 u44 44) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5276 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1524 u22 22),(R Z6314 u99 99),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6877 u44 44),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3542,Z7665,Z3542,Z3542⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5607,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1912,(R Z6527 u94 94),Z1912,Z1912⟩,⟨(R u88 Z2903 88),(R Z7029 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3739,Z7746,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7768,(R u65 Z21 65)⟩,⟨Z935,(R (R Z5717 u38 38) u102 102),Z935,Z935⟩,⟨Z2039,Z6556,Z2039,Z2039⟩,⟨(R u60 (R u42 Z2968 42) 60),Z7097,(R u60 (R u42 Z2968 42) 60),(R u60 (R u42 Z2968 42) 60)⟩⟩,⟨⟨(R u65 Z238 65),Z4844,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,Z6000,Z1262,Z1262⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,⟨Z3211,Z7320,Z3211,Z3211⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5208 u20 20) u84 84),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1394,(R Z6144 u104 104),Z1394,Z1394⟩,⟨(R u113 Z2531 113),Z6821,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,Z7593,Z3359,Z3359⟩⟩,⟨⟨Z697,(R (R Z5422 u38 38) u102 102),Z697,Z697⟩,⟨(R u88 Z1650 88),(R Z6414 u99 99),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2745 113),(R Z6925 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z7686,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7795 u99 99),(R u65 Z62 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5763,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6587 u99 99),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 (R u60 Z3023 60) 63),(R Z7118 u94 94),(R u63 (R u60 Z3023 60) 63),(R u63 (R u60 Z3023 60) 63)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z5059 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u18 Z1293 18),Z6028,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2364,Z6696,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R (R Z7363 u99 99) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5235 u20 20) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,Z6166,Z1452,Z1452⟩,⟨(R u113 Z2570 113),(R Z6838 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,(R (R Z7636 u94 94) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u15 Z728 15),Z5522,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1819,Z6454,Z1819,Z1819⟩,⟨(R Z2800 u102 102),Z6981,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3661,(R (R Z7707 u44 44) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7819 u104 104),(R u65 Z117 65)⟩,⟨Z1142,Z5827,Z1142,Z1142⟩,⟨(R (R u42 Z2159 42) u44 44),Z6619,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u60 (R Z3094 u44 44) 60),Z7136,(R u60 (R Z3094 u44 44) 60),(R u60 (R Z3094 u44 44) 60)⟩⟩,⟨⟨Z353,(R (R Z5106 u38 38) u102 102),Z353,Z353⟩,⟨Z1311,Z6078,Z1311,Z1311⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6724 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7435 u94 94) u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1501,Z6282,Z1501,Z1501⟩,⟨Z2647,(R Z6865 u104 104),Z2647,Z2647⟩,⟨Z3495,(R Z7652 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5555 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6496 u94 94),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2860,(R Z7009 u104 104),Z2860,Z2860⟩,⟨Z3703,(R Z7727 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R Z7835 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5956,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6649 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3166 127),(R Z7158 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z423 1),Z5144,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,Z6112,Z1356,Z1356⟩,⟨(R Z2501 u104 104),Z6747,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3299 127),Z7476,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6326,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2705 49),Z6882,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3559,(R Z7670 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),Z5651,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6535 u99 99),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2921 49),Z7035,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3756,(R Z7750 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R Z7776 u99 99) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z943 u17 17),(R (R Z5722 u38 38) u102 102),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2049,Z6563,Z2049,Z2049⟩,⟨(R u60 (R u42 Z2981 42) 60),Z7106,(R u60 (R u42 Z2981 42) 60),(R u60 (R u42 Z2981 42) 60)⟩⟩,⟨⟨Z249,Z4858,Z249,Z249⟩,⟨Z1268,Z6007,Z1268,Z1268⟩,⟨Z2344,(R Z6678 u44 44),Z2344,Z2344⟩,⟨Z3220,(R Z7336 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z502,(R (R Z5214 u20 20) u84 84),Z502,Z502⟩,⟨(R u12 Z1406 12),(R Z6150 u44 44),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2542 49),Z6825,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z7614 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z708,Z5442,Z708,Z708⟩,⟨Z1754,Z6426,Z1754,Z1754⟩,⟨(R Z2774 u38 38),Z6936,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3633,(R (R Z7690 u94 94) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7800 u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R (R Z5793 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2135 u97 97),(R Z6594 u99 99),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3037 63),(R (R Z7123 u44 44) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5063 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1297 18),Z6038,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2378,Z6702,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z7387,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5241 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1467,Z6242,Z1467,Z1467⟩,⟨(R Z2593 u82 82),(R Z6843 u44 44),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3455,(R Z7640 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),Z5532,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1825,(R Z6466 u104 104),Z1825,Z1825⟩,⟨(R u63 Z2826 63),(R Z6989 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4751 u20 20) u84 84),(R (R Z7823 u44 44) u104 104),Z141⟩,⟨(R u88 Z1156 88),Z5863,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2218,(R Z6630 u104 104),Z2218,Z2218⟩,⟨Z3124,(R Z7143 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R Z377 u24 24),Z5112,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1330,(R Z6084 u44 44),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6735,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7446 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5264 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1507,Z6290,Z1507,Z1507⟩,⟨(R u60 Z2664 60),(R Z6869 u44 44),(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3501,(R Z7657 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),Z5577,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1870 u104 104),(R Z6510 u94 94),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2883 u24 24),(R Z7018 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3715,(R Z7731 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4780 u20 20) u84 84),Z7840,(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5966,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2312,(R Z6655 u44 44),Z2312,Z2312⟩,⟨Z3190,(R Z7163 u44 44),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z437 65),Z5154,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z6122,Z1370,Z1370⟩,⟨(R Z2505 u104 104),(R Z6782 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z7567 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R Z5287 u20 20) u84 84),Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6336,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2713 49),Z6891,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3572,Z7674,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z788 79),Z5662,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2001,Z6540,Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z7062,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3761,(R Z7754 u44 44),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R Z7760 u44 44),(R u1 Z5 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R Z5676 u38 38) u102 102),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z2027 u104 104),Z6547,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),Z7072,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4816,(R Z7846 u44 44),(R u65 Z221 65)⟩,⟨Z1248,(R Z5987 u94 94),Z1248,Z1248⟩,⟨Z2327,Z6662,Z2327,Z2327⟩,⟨Z3197,Z7168,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5161 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z6132,Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z6808,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z7578 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z688,(R (R Z5302 u20 20) u84 84),Z688,Z688⟩,⟨Z1619,Z6346,Z1619,Z1619⟩,⟨(R u113 Z2731 113),Z6897,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3601,(R Z7679 u44 44),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R Z7781 u99 99) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5749,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2056 u38 38),(R Z6571 u99 99),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3013 u124 124),(R Z7111 u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4870 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1285 u81 81),Z6018,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2351,(R Z6684 u44 44),Z2351,Z2351⟩,⟨(R Z3228 u94 94),(R Z7343 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5225 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6156,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2547 49),(R (R Z6830 u94 94) u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7622,Z3397,Z3397⟩⟩,⟨⟨Z719,(R (R Z5477 u38 38) u102 102),Z719,Z719⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6438,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6972,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3642,(R Z7695 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R Z7810 u44 44),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5806 u38 38) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2145 42),(R Z6602 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3063 127),(R Z7128 u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5070 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1302 18),(R Z6059 u94 94),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2397 u106 106),Z6710,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z7424,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1492,(R Z6258 u99 99),Z1492,Z1492⟩,⟨(R u49 Z2610 49),(R (R Z6851 u44 44) u99 99),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7645 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5542 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1837,Z6478,Z1837,Z1837⟩,⟨(R u127 Z2846 127),Z6995,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3689,(R (R Z7718 u44 44) u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z174,Z4758,(R Z7828 u104 104),Z174⟩,⟨(R u88 Z1165 88),(R Z5935 u44 44),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2240 u99 99),(R Z6639 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u127 Z3152 127),Z7151,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 Z391 88),Z5128,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1340 u82 82) u94 94),Z6091,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2477 u44 44),Z6740,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3272 63),(R Z7455 u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5271 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,Z6310,Z1519,Z1519⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6874 u44 44),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3522,(R Z7662 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5589 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6522 u94 94),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2896,Z7026,Z2896,Z2896⟩,⟨Z3722,(R Z7740 u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3774,Z7765,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z5708 u38 38) u102 102),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2036,(R Z6552 u44 44),Z2036,Z2036⟩,⟨Z2961,Z7081,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4837,Z7850,(R u65 Z232 65)⟩,⟨(R Z1257 u17 17),(R Z5994 u99 99),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2331,Z6668,Z2331,Z2331⟩,⟨Z3201,Z7172,Z3201,Z3201⟩⟩,⟨⟨Z459,Z5169,Z459,Z459⟩,⟨Z1390,Z6140,Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z6818 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7587 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z694,(R (R Z5309 u20 20) u84 84),Z694,Z694⟩,⟨(R Z1630 u24 24),Z6410,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),Z6919,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7683,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3830,(R (R Z7788 u44 44) u99 99),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1023,(R (R Z5757 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z2109 u33 33),(R Z6579 u99 99),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3017 u106 106) u124 124),Z7115,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z284,(R (R Z4875 u38 38) u102 102),Z284,Z284⟩,⟨(R u18 Z1290 18),Z6024,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2358,Z6691,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7355 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5231 u20 20) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6162,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6835 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3434,(R Z7633 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z723 u94 94),Z5518,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1789 u33 33),Z6446,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u86 Z2792 86),(R Z6977 u44 44),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3649,(R (R Z7702 u94 94) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z7816,(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5811 u38 38) u102 102),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u42 Z2155 42),(R Z6612 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u60 Z3082 60),(R Z7132 u44 44),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u79 Z344 79),Z5103,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u18 Z1306 18),Z6070,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z7429 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z5255 u20 20) u84 84),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R Z1496 u94 94),Z6270,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),Z6862,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z7649,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5551 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1860,Z6490,Z1860,Z1860⟩,⟨(R u127 Z2852 127),(R Z7003 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3696,(R (R Z7723 u44 44) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4772 u20 20) u84 84),(R Z7832 u104 104),(R Z190 u84 84)⟩,⟨Z1181,Z5951,Z1181,Z1181⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6643 u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7155 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z5137,Z406,Z406⟩,⟨Z1349,Z6106,Z1349,Z1349⟩,⟨Z2493,Z6744,Z2493,Z2493⟩,⟨(R u127 Z3293 127),(R Z7470 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1525 u22 22),Z6318,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6878,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3543,(R Z7667 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5608 u38 38) u102 102),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6528 u94 94),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2906 u104 104),(R Z7030 u44 44),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3746,Z7747,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7769 u99 99) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5719 u38 38) u102 102),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2040,Z6558,Z2040,Z2040⟩,⟨(R u42 Z2971 42),(R Z7100 u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R Z6002 u104 104),Z1264,Z1264⟩,⟨Z2341,(R Z6674 u44 44),Z2341,Z2341⟩,⟨Z3214,(R Z7332 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5210 u20 20) u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u12 Z1400 12),Z6146,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 Z2534 113),(R Z6822 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,Z7596,Z3372,Z3372⟩⟩,⟨⟨Z702,Z5427,Z702,Z702⟩,⟨(R Z1655 u94 94),Z6418,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2750,Z6926,Z2750,Z2750⟩,⟨Z3619,Z7687,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7796 u99 99),(R u65 Z63 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5790 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6588 u99 99),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R (R Z7119 u94 94) u99 99),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5060 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1294,Z6030,Z1294,Z1294⟩,⟨(R u42 Z2367 42),Z6698,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3247 63),(R (R Z7365 u44 44) u99 99),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5236 u20 20) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1453,Z6167,Z1453,Z1453⟩,⟨(R u113 Z2572 113),(R Z6839 u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3446,(R Z7637 u94 94),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5523 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1821,Z6455,Z1821,Z1821⟩,⟨Z2806,(R Z6982 u94 94),Z2806,Z2806⟩,⟨Z3663,(R Z7709 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R Z7820 u104 104),(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),Z5831,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6622,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u60 (R Z3095 u44 44) 60),(R Z7137 u99 99),(R u60 (R Z3095 u44 44) 60),(R u60 (R Z3095 u44 44) 60)⟩⟩,⟨⟨Z366,Z5109,Z366,Z366⟩,⟨Z1317,Z6079,Z1317,Z1317⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6726 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z7437 u94 94) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z618,(R (R Z5260 u20 20) u84 84),Z618,Z618⟩,⟨Z1503,Z6283,Z1503,Z1503⟩,⟨(R u60 Z2652 60),(R Z6866 u104 104),(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3496,(R (R Z7653 u99 99) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5556 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z6499 u94 94) u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2871,(R Z7011 u44 44),Z2871,Z2871⟩,⟨Z3706,(R Z7728 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4776 u20 20) u84 84),(R Z7836 u44 44),Z194⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5958,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6650 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3175,Z7159,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z424 1),Z5147,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1364,Z6118,Z1364,Z1364⟩,⟨(R Z2502 u104 104),Z6767,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3300 127),Z7477,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6330 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6883,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R Z7671 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z768 15),Z5653,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1923 u97 97),(R Z6536 u99 99),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2927 49),Z7056,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3758,(R Z7751 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,(R (R (R Z7777 u44 44) u99 99) u104 104),Z35⟩,⟨Z960,(R (R Z5724 u38 38) u102 102),Z960,Z960⟩,⟨Z2050,Z6564,Z2050,Z2050⟩,⟨(R u42 Z2984 42),(R Z7107 u94 94),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4859 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,Z6008,Z1273,Z1273⟩,⟨Z2345,(R Z6679 u44 44),Z2345,Z2345⟩,⟨Z3224,(R Z7338 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5221 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1407 60),(R Z6151 u44 44),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u49 Z2543 49),Z6826,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7615 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z710,Z5453,Z710,Z710⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R Z6430 u44 44),(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R Z2775 u22 22),Z6959,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3635,(R Z7691 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7802 u104 104),(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),(R (R Z5795 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2141 42),(R Z6595 u99 99),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3056 127),(R Z7124 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1298,Z6042,Z1298,Z1298⟩,⟨Z2384,Z6703,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z7388 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5243 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z6246,Z1468,Z1468⟩,⟨Z2594,Z6845,Z2594,Z2594⟩,⟨Z3456,(R Z7641 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5533 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,(R Z6467 u104 104),Z1828,Z1828⟩,⟨(R u127 Z2834 127),(R Z6990 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R Z7714 u94 94) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4754,(R (R Z7824 u44 44) u104 104),(R u12 Z146 12)⟩,⟨(R u88 Z1158 88),Z5879,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2219,(R Z6631 u104 104),Z2219,Z2219⟩,⟨(R u63 Z3127 63),(R Z7144 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z378 u24 24),Z5114,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6086,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6736,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7448 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5265 u20 20) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,Z6292,Z1510,Z1510⟩,⟨(R Z2670 u20 20),Z6870,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3505,(R Z7658 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z755 79),Z5580,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1887,(R (R Z6514 u44 44) u94 94),Z1887,Z1887⟩,⟨(R Z2884 u24 24),(R Z7019 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3716,(R Z7732 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4781 u20 20) u84 84),Z7841,(R u1 Z201 1)⟩,⟨Z1235,Z5970,Z1235,Z1235⟩,⟨Z2314,(R Z6656 u44 44),Z2314,Z2314⟩,⟨Z3192,(R Z7164 u44 44),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z440 65),Z5156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z6126 u94 94),Z1371,Z1371⟩,⟨(R u49 Z2509 49),Z6783,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7571 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z679,(R (R Z5288 u20 20) u84 84),Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6338,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2717 49),(R Z6892 u99 99),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3575,Z7675,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5663 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2002,(R Z6541 u104 104),Z2002,Z2002⟩,⟨(R u113 Z2943 113),Z7066,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3762,Z7755,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z7761 u44 44),(R u1 Z8 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R Z5677 u38 38) u102 102),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R Z2028 u99 99) u104 104),Z6548,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2955 113),(R Z7075 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4817 u38 38) u102 102),(R Z7847 u44 44),(R u65 Z225 65)⟩,⟨Z1251,Z5990,Z1251,Z1251⟩,⟨Z2328,Z6663,Z2328,Z2328⟩,⟨Z3198,Z7169,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5162 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R Z6135 u99 99),Z1382,Z1382⟩,⟨(R u49 Z2518 49),(R Z6811 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z7581 u94 94) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z689,(R (R Z5303 u20 20) u84 84),Z689,Z689⟩,⟨(R Z1627 u24 24),Z6402,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2732 113),Z6898,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,(R Z7680 u44 44),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R (R Z7782 u44 44) u99 99),(R u1 Z40 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5753 u38 38) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2083,(R (R Z6574 u99 99) u104 104),Z2083,Z2083⟩,⟨(R (R Z3014 u106 106) u124 124),Z7112,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z275,(R (R Z4871 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1286 u81 81),Z6019,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2352,(R Z6686 u44 44),Z2352,Z2352⟩,⟨(R Z3229 u94 94),(R Z7345 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u124 124),Z6158,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6831 u94 94),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3399,(R Z7623 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u94 94),Z5509,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1786 u33 33),Z6439,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2781,(R Z6973 u99 99),Z2781,Z2781⟩,⟨Z3644,(R Z7696 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R Z7811 u44 44),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5807 u38 38) u102 102),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2146 42),(R Z6603 u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3068 u124 124),Z7129,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5072 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1303 18),Z6062,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2398 u102 102),Z6711,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),(R Z7425 u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5250 u20 20) u84 84),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1493,Z6262,Z1493,Z1493⟩,⟨(R u113 Z2621 113),(R Z6853 u99 99),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7646,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),Z5547,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1844 u44 44),Z6482,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 Z2847 127),(R Z6996 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3690,(R Z7719 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z180,Z4767,(R Z7829 u104 104),Z180⟩,⟨Z1167,Z5939,Z1167,Z1167⟩,⟨(R Z2241 u99 99),(R Z6640 u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3153 127),(R Z7152 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z5129 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,Z6094,Z1341,Z1341⟩,⟨Z2478,(R Z6741 u104 104),Z2478,Z2478⟩,⟨(R u63 Z3273 63),(R Z7461 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5273 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1521 u22 22),Z6311,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2696 u84 84),(R Z6875 u44 44),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3524,Z7663,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),Z5597,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1897 u33 33),(R Z6523 u94 94),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u88 Z2898 88),(R Z7027 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3733,(R Z7741 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7766,(R u65 Z19 65)⟩,⟨Z917,Z5712,Z917,Z917⟩,⟨Z2037,Z6554,Z2037,Z2037⟩,⟨Z2965,Z7095,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4838,Z7851,(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),(R Z5995 u99 99),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2338,Z6670,Z2338,Z2338⟩,⟨Z3208,Z7295,Z3208,Z3208⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z5178,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1392,(R Z6142 u104 104),Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6819,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R Z7590 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z695,(R (R Z5311 u20 20) u84 84),Z695,Z695⟩,⟨(R Z1631 u24 24),Z6411,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2743 113),Z6920,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7684,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R (R Z7789 u44 44) u99 99),(R u1 Z44 1)⟩,⟨Z1038,(R (R Z5758 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2121,(R (R Z6583 u44 44) u99 99),Z2121,Z2121⟩,⟨Z3018,Z7116,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z285 86),Z4878,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1291,Z6026,Z1291,Z1291⟩,⟨(R u42 Z2360 42),Z6694,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3237 63),Z7356,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5232 u20 20) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6163,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2568 113),(R Z6836 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R (R Z7634 u94 94) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z726 15),Z5520,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1791 u33 33),Z6448,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u86 Z2794 86),Z6979,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3651,(R (R Z7704 u94 94) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7817,(R u65 Z115 65)⟩,⟨Z1129,(R (R Z5813 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u42 Z2156 42),Z6616,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3086 60),Z7133,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u79 Z346 79),Z5104,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,(R Z6073 u104 104),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6720 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7431,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5257 u20 20) u84 84),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R Z1497 u94 94),(R Z6274 u44 44),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2635 113),(R Z6863 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7650,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5553 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1864,(R Z6494 u94 94),Z1864,Z1864⟩,⟨Z2855,(R (R Z7004 u44 44) u99 99),Z2855,Z2855⟩,⟨Z3697,(R (R Z7724 u44 44) u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4773 u20 20) u84 84),(R Z7833 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5954,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6646 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3164 127),(R Z7156 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),Z5138,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z6107,Z1350,Z1350⟩,⟨Z2496,Z6745,Z2496,Z2496⟩,⟨(R u127 Z3294 127),(R Z7471 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1526 u22 22),(R Z6322 u104 104),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2700,Z6880,Z2700,Z2700⟩,⟨Z3553,(R (R Z7668 u44 44) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5619 u38 38) u102 102),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6530 u94 94),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2912,Z7032,Z2912,Z2912⟩,⟨Z3747,(R Z7748 u104 104),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7770 u99 99),(R u65 Z25 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5720 u38 38) u102 102),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2047,Z6559,Z2047,Z2047⟩,⟨(R u60 (R u42 Z2977 42) 60),(R Z7102 u44 44),(R u60 (R u42 Z2977 42) 60),(R u60 (R u42 Z2977 42) 60)⟩⟩,⟨⟨Z244,(R (R Z4850 u38 38) u102 102),Z244,Z244⟩,⟨Z1265,(R Z6003 u104 104),Z1265,Z1265⟩,⟨Z2342,(R Z6675 u44 44),Z2342,Z2342⟩,⟨Z3215,Z7333,Z3215,Z3215⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5211 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u60 Z1401 60),Z6147,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6823,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3373,(R (R Z7598 u99 99) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z704,Z5430,Z704,Z704⟩,⟨Z1712,(R Z6422 u104 104),Z1712,Z1712⟩,⟨Z2753,Z6931,Z2753,Z2753⟩,⟨Z3620,(R (R Z7688 u94 94) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R (R Z7798 u44 44) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5791 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6590 u99 99),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 (R u60 Z3025 60) 63),(R (R Z7121 u94 94) u104 104),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z300,(R (R Z5061 u20 20) u84 84),Z300,Z300⟩,⟨Z1295,Z6031,Z1295,Z1295⟩,⟨(R Z2372 u38 38),Z6699,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5237 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,Z6168,Z1454,Z1454⟩,⟨(R u113 Z2573 113),(R Z6841 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R (R Z7638 u44 44) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),Z5528,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1822,(R Z6458 u99 99),Z1822,Z1822⟩,⟨(R u63 Z2814 63),(R (R Z6985 u94 94) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R Z7711 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R Z7821 u104 104),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),Z5853,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,⟨(R u60 (R Z3096 u44 44) 60),(R (R Z7138 u99 99) u104 104),(R u60 (R Z3096 u44 44) 60),(R u60 (R Z3096 u44 44) 60)⟩⟩,⟨⟨(R Z374 u24 24),Z5110,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1318,(R Z6082 u44 44),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6727,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u60 Z3265 60) 63),(R (R Z7439 u44 44) u94 94),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5262 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1504,Z6286,Z1504,Z1504⟩,⟨Z2653,(R Z6867 u104 104),Z2653,Z2653⟩,⟨Z3498,(R (R Z7655 u44 44) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5558 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1868 u99 99),(R (R Z6506 u94 94) u104 104),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2876,(R Z7016 u104 104),Z2876,Z2876⟩,⟨Z3707,(R Z7729 u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4778 u20 20) u84 84),Z7837,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5959,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2295,(R Z6651 u104 104),Z2295,Z2295⟩,⟨Z3177,Z7160,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5148 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z6120,Z1366,Z1366⟩,⟨Z2503,Z6776,Z2503,Z2503⟩,⟨(R Z3316 u124 124),(R Z7479 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z669,(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6332 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6889,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R Z7672 u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5654 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6538,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z7057 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3759,(R Z7752 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3814,(R (R Z7778 u99 99) u104 104),(R u1 Z36 1)⟩,⟨Z961,Z5727,Z961,Z961⟩,⟨(R Z2051 u38 38),Z6566,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2998,Z7108,Z2998,Z2998⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4864,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,(R Z6012 u44 44),Z1280,Z1280⟩,⟨Z2347,(R Z6680 u44 44),Z2347,Z2347⟩,⟨(R Z3225 u94 94),Z7339,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5222 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u60 (R u12 Z1410 12) 60),(R Z6152 u44 44),(R u60 (R u12 Z1410 12) 60),(R u60 (R u12 Z1410 12) 60)⟩,⟨(R u49 Z2544 49),Z6827,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7616 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z712,Z5463,Z712,Z712⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R Z6432 u44 44),(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6961,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3637,(R (R Z7692 u44 44) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,Z7805,(R Z87 u82 82)⟩,⟨(R u86 Z1057 86),(R (R Z5802 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2142 42),(R Z6596 u99 99),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3057 127),(R Z7125 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5065 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1299 18),Z6050,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2390,Z6705,Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7396,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5246 u20 20) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z6254,Z1471,Z1471⟩,⟨(R u49 Z2597 49),Z6847,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z7642 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),Z5538,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1830,Z6470,Z1830,Z1830⟩,⟨(R u127 Z2837 127),(R Z6992 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,(R (R Z7715 u94 94) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4755,(R (R Z7825 u44 44) u104 104),(R u12 Z152 12)⟩,⟨(R u88 Z1159 88),Z5883,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2236 u99 99),(R Z6632 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 Z3128 63),(R Z7145 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z379 u24 24),Z5115,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6087,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2454,(R Z6737 u94 94),Z2454,Z2454⟩,⟨(R u63 (R u60 Z3269 60) 63),Z7450,(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5267 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1512,Z6298,Z1512,Z1512⟩,⟨Z2679,Z6871,Z2679,Z2679⟩,⟨Z3517,(R Z7659 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),Z5581,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z6516 u44 44) u94 94),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨Z2886,(R Z7020 u104 104),Z2886,Z2886⟩,⟨Z3718,(R (R Z7734 u99 99) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4783 u20 20) u84 84),(R Z7843 u44 44),(R u1 Z206 1)⟩,⟨Z1239,Z5978,Z1239,Z1239⟩,⟨Z2318,Z6658,Z2318,Z2318⟩,⟨Z3194,(R Z7165 u44 44),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5157 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z6128 u94 94),Z1375,Z1375⟩,⟨(R u49 Z2510 49),(R Z6786 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z7573 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z680,(R (R Z5289 u20 20) u84 84),Z680,Z680⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6339,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2718 49),(R Z6894 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3578,Z7676,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z793 79),Z5671,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z6542 u104 104),Z2019,Z2019⟩,⟨(R u113 Z2946 113),Z7067,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3763,Z7756,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38094 ok38094)
