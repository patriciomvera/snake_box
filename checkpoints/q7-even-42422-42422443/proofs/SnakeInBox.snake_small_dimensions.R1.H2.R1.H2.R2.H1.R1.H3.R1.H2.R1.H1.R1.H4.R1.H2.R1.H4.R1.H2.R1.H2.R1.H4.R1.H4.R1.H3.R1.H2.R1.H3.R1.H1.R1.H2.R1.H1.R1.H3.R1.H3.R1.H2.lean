import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s27401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837759150552727568) (lf 57349) (lf 57349)) (node (lf 1053944579064422562) (lf 100061195714604) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713499443340) (lf 7231925392399170682888) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 972885278900027460) (lf 2023543) (lf 2023543))) (node (node (lf 80396297311661228071944203) (lf 981897979403911246) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915996995733) (lf 837769591886659638) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 103364025614356) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 68727329366077)) (node (node (lf 12013707411) (lf 119852807553052) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 1135039055815114836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 11946033202) (lf 1876131) (lf 1876131)) (lf 3326221)) (node (node (lf 4093878285) (lf 1135043453861691420) (lf 4093878285) (lf 4093878285)) (node (lf 14430101703) (lf 1004421475300212774) (lf 14430101703) (lf 14430101703)) (node (lf 68726792233005) (lf 7969885243834116915238) (lf 68726792233005) (lf 68726792233005)) (lf 3178833))) (node (node (node (lf 1597575) (lf 13086916636) (lf 1597575) (lf 1597575)) (node (lf 11745452175) (lf 138546787123244) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 6789068428839538032652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440393785) (lf 134148204101712) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 80999653353768227677749252) (lf 810727101253877776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93696104730989123407757334) (lf 1116994970222854202) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 7748461254658811691028) (lf 8120901717) (lf 8120901717)) (lf 2105583)) (node (node (lf 98966046916740) (lf 837765192095219740) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738221912093) (lf 1099000913752653832) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 111063291478076) (lf 16443580645) (lf 16443580645)) (lf 3309867)) (node (node (lf 1826967) (lf 927840484519739432) (lf 1826967) (lf 1826967)) (node (lf 15638143113) (lf 1099000917779185732) (lf 15638143113) (lf 15638143113)) (node (lf 16040943791) (lf 7969840217733447778360) (lf 16040943791) (lf 16040943791)) (lf 3440993))) (node (node (node (lf 13221666949) (lf 136350381572136) (lf 13221666949) (lf 13221666949)) (node (lf 32439284441139) (lf 138546787287084) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 134149814779916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905775456441)) (node (node (lf 5301985295) (lf 810727102059282448) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813353) (lf 138546787287104) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956382669815962) (lf 7969939277134040809492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067521)) (node (node (lf 12416376969) (lf 1080966172666970140) (lf 12416376969) (lf 12416376969)) (node (lf 516151) (lf 1004421474092253204) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 13288210502) (lf 16577781927) (lf 16577781927)) (lf 3277113)) (node (node (lf 1466531) (lf 136347495432232) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 122609640243282) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 9002956965054864048184) (lf 16577896691) (lf 16577896691)) (lf 3195245))) (node (node (node (lf 22541129293831) (lf 963870386754863158) (lf 22541129293831) (lf 22541129293831)) (node (lf 8929061900174174208146) (lf 1080962874132135988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158341) (lf 7969876222341210996748) (lf 64327135158341) (lf 64327135158341)) (lf 9445854497302006923448)) (node (node (lf 10035389081661512728584) (lf 9150512881256066826256) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064487979) (lf 9298140910026889052236) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 134151559610406) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 972878684649324680) (lf 1135019264605519900) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1663171) (lf 13557555274) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 16375513168) (lf 16712081641) (lf 16712081641)) (lf 3342661)) (node (node (lf 57727112241161) (lf 1117010363385823272) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315497035) (lf 9002677715489687502856) (lf 7315497035) (lf 7315497035)) (node (lf 112434676557187077582389300) (lf 1098981670956695612) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3375481)))) (node (node (node (node (lf 548869) (lf 1134996725959720976) (lf 548869) (lf 548869)) (node (lf 33538124898317) (lf 927843783054671916) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 828737103596027912) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 1044943972449714246) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624254603) (lf 138551552344148) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 100061195796534) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 9932767252) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719037)) (node (node (lf 12013756563) (lf 98959536521244) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026797) (lf 122609103093823) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 134152364916786) (lf 1892515) (lf 1892515)) (lf 3178773)) (node (node (lf 10551816850932691550222) (lf 4295327784) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14430036103) (lf 122607492530226) (lf 14430036103) (lf 14430036103)) (node (lf 110016824881924623630434348) (lf 7969822195638356869162) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3342673))) (node (node (node (lf 1089541) (lf 138549404860444) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 981896874993221676) (lf 16040452239) (lf 16040452239)) (node (lf 5436465169) (lf 93467883945996) (lf 5436465169) (lf 5436465169)) (lf 66528306077753)) (node (node (lf 81000834017453136398098436) (lf 1080943082922639376) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101717107859607) (lf 9298239979323086733370) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885015) (lf 846758099175309332) (lf 16711885015) (lf 16711885015)) (lf 2056431)) (node (node (lf 1237139) (lf 98961684070428) (lf 1237139) (lf 1237139)) (node (lf 68723570810925) (lf 1004410478438940684) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 127555966140476) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 2214830097) (lf 918834384642424872) (lf 2214830097) (lf 2214830097)) (node (lf 127557845958792) (lf 1004421477447696454) (lf 127557845958792) (lf 127557845958792)) (node (lf 8855513644349823500462) (lf 882806687403638840) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 10939269164) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319406406267060242) (lf 1135043453861691436) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1089990970954113218) (lf 7453313345080875483148) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 141303956283577)) (node (node (lf 13892722831) (lf 927820693310537744) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136297) (lf 1135043453861691456) (lf 66524279136297) (lf 66524279136297)) (node (lf 745501) (lf 93469628776486) (lf 745501) (lf 745501)) (lf 1056881)) (node (node (lf 12416458901) (lf 113254932676636) (lf 12416458901) (lf 12416458901)) (node (lf 1564847) (lf 14966636582) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 13288439878) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 88859811084653856798556166) (lf 981896874993221672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456770) (lf 1099000919121363032) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880275) (lf 1098979471933669432) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 102265520652346) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 31339638579221) (lf 9298077846437966217268) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852466261) (lf 909804097791148044) (lf 7852466261) (lf 7852466261)) (lf 16980599027)) (node (node (lf 9731940489) (lf 1116971880478834704) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648923) (lf 1080977167783460942) (lf 103916399648923) (lf 103916399648923)) (node (lf 8657772625) (lf 108863060230186) (lf 8657772625) (lf 8657772625)) (lf 3326211)) (node (node (lf 3959660571) (lf 1080977167783411740) (lf 3959660571) (lf 3959660571)) (node (lf 11953868503918561476612) (lf 14094426194) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742763) (lf 127557845188696) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 32438747504683) (lf 95663149137964) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162629) (lf 101164197019656) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905641320629) (lf 9002956967253887303740) (lf 136905641320629) (lf 136905641320629)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4496654364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351112876580225036) (lf 1116994970222805036) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12322920481182758551566) (lf 9002839845076273135624) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577880279) (lf 1044946171472969802) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624369291) (lf 79169132396560) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675520925874) (lf 963870381587464246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8191327264458147414166) (lf 9932996628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139105000128700)) (node (node (lf 1220629) (lf 112155286667292) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 12818907144) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 111063023042616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 1564833) (lf 117653515894824) (lf 1564833) (lf 1564833)) (node (lf 15637995717) (lf 122607895183416) (lf 15637995717) (lf 15637995717)) (node (lf 7584211023) (lf 1044928579286925354) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 102265520603176) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959233624260750) (lf 113255335444524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 107761535320076) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445950812216)) (node (node (lf 918813498284261508) (lf 918813493921415184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 1080976068271767616) (lf 135801968418967) (lf 135801968418967)) (node (lf 6107586587) (lf 9002857866071852417044) (lf 6107586587) (lf 6107586587)) (lf 2023647)) (node (node (lf 12282159251) (lf 100059853537308) (lf 12282159251) (lf 12282159251)) (node (lf 12685099188) (lf 14966489108) (lf 12685099188) (lf 12685099188)) (node (lf 6912794663) (lf 111063828348996) (lf 6912794663) (lf 6912794663)) (lf 3227955)) (node (node (lf 270353) (lf 1116992771199516712) (lf 270353) (lf 270353)) (node (lf 99740291233317385855918146) (lf 1004421477716131914) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323209296) (lf 9002893914660080746552) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342691))) (node (node (node (lf 11208302727) (lf 119857706909740) (lf 11208302727) (lf 11208302727)) (node (lf 102816485367955) (lf 819754092523339828) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929206034056095482002) (lf 828739304498331660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141303956185305)) (node (node (lf 13892706439) (lf 918813494458548240) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 8855365009061525962828) (lf 66524816023593) (lf 66524816023593)) (node (lf 696397) (lf 107763280150566) (lf 696397) (lf 696397)) (lf 17249050865)) (node (node (lf 14564139157) (lf 136347495432220) (lf 14564139157) (lf 14564139157)) (node (lf 11806492703664705601568) (lf 14966734898) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 118760812511306) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3506497)) (node (node (lf 127005338427527) (lf 113255335444520) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 6789032397843495747592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16309182643) (lf 7969876248729490063420) (lf 16309182643) (lf 16309182643)) (lf 3506545))) (node (node (node (lf 1122439) (lf 1080966176089964602) (lf 1122439) (lf 1122439)) (node (lf 64324987412501) (lf 981883680853753908) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 8560262104693537964044) (lf 64327403610133) (lf 64327403610133)) (lf 16846315739)) (node (node (lf 1204243) (lf 2953117724) (lf 1204243) (lf 1204243)) (node (lf 138001394393243) (lf 9150666037728258162766) (lf 138001394393243) (lf 138001394393243)) (node (lf 876645) (lf 127554758180906) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 12550627467) (lf 131948912214044) (lf 12550627467) (lf 12550627467)) (node (lf 15369609413) (lf 15570821224) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 134155988795496) (lf 16040943787) (lf 16040943787)) (lf 3195211)) (node (node (lf 90068884478223274941366282) (lf 98960341893164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 111059801817096) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641205941) (lf 1098981670956924988) (lf 136905641205941) (lf 136905641205941)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 10939269148) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 5637668908) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 1098953083654373384) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577650871) (lf 118754504278096) (lf 16577650871) (lf 16577650871))) (node (node (lf 24740957921293) (lf 981863889643995152) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 918836583665762362) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 9002758786880050085908) (lf 1777753) (lf 1777753)) (lf 974959)) (node (node (lf 10182981059645083369476) (lf 119852807585820) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860061) (lf 122604673957896) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 12348915768) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 1564827) (lf 918829986595848232) (lf 1564827) (lf 1564827)) (node (lf 15637995657) (lf 1004413780731969604) (lf 15637995657) (lf 15637995657)) (node (lf 16175194343) (lf 8560136024794692288562) (lf 16175194343) (lf 16175194343)) (lf 3277145))) (node (node (node (lf 10000343173) (lf 10939433000) (lf 10000343173) (lf 10000343173)) (node (lf 16107552912) (lf 117653516222508) (lf 16107552912) (lf 16107552912)) (node (lf 47834460741651) (lf 115458116829196) (lf 47834460741651) (lf 47834460741651)) (lf 136905775554793)) (node (node (lf 112159850864772) (lf 1116971880478507024) (lf 112159850864772) (lf 112159850864772)) (node (lf 9076653869361651826838) (lf 117653516222528) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 9002893894868871446548) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 102258876825628) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198964) (lf 1004411578487455764) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638257831) (lf 127556503011396) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 352291) (lf 1135009369000722472) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 122610042732624) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 972878680488017976) (lf 1990771) (lf 1990771)) (lf 3260777))) (node (node (node (lf 13355901063) (lf 95668451049518) (lf 13355901063) (lf 13355901063)) (node (lf 133603213598867) (lf 9297996781644673400884) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369429) (lf 7969840193544191967244) (lf 48933972369429) (lf 48933972369429)) (lf 9445854497302812360920)) (node (node (lf 18143082815497) (lf 927820693713305616) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622839) (lf 1080976068271833164) (lf 16711622839) (lf 16711622839)) (node (lf 630813) (lf 115459861659686) (lf 630813) (lf 630813)) (lf 3187075)) (node (node (lf 14564139145) (lf 963882476215304220) (lf 14564139145) (lf 14564139145)) (node (lf 614467) (lf 13153894463) (lf 614467) (lf 614467)) (node (lf 16712016103) (lf 14093533264) (lf 16712016103) (lf 16712016103)) (lf 3195205)) (node (node (lf 1035927981061849222) (lf 119852807913512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 6936642379230459625480) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867061) (lf 7969885255928744820796) (lf 68727597867061) (lf 68727597867061)) (lf 3277173))) (node (node (node (lf 1138699) (lf 112161125466188) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 8855401024664405458996) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 91269397528596) (lf 64327135043605) (lf 64327135043605)) (lf 16846119099)) (node (node (lf 5570256915) (lf 4295295004) (lf 5570256915) (lf 5570256915)) (node (lf 138001260044443) (lf 1080983764853276756) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 103366038880306) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457291)) (node (node (lf 2214830093) (lf 1080983764853276700) (lf 2214830093) (lf 2214830093)) (node (lf 1630279) (lf 16376127604) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 7305757421183091310630) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359055)) (node (node (lf 129205167055019) (lf 1135006070465789996) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315496973) (lf 127552476479496) (lf 7315496973) (lf 7315496973)) (node (lf 1135043461982863540) (lf 1098986069003206724) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 89619861864464) (lf 90117) (lf 90117)) (node (lf 1053937981793255562) (lf 1116992771199516716) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758972044) (lf 7748434226463977652232) (lf 13758972044) (lf 13758972044)) (node (lf 8121147479) (lf 9002983993249698086980) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 1135020366734786638) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460787) (lf 9150422830154240180278) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104419557713788950) (lf 107762072190996) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389566525)) (node (node (lf 14161191059) (lf 131948911853596) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1135043453861691476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 118759201898546) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 85835946946058649289785356) (lf 98959536521256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503843527) (lf 860290894866645042) (lf 15503843527) (lf 15503843527)) (node (lf 110016824881924623630630988) (lf 972868784883367974) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211601))) (node (node (node (lf 1204363) (lf 119857706909724) (lf 1204363) (lf 1204363)) (node (lf 16040452267) (lf 927853678659469356) (lf 16040452267) (lf 16040452267)) (node (lf 5436465229) (lf 666609716033650700) (lf 5436465229) (lf 5436465229)) (node (lf 70926621122665) (lf 9002984000946279481426) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 81000833945388945089052676) (lf 918813493921382416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957927) (lf 1135009369000771642) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248486510676) (lf 8560117993903508357140) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2105567)) (node (node (lf 1237015) (lf 95661806960668) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 12818939916) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 12617121852) (lf 15638241477) (lf 15638241477)) (lf 3326251)) (node (node (lf 1564815) (lf 98961684070440) (lf 1564815) (lf 1564815)) (node (lf 127557845958852) (lf 1004413780866187334) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040911055) (lf 8560136028093227171896) (lf 16040911055) (lf 16040911055)) (lf 3473761))) (node (node (node (lf 882786900221427845) (lf 138549404860456) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 92487031319406406334308386) (lf 1117010363385823276) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605361377491) (lf 6789149493632830849036) (lf 133605361377491) (lf 133605361377491)) (lf 136905775325369)) (node (node (lf 9731956875) (lf 7527082309176361648144) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 1080983764853276736) (lf 66524279136309) (lf 66524279136309)) (node (lf 745557) (lf 945837292856688660) (lf 745557) (lf 745557)) (lf 8658034801)) (node (node (lf 14563860617) (lf 1116994970222805020) (lf 14563860617) (lf 14563860617)) (node (lf 516143) (lf 122605479493652) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 115462009143366) (lf 15503777959) (lf 15503777959)) (lf 3309881)) (node (node (lf 1368103) (lf 138546787123240) (lf 1368103) (lf 1368103)) (node (lf 129206375243915) (lf 1098993770618060882) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846332147) (lf 972878681830260792) (lf 16846332147) (lf 16846332147)) (lf 3244397))) (node (node (node (lf 9740061023700435124228) (lf 981884785264377910) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 1135006070465888308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 882782500026875916) (lf 46734814781461) (lf 46734814781461)) (lf 9445854496202495295672)) (node (node (lf 10035389081661512712200) (lf 963849490866536464) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 32439015923739) (lf 9298276018015710412876) (lf 32439015923739) (lf 32439015923739)) (node (lf 729169) (lf 101166478721066) (lf 729169) (lf 729169)) (lf 3285391)) (node (node (lf 972878685320429704) (lf 113255335444508) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1728707) (lf 14966931530) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 118761349382226) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162439)) (node (node (lf 57728185999369) (lf 1135043453861691432) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996941) (lf 91268592222216) (lf 5167996941) (lf 5167996941)) (node (lf 112434528969722038816768052) (lf 7969939299124273365052) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3424633)))) (node (node (node (node (lf 90119) (lf 10939072540) (lf 90119) (lf 90119)) (node (lf 59927477723179) (lf 102260219002924) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523139655) (lf 7969822176946659196936) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130791) (lf 972888576092667978) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476787339) (lf 1135039058432458864) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1116992771199598646) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 115458653700116) (lf 135804116164807) (lf 135804116164807)) (lf 140754468946164)) (node (node (lf 14161240211) (lf 100059182366748) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 1004379691844468744) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 103366441533496) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 1319067) (lf 112155286667304) (lf 1319067) (lf 1319067)) (node (lf 15503777927) (lf 1004410481391730744) (lf 15503777927) (lf 15503777927)) (node (lf 110016824868412175078228012) (lf 9002839863767970807850) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3162451))) (node (node (node (lf 872488965) (lf 138551552344092) (lf 872488965) (lf 872488965)) (node (lf 96218744414351) (lf 1080976068271767596) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 97865930522636) (lf 62127843434513) (lf 62127843434513)) (lf 66528305946681)) (node (node (lf 112709673787531) (lf 1116971880478474256) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669479) (lf 9298276008120105762874) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 7969840197942238478356) (lf 2040025) (lf 2040025)) (lf 2056415)) (node (node (lf 1237127) (lf 1116991671687872540) (lf 1237127) (lf 1237127)) (node (lf 68723570810909) (lf 1004421473555382284) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 12617351228) (lf 7047274567) (lf 7047274567)) (lf 3457327)) (node (node (lf 4362346525) (lf 100061195714600) (lf 4362346525) (lf 4362346525)) (node (lf 127557845942408) (lf 1099000917913403462) (lf 127557845942408) (lf 127557845942408)) (node (lf 1974385) (lf 7748515317645549535288) (lf 1974385) (lf 1974385)) (lf 3162467))) (node (node (node (lf 4764917767) (lf 113260637044780) (lf 4764917767) (lf 4764917767)) (node (lf 102816619602099) (lf 7527109347266800336942) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 828739302619283468) (lf 981902380672499858) (lf 981902380672499858)) (lf 136905641238745)) (node (node (lf 11745222795) (lf 79170474868752) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 927853679062138956) (lf 35737953542185) (lf 35737953542185)) (node (lf 6107602973) (lf 97867675353126) (lf 6107602973) (lf 6107602973)) (lf 8657969217)) (node (node (lf 14563942549) (lf 5637668892) (lf 14563942549) (lf 14563942549)) (node (lf 11806208975238779568160) (lf 12819185706) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 134153707094086) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)) (node (node (lf 88859811120682653817520134) (lf 1080976068271767592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 134155384815724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880243) (lf 7453367414664683094076) (lf 16577880243) (lf 16577880243)) (lf 3375473))) (node (node (node (lf 1188972292932182022) (lf 927843788759089210) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 64325255864371) (lf 927840484922605620) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385237) (lf 9002920912068589207564) (lf 5973385237) (lf 5973385237)) (lf 16980599019)) (node (node (lf 10805715085) (lf 1134986279256752144) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393267) (lf 1117005965339295822) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973352481) (lf 111062083518506) (lf 5973352481) (lf 5973352481)) (lf 3350935)) (node (node (lf 6107144219) (lf 1135020364117164060) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 14966997074) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 14496399448) (lf 7449960523) (lf 7449960523)) (lf 3293511)) (node (node (lf 25841543503883) (lf 1116988373152940076) (lf 25841543503883) (lf 25841543503883)) (node (lf 44535388872717) (lf 103363220307976) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 8560262131081817030716) (lf 139104664576181) (lf 139104664576181)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 95668450738204) (lf 1106053) (lf 1106053)) (node (lf 1351139265865949196) (lf 1135009369000722476) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12322920481182758518798) (lf 846751502105542664) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880247) (lf 972892974139195472) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 918813493921284112) (lf 13624500363) (lf 13624500363)) (node (lf 1098979476296319124) (lf 1080963973643927606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571222) (lf 134150351650836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754468896956)) (node (node (lf 46732801187861) (lf 113254932512796) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860085) (lf 14966390792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 12348686392) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 1826977) (lf 131948911886376) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 1004418177973239864) (lf 13356277897) (lf 13356277897)) (node (lf 7449960527) (lf 6936804531906789441586) (lf 7449960527) (lf 7449960527)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 10939269160) (lf 4630618117) (lf 4630618117)) (node (lf 16174669969) (lf 1080977167783411756) (lf 16174669969) (lf 16174669969)) (node (lf 12396716465226540220432) (lf 108861046964236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 113643491687329514818043960)) (node (node (lf 918813498284261508) (lf 927820693310373904) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 1117004865827602496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8255135819) (lf 882786896194338836) (lf 8255135819) (lf 8255135819)) (lf 2023615)) (node (node (lf 14429642899) (lf 918834384642424860) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198964) (lf 1004393986301149204) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040927463) (lf 13153992772) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 532513) (lf 1135007169977434152) (lf 532513) (lf 532513)) (node (lf 99739700883462732043010058) (lf 122609103372362) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194345) (lf 909828285167910968) (lf 16175194345) (lf 16175194345)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 136350381572140) (lf 11208351879) (lf 11208351879)) (node (lf 133603213615283) (lf 819754093865517108) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973385299) (lf 9002839847275296391180) (lf 5973385299) (lf 5973385299)) (lf 141303956185273)) (node (node (lf 13892968591) (lf 7896125277042280857616) (lf 13892968591) (lf 13892968591)) (node (lf 11511056563710617616424) (lf 9150512914241415659596) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1024085) (lf 108862791794726) (lf 1024085) (lf 1024085)) (lf 17249018097)) (node (node (lf 12416458889) (lf 138546787123228) (lf 12416458889) (lf 12416458889)) (node (lf 11806492703664705568800) (lf 12819300408) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028456) (lf 127556905664586) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522881)) (node (node (lf 819750800901554310) (lf 1080977167783411752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 6936606350433440595976) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 8560172059089269456956) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539313))) (node (node (node (lf 9731907717) (lf 1135009371618508858) (lf 9731907717) (lf 9731907717)) (node (lf 33538930286613) (lf 1080962874132299828) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852433477) (lf 972854492574449676) (lf 7852433477) (lf 7852433477)) (lf 16846315707)) (node (node (lf 3422724115) (lf 98959536488476) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 981902372551442516) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 11409391658) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 14698111115) (lf 136347495596060) (lf 14698111115) (lf 14698111115)) (node (lf 13758931077) (lf 15571083368) (lf 13758931077) (lf 13758931077)) (node (lf 16846250187) (lf 16375513196) (lf 16846250187) (lf 16846250187)) (lf 3244363)) (node (node (lf 90068884532266470469812234) (lf 918833285130780716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315497029) (lf 9127460872) (lf 7315497029) (lf 7315497029)) (node (lf 139104664461493) (lf 909834884116725828) (lf 139104664461493) (lf 139104664461493)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 112161125400604) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852366) (lf 117653516058668) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 9002956938666584981512) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9150697582724241866934) (lf 1098997064119550032) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42333143965709) (lf 1080943082922541072) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 102260219052090) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 6936804515414115024916) (lf 5973401685) (lf 5973401685)) (lf 14093889000144529899582)) (node (node (lf 83418980840616371454885892) (lf 131948911886364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977645) (lf 1004418174752014344) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 134152767569976) (lf 7852630117) (lf 7852630117)) (lf 3457321)) (node (node (lf 1826971) (lf 819754091852234792) (lf 1826971) (lf 1826971)) (node (lf 15638143173) (lf 1004418178778546244) (lf 15638143173) (lf 15638143173)) (node (lf 16175194319) (lf 846774593728774194) (lf 16175194319) (lf 16175194319)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 117658683621416) (lf 13221568645) (lf 13221568645)) (node (lf 16107552912) (lf 119852807913516) (lf 16107552912) (lf 16107552912)) (node (lf 63228026216531) (lf 118756651761676) (lf 63228026216531) (lf 63228026216531)) (lf 136905775554777)) (node (node (lf 3154255887) (lf 1134986279256424464) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 119852807913536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 945837291111841812) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105473)) (node (node (lf 10134659209) (lf 918836583665713180) (lf 10134659209) (lf 10134659209)) (node (lf 16912982196) (lf 1004413777510744084) (lf 16912982196) (lf 16912982196)) (node (lf 16040911047) (lf 13154222148) (lf 16040911047) (lf 16040911047)) (lf 3424567)) (node (node (lf 417827) (lf 112155286831144) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 14966161488) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 1044936275599687736) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 837769597188259894) (lf 13356032135) (lf 13356032135)) (node (lf 6863008549520194945170) (lf 918833285130879028) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933445) (lf 846753703007846412) (lf 5704933445) (lf 5704933445)) (lf 9445854497302812360888)) (node (node (lf 44531361882121) (lf 7896134284241535614992) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622837) (lf 1117004865827668044) (lf 16711622837) (lf 16711622837)) (node (lf 1024029) (lf 118758396592166) (lf 1024029) (lf 1024029)) (lf 3195139)) (node (node (lf 828750302433935496) (lf 981896874993221660) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 680003) (lf 13154902084) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 14496235600) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 8486322024707295297670) (lf 131948912214056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 7231790284410349322248) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528305913909) (lf 7969903270327254335548) (lf 66528305913909) (lf 66528305913909)) (lf 3309941))) (node (node (node (lf 2885787659) (lf 1135019264605519907) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 8855419039062914973748) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 93468420816916) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 5570453523) (lf 112155286634524) (lf 5570453523) (lf 5570453523)) (node (lf 7010609527555859234970) (lf 1117012562409111636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 107764085456946) (lf 1892581) (lf 1892581)) (lf 3178765)) (node (node (lf 33537050976269) (lf 1117012562409111580) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 16376389748) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478765) (lf 7748515307749944885286) (lf 68726792478765) (lf 68726792478765)) (lf 3457359)) (node (node (lf 129204361715851) (lf 837769590141796396) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713566560397) (lf 9127690248) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117027414004498612) (lf 7969939303522319876164) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 89619862028304) (lf 155653) (lf 155653)) (node (lf 1053944578863022218) (lf 102258876825644) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 112713499443340) (lf 9002812823478508863496) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 972886377069412422) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 119857706909780) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 9297996782744185028662) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713690646) (lf 108861583835156) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8389500989)) (node (node (lf 12013723795) (lf 136347495235612) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 122605479125012) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 127555295051826) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 270359) (lf 100059182366760) (lf 270359) (lf 270359)) (node (lf 13893165191) (lf 1004411580500721714) (lf 13893165191) (lf 13893165191)) (node (lf 110016824881924623630630956) (lf 1098969576328790054) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3244369))) (node (node (node (lf 1335435) (lf 119859854393372) (lf 1335435) (lf 1335435)) (node (lf 11745419407) (lf 112155823800364) (lf 11745419407) (lf 11745419407)) (node (lf 44535523155985) (lf 7969660049559096819724) (lf 44535523155985) (lf 44535523155985)) (lf 70926621122617)) (node (node (lf 81000834017446539126980612) (lf 927820693310341136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957911) (lf 927843783457488954) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 9002839851673342902292) (lf 16711885015) (lf 16711885015)) (lf 2105535)) (node (node (lf 5838659603) (lf 837768490630152220) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 14966423564) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 115461338054716) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 1826959) (lf 1135006070465789992) (lf 1826959) (lf 1826959)) (node (lf 118760544960648) (lf 122608834707526) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911023) (lf 9002857885863061717048) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 1105927) (lf 100066497314860) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 1117012562409111596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 6936804511016068513804) (lf 120410953375891) (lf 120410953375891)) (lf 141303956283625)) (node (node (lf 9731956871) (lf 7600869285471334072336) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558569) (lf 1135026961187029056) (lf 35737953558569) (lf 35737953558569)) (node (lf 745549) (lf 9002956945263654748180) (lf 745549) (lf 745549)) (lf 1056889)) (node (node (lf 14564139159) (lf 1135009369000722460) (lf 14564139159) (lf 14564139159)) (node (lf 1564859) (lf 1099000914557960212) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 118760544075846) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326265)) (node (node (lf 30239724216359) (lf 927853678659469352) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 1099000918718709842) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662547) (lf 1044936275868319800) (lf 16443662547) (lf 16443662547)) (lf 3309933))) (node (node (node (lf 1188959098322862084) (lf 1116992774085738550) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 909804095912099852) (lf 64327135158293) (lf 64327135158293)) (lf 8389615707)) (node (node (lf 9731956877) (lf 981863889644453904) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949035) (lf 963883575726997582) (lf 67623924949035) (lf 67623924949035)) (node (lf 1056849) (lf 103365502009386) (lf 1056849) (lf 1056849)) (lf 3293443)) (node (node (lf 972878685320413320) (lf 963883575726948380) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1613893) (lf 1564752) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 14093746258) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 10920940896786378440712) (lf 837765192095219756) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551710733) (lf 93467615510536) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434676543674628493180980) (lf 8560235109484052758588) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 2953076764) (lf 155655) (lf 155655)) (node (lf 59926403964941) (lf 981886979388424236) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 8560117987306438590472) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130775) (lf 1044946171204337738) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624270987) (lf 79167521783824) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 918834385179476022) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606975676)) (node (node (lf 14161436819) (lf 102258474057756) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 1004384089891045384) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 107764488110136) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 1319063) (lf 113254932512808) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 1004411580903374904) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623227781164) (lf 972870983906623530) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 10939105320) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 1117004865827602476) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 101164465455116) (lf 7583965261) (lf 7583965261)) (lf 66527500640313)) (node (node (lf 112709673787525) (lf 1134986279256391696) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 927853678659469376) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8560136008302017871892) (lf 1794139) (lf 1794139)) (lf 2056383)) (node (node (lf 1499287) (lf 1135006070465789980) (lf 1499287) (lf 1499287)) (node (lf 68723570745373) (lf 122604942622732) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 134153036005436) (lf 7047274535) (lf 7047274535)) (lf 3522863)) (node (node (lf 270365) (lf 963870381587218472) (lf 270365) (lf 270365)) (node (lf 58829979639883) (lf 122609103142986) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722695761) (lf 8560172056890246201400) (lf 62129722695761) (lf 62129722695761)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 10939433004) (lf 4765048839) (lf 4765048839)) (node (lf 100617462112403) (lf 7600977388355065577518) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 7969822179145682452492) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905641238713)) (node (node (lf 13892706443) (lf 1080943082922835984) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 7896134317226884448332) (lf 66524816023605) (lf 66524816023605)) (node (lf 6107537437) (lf 101166210285606) (lf 6107537437) (lf 6107537437)) (lf 1056833)) (node (node (lf 12416360585) (lf 119852807749660) (lf 12416360585) (lf 12416360585)) (node (lf 11806492703664705601592) (lf 14966669354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040680) (lf 13556645962) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440961)) (node (node (lf 100617059360903) (lf 1117004865827602472) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 5460866824533992112136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315731) (lf 882808886426894396) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 1188972292932182020) (lf 102265520816186) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 33538661834773) (lf 8043708256622689763380) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610181) (lf 972854491232206860) (lf 64327403610181) (lf 64327403610181)) (lf 16980599003)) (node (node (lf 10805715081) (lf 9150548910053085855760) (lf 10805715081) (lf 10805715081)) (node (lf 103916399583387) (lf 9150548944137946316878) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337443484827680) (lf 11409162282) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3178761)) (node (node (lf 12550627475) (lf 117653516222492) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 14497079384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 134154915053656) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 32438613270539) (lf 819754091852234796) (lf 32438613270539) (lf 32438613270539)) (node (lf 7315529805) (lf 107761266884616) (lf 7315529805) (lf 7315529805)) (node (lf 139104933028069) (lf 9002983988851651575868) (lf 139104933028069) (lf 139104933028069)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 100066497314844) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 112155286831148) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 7748515291257270468616) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577781975) (lf 1098993765584617552) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 927820693310242832) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 1116992771199762486) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 7231871355800711905300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056887)) (node (node (lf 10182836931262867980292) (lf 5637505052) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064438813) (lf 1004403881100640264) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 118759604551736) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 1269911) (lf 136347495268392) (lf 1269911) (lf 1269911)) (node (lf 15638143175) (lf 1004421476508172344) (lf 15638143175) (lf 15638143175)) (node (lf 7449731119) (lf 828760193340211250) (lf 7449731119) (lf 7449731119)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 112161125400616) (lf 4630683653) (lf 4630683653)) (node (lf 1425552) (lf 1117005965339246636) (lf 1425552) (lf 1425552)) (node (lf 1728595) (lf 111060070252556) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848)) (node (node (lf 112159850864778) (lf 79170474704912) (lf 112159850864778) (lf 112159850864778)) (node (lf 9076653869361651925158) (lf 113255335444544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 7748515297854340235284) (lf 120410684874907) (lf 120410684874907)) (lf 1958111)) (node (node (lf 12282159239) (lf 100061195714588) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198964) (lf 1004400583371014164) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577798375) (lf 115461874925636) (lf 16577798375) (lf 16577798375)) (lf 3309875)) (node (node (lf 1319057) (lf 102258876825640) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 1099000918181838922) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952553) (lf 909828287046959160) (lf 17248952553) (lf 17248952553)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 136352529055788) (lf 13355835527) (lf 13355835527)) (node (lf 102816619585683) (lf 837768491032854580) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 7231970430594467725324) (lf 48933972369477) (lf 48933972369477)) (lf 141303956054201)) (node (node (lf 7600842263877932630150) (lf 8855355968876922372112) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289750364200) (lf 963882476215369804) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 696349) (lf 111061815083046) (lf 696349) (lf 696349)) (lf 141304157634800)) (node (node (lf 14563942537) (lf 927853678659469340) (lf 14563942537) (lf 14563942537)) (node (lf 565315) (lf 14966784056) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 13556875338) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 1035927981531652258) (lf 1117005965339246632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 630578719991365640) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 882808888305942588) (lf 2007157) (lf 2007157)) (lf 3178869))) (node (node (node (lf 1122437) (lf 136350381572160) (lf 1122437) (lf 1122437)) (node (lf 64325524332597) (lf 1116991671688134708) (lf 64325524332597) (lf 64325524332597)) (node (lf 5704818709) (lf 9002983962463372509196) (lf 5704818709) (lf 5704818709)) (lf 16846250203)) (node (node (lf 5570207763) (lf 100059182333980) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 1080981565829988436) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 134151828045866) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 14698373275) (lf 138546787287068) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 1564780) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 828753596270444582) (lf 16846250155) (lf 16846250155)) (lf 3293515)) (node (node (lf 90068884532267569981440010) (lf 98961684070444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167947789) (lf 115457848393736) (lf 5167947789) (lf 5167947789)) (node (lf 1135043461982863588) (lf 972885277557784644) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 113260637044764) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 119852807749676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 1044909887589253128) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2039929) (lf 127550597431376) (lf 2039929) (lf 2039929))) (node (node (lf 42334217707533) (lf 1134986279256293392) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 981886979388473402) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 7231952420594004721684) (lf 66526426882133) (lf 66526426882133)) (lf 2105595)) (node (node (lf 12147925139) (lf 136347495268380) (lf 12147925139) (lf 12147925139)) (node (lf 35738221977629) (lf 1004421473286946824) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 107764756545596) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 1237135) (lf 98960341893160) (lf 1237135) (lf 1237135)) (node (lf 14564237449) (lf 1004421477313478724) (lf 14564237449) (lf 14564237449)) (node (lf 16175194287) (lf 972875381953134642) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 119857706909736) (lf 10000375941) (lf 10000375941)) (node (lf 16107552912) (lf 131948912214060) (lf 16107552912) (lf 16107552912)) (node (lf 102158438020456222141603906) (lf 127552744914956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 136905775554745)) (node (node (lf 5301739535) (lf 7527055287578597376016) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 131948912214080) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 972858889278717972) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8658067577)) (node (node (lf 12416376981) (lf 102260219002908) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 122605479264276) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 134153572876356) (lf 16040911015) (lf 16040911015)) (lf 3506487)) (node (node (lf 1368227) (lf 113254932676648) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 134155384815696) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 101162318168120) (lf 7852679219) (lf 7852679219)) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 100066497396790) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273753084066) (lf 927840484519837748) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7852433491) (lf 7453367388276404027404) (lf 7852433491) (lf 7852433491)) (lf 9445854497302812229816)) (node (node (lf 10035389073414974177288) (lf 8043708236831480463376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136351858475188) (lf 1135019264605585484) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827035) (lf 127554489745446) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 972865490509791368) (lf 1080976068271767580) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1614019) (lf 14966882372) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 15570108496) (lf 16175145189) (lf 16175145189)) (lf 3260741)) (node (node (lf 31338833174537) (lf 136347495596072) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996997) (lf 7748299118475156291592) (lf 5167996997) (lf 5167996997)) (node (lf 68727329169461) (lf 972880879511273532) (lf 68727329169461) (lf 68727329169461)) (lf 3342709))) (node (node (node (lf 5033271307) (lf 113255335444515) (lf 5033271307) (lf 5033271307)) (node (lf 101716973740181) (lf 9298140896832749518900) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 97866467393556) (lf 48934106587207) (lf 48934106587207)) (lf 68727732019261)) (node (node (lf 10134659219) (lf 113254932480028) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 1135026961187029076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 108863597101106) (lf 1925349) (lf 1925349)) (lf 3244301)) (node (node (lf 1946329101) (lf 1135026961187029020) (lf 1946329101) (lf 1946329101)) (node (lf 12027736546106338197510) (lf 1004413778718703654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 9002893904764476096550) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)) (node (node (lf 129205167022219) (lf 100059853537324) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758972100) (lf 134149546344456) (lf 13758972100) (lf 13758972100)) (node (lf 1135041812513980596) (lf 8560235113882099269700) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 89619861667856))))) (node (node (node (node (node (lf 286725) (lf 1116982327450206224) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 918836583665713196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758922892) (lf 7231952413996934955016) (lf 13758922892) (lf 13758922892)) (node (lf 7986667575) (lf 1098987168514834502) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476770955) (lf 119859854393428) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 918834384642506806) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 111060607123476) (lf 119311441649815) (lf 119311441649815)) (lf 139105067245757)) (node (node (lf 14161207443) (lf 138546786926620) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026805) (lf 1826879) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 11946262578) (lf 1892547) (lf 1892547)) (lf 3490065)) (node (node (lf 270351) (lf 102258474057768) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 1004413779524010034) (lf 15503909063) (lf 15503909063)) (node (lf 110016382146554406048989228) (lf 9002956955159259398182) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3293521))) (node (node (node (lf 7158066364012550996100) (lf 131952334995484) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 963882476215304236) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 91268860657676) (lf 7583965263) (lf 7583965263)) (lf 66528306077785)) (node (node (lf 81000834017453136196747268) (lf 79170474672144) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669491) (lf 1135009369000935482) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777879) (lf 7231970434992514236436) (lf 1777879) (lf 1777879)) (lf 2056439)) (node (node (lf 5838921751) (lf 98960341893148) (lf 5838921751) (lf 5838921751)) (node (lf 33538661785629) (lf 1004403881369075724) (lf 33538661785629) (lf 33538661785629)) (node (lf 134155989721284) (lf 118759872987196) (lf 134155989721284) (lf 134155989721284)) (lf 3457325)) (node (node (lf 8191210140627507527822) (lf 100059853537320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127556637982856) (lf 1004418178912763974) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040714415) (lf 7453367412465659838520) (lf 16040714415) (lf 16040714415)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 102265520603180) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 1135026961187029036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 7231952416195958210572) (lf 133605361344659) (lf 133605361344659)) (lf 141303956283609)) (node (node (lf 11745239183) (lf 918813493921579024) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 1135039055815114816) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024091) (lf 1044916484659019796) (lf 1024091) (lf 1024091)) (lf 8658034753)) (node (node (lf 10805747849) (lf 112155286831132) (lf 10805747849) (lf 10805747849)) (node (lf 1564855) (lf 12819152934) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 127556637229126) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 112155823800360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768011) (lf 122610042896472) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662515) (lf 9003056044246666379320) (lf 16443662515) (lf 16443662515)) (lf 3342701))) (node (node (node (lf 9740061023700435124228) (lf 1135007172595253302) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286643) (lf 918833285667848244) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973385285) (lf 7969903243938975268876) (lf 5973385285) (lf 5973385285)) (lf 8255266907)) (node (node (lf 9731956873) (lf 1080943082922999824) (lf 9731956873) (lf 9731956873)) (node (lf 103916399648939) (lf 981897974504915022) (lf 103916399648939) (lf 103916399648939)) (node (lf 663585) (lf 107763548586026) (lf 663585) (lf 663585)) (lf 3318163)) (node (node (lf 1269787) (lf 981897974504865820) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115702338) (lf 1826896) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315742795) (lf 134154512400466) (lf 7315742795) (lf 7315742795)) (lf 3227975)) (node (node (lf 1400875) (lf 918829986595848236) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 97865662087176) (lf 5436448837) (lf 5436448837)) (node (lf 139104933028083) (lf 945859283089244220) (lf 139104933028083) (lf 139104933028083)) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 10939105308) (lf 155659) (lf 155659)) (node (lf 59927477723149) (lf 1080966172666970156) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139599) (lf 828737105475076104) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712130743) (lf 972888577434910794) (lf 16712130743) (lf 16712130743))) (node (node (lf 11476885643) (lf 79167790219280) (lf 11476885643) (lf 11476885643)) (node (lf 846777897163571348) (lf 9150503894947532996662) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754468946108)) (node (node (lf 7748434236364146507923) (lf 4295327772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 9127321608) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990819) (lf 108863999754296) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 1319055) (lf 5637505064) (lf 1319055) (lf 1319055)) (node (lf 14564253893) (lf 1004413779926663224) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 1098971775352045610) (lf 1957999) (lf 1957999)) (lf 3293523))) (node (node (node (lf 4630585349) (lf 100066497314856) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 1135019264605519916) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 103363488743436) (lf 5436448785) (lf 5436448785)) (lf 113643749955258445950943288)) (node (node (lf 79174300680324) (lf 79169132527632) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 112155823800384) (lf 135801968418983) (lf 135801968418983)) (node (lf 6107586635) (lf 846758101054357524) (lf 6107586635) (lf 6107586635)) (lf 2023663)) (node (node (lf 1761431) (lf 837769590141796380) (lf 1761431) (lf 1761431)) (node (lf 139100906021045) (lf 12819005460) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449927719) (lf 108864805060676) (lf 7449927719) (lf 7449927719)) (lf 3162419)) (node (node (lf 4362346513) (lf 981884780365135912) (lf 4362346513) (lf 4362346513)) (node (lf 58829979607051) (lf 1004418179181199434) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242064) (lf 882806689282687032) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 117658683621420) (lf 9597689991) (lf 9597689991)) (node (lf 133602945179827) (lf 6863008549512073887796) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 8560117989505461846028) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905641107641)) (node (node (lf 11745222791) (lf 7600977371862391160848) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 8043708269816829296716) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389353501) (lf 103365233573926) (lf 8389353501) (lf 8389353501)) (lf 17249050873)) (node (node (lf 14563844233) (lf 131948912050204) (lf 14563844233) (lf 14563844233)) (node (lf 96718788228421268288241696) (lf 12819251250) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 115462277578826) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3473729)) (node (node (lf 127005875364007) (lf 1135019264605519912) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 76974940848136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315699) (lf 7748515319844572790844) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 9731907719) (lf 981886984287633466) (lf 9731907719) (lf 9731907719)) (node (lf 64325524299827) (lf 963869282075836468) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972254741) (lf 76973062357004) (lf 48933972254741) (lf 48933972254741)) (lf 16980598971)) (node (node (lf 720655664502898824) (lf 9150666003643397701648) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001394393259) (lf 8855419053356566134862) (lf 138001394393259) (lf 138001394393259)) (node (lf 843877) (lf 118758665027626) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 14698111123) (lf 119852807913500) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115943859833552900) (lf 14967046232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 15570141288) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 90068884532267570048622626) (lf 837768490630152236) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5436448781) (lf 108860778528776) (lf 5436448781) (lf 5436448781)) (node (lf 139104933028021) (lf 9003056046445689634876) (lf 139104933028021) (lf 139104933028021)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 102265520603164) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 113254932676652) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 9002893888271801679880) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 1044953867785797712) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 79170474573840) (lf 1155085) (lf 1155085)) (node (lf 1098981675520925844) (lf 1135007169977679926) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 9076798001593970114710) (lf 7748380189865518874644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056879)) (node (node (lf 10182981046450943836164) (lf 117653515894812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860077) (lf 1004413776705437704) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852597349) (lf 127555697705016) (lf 7852597349) (lf 7852597349)) (lf 3260711)) (node (node (lf 1269903) (lf 138546786959400) (lf 1269903) (lf 1269903)) (node (lf 14564253833) (lf 122607895412792) (lf 14564253833) (lf 14564253833)) (node (lf 16175194347) (lf 8560118010396182773810) (lf 16175194347) (lf 16175194347)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 113260637044776) (lf 9463472261) (lf 9463472261)) (node (lf 1966254) (lf 1135020364117164076) (lf 1966254) (lf 1966254)) (node (lf 50033618231379) (lf 9395896332) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955257345633878072)) (node (node (lf 112159649513604) (lf 1080943082922672144) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925142) (lf 981897974504865856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 7969876226739257507860) (lf 138003407855771) (lf 138003407855771)) (lf 1958079)) (node (node (lf 14429642887) (lf 1116992771199516700) (lf 14429642887) (lf 14429642887)) (node (lf 16912982202) (lf 1004410478975811604) (lf 16912982202) (lf 16912982202)) (node (lf 15638257863) (lf 118760409858116) (lf 15638257863) (lf 15638257863)) (lf 3326259)) (node (node (lf 319523) (lf 918836583665713192) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 122609640030288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 140753663541480) (lf 945857082321141816) (lf 140753663541480) (lf 140753663541480)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 138549404860460) (lf 11208417415) (lf 11208417415)) (node (lf 133603213631667) (lf 837768492375031860) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 846753701128798220) (lf 64327403610195) (lf 64327403610195)) (lf 136904835801273)) (node (node (lf 1187857) (lf 9150503874056812068880) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 981896874993287244) (lf 12416639157) (lf 12416639157)) (node (lf 1024077) (lf 11140726822) (lf 1024077) (lf 1024077)) (lf 3162371)) (node (node (lf 14564139169) (lf 112155823800348) (lf 14564139169) (lf 14564139169)) (node (lf 581699) (lf 12819333180) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 134153975529546) (lf 16175145191) (lf 16175145191)) (lf 3178821)) (node (node (lf 1035923583015338118) (lf 117653516222504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448843) (lf 81372987424776) (lf 5436448843) (lf 5436448843)) (node (lf 68727597867093) (lf 9002893916859104002108) (lf 68727597867093) (lf 68727597867093)) (lf 3228021))) (node (node (node (lf 1187977) (lf 138549404860480) (lf 1187977) (lf 1187977)) (node (lf 64325255864341) (lf 1135006070466052148) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433429) (lf 9003056020057410568204) (lf 7852433429) (lf 7852433429)) (lf 16846250171)) (node (node (lf 3422740499) (lf 102258474024988) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109979) (lf 1135024762163740756) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 101167015591986) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 981886983751221386) (lf 1117010363385823260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026932878448541828) (lf 1826924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 828753598149492774) (lf 15772246187) (lf 15772246187)) (lf 3342667)) (node (node (lf 102816082649227) (lf 981883680853491756) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 118756383326216) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298276040563618513076) (lf 107759387934788) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 10939432988) (lf 1335431) (lf 1335431)) (node (lf 11745452199) (lf 136347495432236) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 81373255860236) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528440393833) (lf 1099005860212703312) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 42334217805837) (lf 79167790317584) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1080966172667019322) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 828743700665794580) (lf 8120901719) (lf 8120901719)) (lf 2105591)) (node (node (lf 12147925125) (lf 138546786959388) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311925) (lf 122604674187272) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 108864268189756) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 1564823) (lf 918833285130780712) (lf 1564823) (lf 1564823)) (node (lf 15637979273) (lf 122608700719172) (lf 15637979273) (lf 15637979273)) (node (lf 16040943823) (lf 1044932977333436466) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 131952334995496) (lf 13221601413) (lf 13221601413)) (node (lf 1966224) (lf 136347495596076) (lf 1966224) (lf 1966224)) (node (lf 102158438002440724053245970) (lf 9396125708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905775456473)) (node (node (lf 5301723147) (lf 7600842263873569800208) (lf 5301723147) (lf 5301723147)) (node (lf 35737953558581) (lf 136347495596096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126021967331803290) (lf 1098959680724140052) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1056893)) (node (node (lf 14563860629) (lf 981886979388424220) (lf 14563860629) (lf 14563860629)) (node (lf 532543) (lf 1004418175557320724) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 111063962566726) (lf 16577781959) (lf 16577781959)) (lf 3178809)) (node (node (lf 1400995) (lf 5637668904) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 1004421478253002834) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 1098979471933440056) (lf 7718199347) (lf 7718199347)) (lf 3178861))) (node (node (node (lf 1122313) (lf 927841589735833654) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 98961684168756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933397) (lf 882782498147827724) (lf 5704933397) (lf 5704933397)) (lf 9187586568371679461560)) (node (node (lf 10035389081661512728588) (lf 8855364976076177129488) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 9150548943038434689100) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 11140956198) (lf 1827031) (lf 1827031)) (lf 3252619)) (node (node (lf 972878685320429716) (lf 1117004865827602460) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1630403) (lf 14966898758) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 884816) (lf 16712016101) (lf 16712016101)) (lf 3293509)) (node (node (lf 57728185999399) (lf 138546787287080) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 8559955857719852957704) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434676557187077582389332) (lf 103361341423676) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3252619))) (node (node (node (lf 5033517067) (lf 113260637093966) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025331) (lf 837769590544482358) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 101165002326036) (lf 47834326425623) (lf 47834326425623)) (lf 8389566573)) (node (node (lf 10403094675) (lf 5637472284) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1117024657037197396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 111062620389426) (lf 1990885) (lf 1990885)) (lf 3293453)) (node (node (lf 4093878293) (lf 1135039055815114780) (lf 4093878293) (lf 4093878293)) (node (lf 12027736550504384708614) (lf 122606687223846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722466349) (lf 891803991053746214) (lf 62129722466349) (lf 62129722466349)) (lf 3539279)) (node (node (lf 837765199679471754) (lf 918834384642424876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713499443340) (lf 6789149491433807593480) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135043461982748852) (lf 9002956971651933814852) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 89619861700624))))))
set_option maxRecDepth 524288 in
private def p27401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75a79ec10301fa3bb47594f3b806a0db2385c79d0e16046279cc5210ac614142fb47958f4e1e5239dc7e50e7538ce71982449e6f178c1b6875f0fb532660798f1e992b325464c4f358442022c1014f339dbe1f6a6bdc05b0a860e32283c0cf0196009a1b6c35506d9008628380211d45325e1a3860f025a0ada467c42d119d11361b1844c992b325464b84791af53256232846119293cc60978d869bfb11e42328dfc9e5f01dc796c1b502b53cae33782fc9e073c0c69a845f19053ca62cc85970a213c9e1a3812d05652f4e3d087e38fca1f8a5e6cbd302fe06045e64bd98a72158a5e9cbd902fa2f4a792c2270b6608da791c72f0ead3c8634f86a70d153c7e1aa803502323b6c1b6444d8ba21132508ca1112a2250c184891c9b0f137c30a8387092935f626f89c11e1e185424a4c999932361c2318d7c889b04342264f1d8da23a3478585109e130d842bb851094233c2450f830b14213c6e01e8e5e85ff0d1417f4f19831606540ad47238e8e1c8a78bc1930342056a78ac103089d3c4e7858f0e9e231a843474f0f80a20762786c4dd09be1122785c5410a7a1ae2122c1bb04893c2618a832115413c1e1b181030899378e23a8de29e0b19bc17f4de388d6117c0bf8dcf073a378a781c47508b6322a746c6d11d193c061b1844c9dff1eec37ac79d0de93bf60da81629df704b415c4ef9837a14e40ea40bb81760872180c34506013bde2bb809304093bd62d285a10a213bce23e84a286d30d541b4471d841a1c721eecef31dea0f746314ef587c23bce63483f318b93bc672786fa9ddf1a9c34e86609ddb04bc2494eeb868a170c2e383029dd300cc7714ee7831606540ae4ee5837201fc0f94ee38a3a0dba38ec3f70a3a15a41aa81b900f600cc0f9871d06dd1d7e3ce875e9dc3062c0ca81629dbf1e743854edd8b6a16cc35c4edb8ec21c363a3870c9db311dc22f8c1a9383150c4e04ed78d820d3a76ac35507d214741b540a580f60292769c51b0d02162a768c5bd08e203cc08c82451d9f1cbc3844ecd94521b3c35c4ecb86be138426f838c9d93190432986b89d8f11c408c4ec580fe07c2397c7ed0e5d3b0e0da8ec1819203ba75fcd0d03ba334275ecd3b0a3634f26fbccdb03ba34520b2c1651bee147c71041658a3614746fc416182c206340b24ebb821a114214fc341053d3ae6017836b00ca3ade37787589d270cfc7494eb5805e0daa759c35f00aa034c1c641d7837a016c11381d69d630a8c4e04eaf87e637d2756cdf507ee31b2755c0890795233e2188427119d3aa63a487298fea1ca20d1c191034603ba753c12f02c53a963648591082616c43e5c7cb0ef128a633586690a2116a62648a28817315bc2d440b5816a005405c4ea3837a075a750c089079927060de89c09d3f15cc1e683c9004a19c42884e9d8a4219342b14c5f87ca0f7c62f441f89c2034c20f4e9b81120f3a637ce991bee0fd46374e9987e60fe462f4e978ea21e963d387a49d2b0d041628e9383660d4a748c03d01fa009a747c3450cee3a362cb86b89d171744086825e9d131704288860b0bf53a1e298804d06fd3a160da80ee8ddf1fbc3774e83809201a2740c0d70471198e33786b88cbf198c34f865e9cff1b443454e7d8cda1a2a3e1c67f07f2162a052c02b07e2036c05246df8dbe1f0c2c34e7b8ace161a73cc03701d202ca73bc569041a161a73ac2ed034d39ce3ad8e718fbe1f0a736c6810bc91c76736871c8dc71b8c3ec85e49cdf186409c82b68edf1dbc736c7ed0ead39ae0a3813b034d39a628f803508f20dba733c46501ea046a732c6190272124a731c6390c8a1ae2730c66d0979397e04380ae9cb706fc5f2465187b2000a31fc63f0ca21ae22c6c3611cb5162629c82a900ae0762278c58d09e2162272ec149027a069a72dc57701260f32729c67705f9001e00380051cb5391e043821f040503f607f80fd034d38ce39787ed0fa91c567298714883f169c20f469399d6082c69046918d221a74349400983820a1471940038012000c7234e5b8b7a091272cc12d05ae056a72bc4e1083d392e1058e4a8ed71e743b54e55843e08e23e5c7f50f951d8e3f6876e86ef0d741bb46d98db21d8a729c7ed0f65390e1ae8e429ca315a42b38cea9c9f1fb438e4e4d8eca1dc2725c007000615a40f84745825e069a375c6eb0e89392639f82d48f1b1b8c3c647b580120004295837c8dbb1b743da47338dc61cca3b2c6dd0ec9391e2b383b48dcf1b9c3904e458a42148c69e4e438a4a0dda720c02b186d1dd608081208dcf1b9c3ba4e3f8fda1c5238fc7310fbe1c7a71ec52d0a9d38ee08181208e0b1f3c3824e39826604dc0134a9d826a04c40134a1d825604a401349c180b607624d8c4dd0772107a1a8c33f06a117fe13e810104bd17e62ff84ff0bf1269e4d382cd057e0b2c4d849a7934e2a2c16089c0934f0b0c16789a6941b287418d8307141a130c5054a1d9c722a7418784c314392a762618a9c9c73286471bc30f1535238e474849f11c538ce08085c704bd38c61f983f518b538be7178e331c6138d66898d2304ce3402719ce331a5938be717827504ce3422719c26b19f138c66858e2f9a3609bc67b4e2d8d4a1a8c0298057034d389601f8e249c5700f40904e2986aa11bc1b44e279c4e38a40158c1e9c532f5c713c02d00622f3a712c3fb06ed) (q (ReplayFast.packedGroup 6 0x14ac02483409fbb16fc07d843e9fb7091438587349fb316dc11b4fd78cb6054432c4fd5868e0d247e9c05103a53d7e0d78f5e9ef3173c7bc4fd1825e05727e7c08d010610023bdc1b1017a1dec2764fcd808e00bc0348fcb9d6e0da27e4c1750cf212f27e3c0c3018a009a393c72706a53f1630b82ba9f1306c42148f888c0f181c09382a09f87136c4ef4e91810e06fc7484c2582fe06046124a479f86291c264891e9f87131c26d89189f8309347b14fbf8c0618c2083c10b020e069a7dec4d709b213144be4fbb9ec604b4140815e9f73135c26c84d112e92386217842311c13e46068859b1f213e5e575842911d13db609386071eda1d32578c2030b3e3e5a477cfb911de10a45784fb98862109c4704fb78b4e034c210421b9d52086a774c1b31dd11cf62e385fa853f049c30381890e7a0a7a7dac037015d3ebe7d7816f04b53ece02381ca9f5f3a2c7d7825c9f6315d41024faf8b9e12f23bdc4110ef61e8a7d6c10104b53eae09c84949f5304bc24a43c1878205cc25f4fa787721a743508fa5897e065c72b4fa3825e3a527d0c197097d3e7e38087609f3b1b943904f9b8dba1d627ccc0c90b360e042104f7b868a3dea6e8cded195611e46e84f978aee395a7cac9c107513e4e27e850b0bf53d7610181ff0aee3d727c8c38508413e3e368868e9f1b14842fd4f8b9dee0ff2387c70f0ea13e2605e80de8b97172c30d4f878b8a3c1a7c2c5250bf53e0e1bc84129f031a7c353868e9eff1c043e34f7d8c221ae27bdc67305fe3de62e586b89eef165410d4f758ea21e942764f738066029a7b8c67706013dbe35782308e8b137c3a24f6d8f2612127b5c19d02b53da654e82b89ecf19e42604f658c0e049c2424f63825a0ada7b0c03d01613d7e1a8872701bd0966339816d04b20c0a7aec175097d3d6e0c7819d02b93d6629c8f5780a23a8a7aac19d02bd3d4e2ce85b69ea314e47514f4f832e03ba7a6c0771d853d2e1dc841e9e7b05d433c84be9e6f0e042108f1d8d5e1252789c1ab1df71b2c1a84a758b8217ea393c7070ea1084e1a882130e4e1d3a495ca7512553ba636683509dc71f242d84a7589aa29d276bc089016d1f4e3a987d28fa31e943e84ed18b2a0872763c5391e1d3b160ce81629d731b9437c4df79bee2fda75ac59b08413a9628f8f369d3f166c2db4e9587021252746c0bd01c1391e08685d104c138a6009801d024135f61a48f3c98bf06f478e47fb807a02ba3fcc3471df51fde0de8f128feb06ec76847f386aa3ae23f8c1bd1af91fbe0168ec68f87146c3e147ed884e3a923f2c3f71dd11f7e3358e8c81770d0c05d433f867e3b5a3ecc3551dc51f3e1aa8eb48f9b15b476240a5841a02923d3c6cd1d291e761ec8c5e8efb0d8474f437f837e391a1a9c33f06a5086e1a1821a83df06e40f741f3837207ca0fac1b903e907c60dc81f086f70d5c1bd434186ae0dfa150c3410541072e0db81ca839306dc0e441c7836e071a10ec34304390ed61ac83b4849306ec12442478376091a121c1bb04850d3e19f834e869b0cfc1a6434b867e0d2a1b5c35506d51d5601a8e2886cf0d541b3436f86aa0dba21fc35b087d0df61ab837c887b0d6c21e47538eaa1d4a396c7550e5906263d381888e1f1e9c38747478f4e1df2383c7a70e0d00463a380108e031d1c38046f78e8e1bda39bc7470e6d1b963ce86e48f0f1e743c346ff8f3a1bfa3c7c79d0f1d02063e780808f931f3c3e6477b8f9e1dea395c7cf0e551c9e3e787268e371f3c38d47938fca1e4a392c7f10e491eae3fa87aa8f231fd43c847798fea1de239cc7f50e711ec63e487d88f331f243cc47418f921d023c2c7df0f091dce3ef87728dfb1f7c37e47838fde1e0a389c7ed0e251b5e3f686d68f171fb43c5469b8fee1a6a3d7c7fb0d351eb63fc869a8f571fcc34d44f98f5a13e2389c7ab09f11c463d884f88df31ebc27c41898e260622374c7110311020637c808080231ba400846e58dca0042370c6e100211b6e36d80108daf1b5c0084f49880e0f3a7a3c04106ed0ece1ac83b2876f0d641db43b186b20ec2220c35b08813cd60df8f349e570d147954e6189ba39827a2c6a91e213c3e0de8f0e9ddb137c7764f09837e3c22782c3451e093c561b18f149d63150c7584f438d9a3a4a772c56d1dc93aae1b08eaa9d77174475d4e9b86c23a6a734c3551cd13a861b08ea09d0f0d5c7434e53868a394a118c349046107fe0df81fe840706fc1014201837e0802712c3611c4912e626e84b887a30d841e843cb86c20f2a1e4c361079117fe0e085fe883b138420e441b89c2106a210c4e108410ad61a382b485730d1c15c42bb868e0aea224c36308910c0e1a2830285fb0d1417e42fb868a0bea0ecc1bd03b107560de81d483b706f40ed4205837e081212dc1c104b5097e0e0825e88a30d8c228444b86c6112a0e9c1bd03a5125e26f8496892b137c24a449389be124a159c34705650ade1a382b684c70704131425d83820972130c1c104c1081e0df8206871b0d7c1c643cd86c20f321e7c361079d113e1b1844e891f137c247449189be1242260c4dd098112f626e84bc8977137425d44bf89ba12fa6bdc35f1af5325e16c8c969e63129c7984f0d86c63c3277bc1bf1ded399626f8e649d1707047454e6f868e39ba2c4c1bd0b113d060208e429e7f115c5fa41d78a86) (ReplayFast.packedGroup 6 0x2bf2823c4dd09c24116049857707a1410e2e38260a083036c44b503f803602ba81ec4dd09c20f2c1e4801509fa0dda81dc2e7066540e61738330a06b0fd41b74f339e6617927bbc68f05121a2a749c0c11eed086e3668e930182165410d50338d6a1a8c2db50238dfa1bc280fcee306a51f463e885b0a02b011c3f9500f8d960d32771cee30e9d40363d887b89fb7137c26e8fda9fef17147864fdb8206112a7d6c3631d753e6e03b823e9e9f25d4769c4c712dd3b3e33c817506013a6e28f87d50fb61cbc3af800706d939b61978f049c771b4c33046638da2198a5e1c0f30b7a09c408c8ecf048d2de67cd854c96db041c7804b6983163d3a5b0c2df04092d6e02681c8876f01f41f183b6969f2f9c1388bd69697142c1024b2f8f1e1cd2591c6d30cb22c4635785b6952b10fc0068340950b10d45424a8b8cda12e2542c4b9095e0f8c56b4a8384062a062818ea2949f15dc1e749fb87e216b42c349e5843e3a8a054c3f101b602a2497c157028a069a39bc07d0ace1cda3eec52b00920df23dac52b0f691d0615181d88e7b14b47d9473787ca0ed2388c2a304bd1c2e09784908de717cc34646eb850a1cf2374c2890bf11ab607d85bf08810b4e0078246840f1d4c3f540f781ee081c59182d3169d189612387370e210b4e1698b568c431fac3a983528a5f1b1c1a942d3968e0d141a383491fe22d2c17082d313f627940e2898685a7082c5ba40f7840e2d6c07b8b53169e0b4c81d433d8ec21c3408b42d385a60d141438289165e0cdc5bc85bd0a3e00d407982650cf60b8e2f2870b0fb50b4e81d828705122cbc23c8b7881ef2c8c37482d301ee0d1419b42d381ee2d3c5a3829b068a0d1c5ab8ff116960b8449740f781ee2d3c5a3829b057a0d141a382d316ae0b8c14885ef15062a2c185893685c7099c5a3829b068a0d1c5278a51061227b2169c67b20760b4c1468a8085a7099407b8b4f168e0a6c15e8b790526147c2de846d0bc22db43ee86eb029e0b540e3c1dd162103de5a78b470536187407b826b04d22de43568b2e81ef18745408b750a3a2d3c5a3829b06aa1ab45bc85bd08da18943108b6d029e2c44811804703ba3fc45a5856900d22d1c14d81b70dda1bcc71f872f0e261d040e382450a5e0b4c07b8243168e085c19e834705c60b940f487ad121606ac0c446ad8d5a116c5b44a7f89fa142c2fa492f94fe2a14192892e8d5b00f45ba86ad0d4a066408185c5089e12fc8078b4b152a1a3c1468e3a952b0d141a385f9051a2d5c34282e115092a0623a8b2e8dd340cc3744a59895e1102529c0f3006a3f6a374cb4f0dd2294c1a2826504ce0cc45ab4a53965e2d1c14d8a59000a00345a38a531622077480b836c94b32cbc5a3829b16ca2a0452c8b47053616f412287350ebe0dbc1f48b7495032d1c14d902314a70af435283470d66294c0a78b790cba2db43158a9494b32de4529c345068e294c5448a81051a2d5c18589348dd32d3c07982691e3d020604086e8840f3fdc81a8b5b16462da452c8265040e2de41428283165e2f0c2318b2f16ae3fc45a58b750ad2082c8068035068a0dbc3b0875b0e1a39c408d858b064a2a6e18c8a9a8faf1d843868118840f2dd47fb8b690b7640d45918a5904ca2d6c2308207202a2cbc1a2834704c6005c01187d70bca19ec7368fac8faf1f6c3af8e6907a602da103cb750a16081c5a58ff716d211842b487d7000a407c597828116ae1a0410590390ebe40341b747d78a16081c5a585691fee2da423085bb04ca3a6c597828116ae1a0410585e520721f5c3c78e7108823b4c25683d316c13a6e2858ff716d211842dd82651d361f6c2f2867b20793a6e2dd8e9aa07b0d143408fad866e2d5a52ccff7068a0d1c12d8fad04ba03c42e38a5920770d141984e9b8ebe3a6c1e98e68a0731f142c5900d87d22d9274dc4630f1e1d7c2208e69095a2d861ef8e9b16c129665bc8b6916b62cbc5ab900d14b22dd2806c6ad0d4a1a3252cc479006a0d1413c86811cda296453187db0616403281bce3f039140d65ad90338a3a2dd27ecc5690b0d02c600b802301612f0e0788bc280c7011c0314e6d88ca16ec7364207868a0d2410347c38ad21f0a1dbc4af076d1ed602487b4968f1adc3528b471fb140c6295902f8b5a1532816c06720573bfc2a64e4d8db20df23dac40b06f9194620586511c9a1ed2814c52b0a99409e72683b4a04b17147805023805e2c42810c5c50a212f0e07a8345068e3fdc13185c71785407e07980f5169e3fdc5b4501d9d6e0db280dc02f06da3adc03346f98ed61be280cc1e3005e405e3b086f700d1076e10081db03fd40561a283470202098a809c2c51529326623c8c98a023142c2fb4207810e081a807c345069215dc0498206a00f15a43894b47a00e2d1a806cedf0235402e2b683b49ffb145c1388ffca01310fc3c6c78d0ed13ff62de8ffca00f0d1c1a48ef8a00b158432c41db8a06006c0ed5003803602c2800c5231e8d3ffe03f856d076d2a9e1858325154d3ff631384710bc53f661a48fd89ff7067c0c8815a9ff317142fa4ff7868a0d1c7fac10d0ba2098a3d7c03f06ed1cb639687ae9fe71cac3744ff1868a0d247f04fef8b7a03cc7ed82c91fdb046479985e29fd7171c12e4fe9861629627f3c07b014d3f964938925061a24b27f1c62712553f8604381fe9fbf))) (q (q (ReplayFast.packedGroup 6 0x1ad435184e10a8e1d745aa81e3162603a4255814f0b6e2d9c59888ef150a03d41678f1e90fb2ba421488e68ebb05e428c845b0eba2cc401a836d0eb21b748188b668ebb0d941bc85470eb913e62d5823e887705f482043af80920d5c14f84df09ba1384205887d15ca2b9c3ee843b0eda1d9400883af09f12b3e07985bd1c663ff254acff716d52a16542845f16d52a167fb847716f527ee0168e82913309e444c417989be13840bc496585460b7246ec72f03761c4c123856516c122660bf86831ccd21ee3ad87e59ce2160a3e1ce3f0dd90a7e26f84e1053d1eb604382028f2b1bdc3b6475d829e0e9a38ec2a304b9199e26e84e101120f42311c4dd09c20fec755461f8372145480345df976612bc5e0459381f616fc31244b3885228da025cb3116ee012c259858b96de138c5b344b396e6411c5a684b316ba15a4106851516ce27ec3e286ff014a12c2259c3f90ad2083403d851506aa00cc2598b7b1fb62dac22d87e50e3a1d5c3b0875b05be1e2c3808e7120a6029c2c58b51099e1ab22b5c67f0bbd12ce1aa84730f8639cc3f244b1873a2c4a21ec0fb048d10562058f32880b14b402381e103910ffe0a88b5487670a1c19d429f8a5a14ac0bccb491af62d7a06ccf9f06d502fe1c7815c80972dcc26f84e1113202fc59d8b450a2e036459b803308e640d43b086f702f2012c59c8d7b072e2ccc586804703c201a2025cb45166e11cc28b8033206a1d5c3b183e300fa126402583b308162cf2025c3ff08e6145c01990350eba1ec43ab86d906b22c1426f84dd095e12cc59f83631d762cd40dd85bd053e187c31187130ad60eb43d68795080a1204241804b06f9101626f84e1099225921ffc4df09c214b42958b331af62ce214fc5bd0bbe19fc5a14179968a2cdc2398b730d461ac426e8b410cb2189c82840d9968a2dcc35186b101b22d0432c862708d241345c040d981b22cfc2578b3d012e06940c984dd09c20e3c1ce8b39161a03bc82540d986ba01f41ac84df09ba3aec59a8f0d089606ec28280f1003a0e747658b0d16722cf4015840b00921b6c3b287dc817f226404b81a50326137427080bf1fb603640bc829f071e0e7407783ff176e2e9c58d840b01b6236426188dc87ff226405f80d902f20a7c1ff845d177a025c0d28193071e0e745d580ef1642102c06d904e87ff226406c84af02f22a1414fcfdb0d461ac426e8659053e0edc257845315f50ede2718bb6853f13745e48bbf08ba41720bcc899017e03647ed817909be137414f8bc9178a114c830429f812e2dcc3138bbf08ba2dfa0bccfdb012e2dcc0d2819309ba13840a8814f071e03bc0bc8bc516422ef45d584af209505e626e84e10c522e4c5c88b8d08ba12bc07cc40b15cd03665b98bb501f203643148627171e05445d840f98d461ac47eb40d9976a3f6c5d7845d012e06940c984e120b22ec45d6814f01de3e5a05fc899012e2dcc35586a3163a3f6c0bc83550a3200cc1fa80bf01b22ebc5da845b0b760dbc3ab80f90e261a2c2028bb30cfe21ea07cc4df09c214b42958b7d1af62e8a06ccb730a323f6c5b583f50066116c1db876f06dd02fe7ed80bf175e159c5e040bf89ee13cc44c8b1d02f20fd40198b730a32025c26f84e108b60dbc3ab878b172e2c245da8b99162e02fc356843d0882003c00680f907fe03645be8d7b074d03663ab8e3f07ea00cc0f0873d0392036480c80c1053d0ffe26e84e107fd02fe1fa80330a32116c1b787570db2137c27080bf0fba2e8c6bd8b7d082307847e640bf961212642c984b10cce0fd4019851908b60dbc3ae87b10ec21c043ab878b0db213dc26385df0c3e188c3d587ad0f3e1d1c05f8415082211fc54a40bf830e02fc56784ec88231d1c0c484e708212e660a78b1c952b13dc2798a94959f0fd401984c917310ffe1ff8ace973310a40514b979132159c5e58899163a05e422d84af09ba2e5c2558afa972f159c5b9862902a22e5a0bccb7317322e845cd862902a22e2a06cc17901b2408c0514b9b97423f6c5cd845d095e2a1635186b1150a2e025cace3f03952c7644c8b730d461ac432c8b1d17322e845ce862708d22e042578fdb17352e0626e8afa963b1ac444c86a30cb22dcc28c803320be40d43ab86d916f6416c3148627172a2e040a68b1d03c2011c80d80db17712e065b98b811762053458e87dd08162ee25c0c4df09c22e046bd8ba8a0c312bc24f8af2a0bf11cc2338bc8a0b7416c5da8bc908ce3f6c26e8bc520bb12bc57d505b89ba11cc828cafb209b13244b94ba582020982542c1510cb522665b98899174a2d8c7fb86ab07c641445ae851900662a141b5875b209a2f02542c45b1509414604b83fea09b1dcc8284ba59e82025c2014b7f895e06940c984dd09c22b9c5bf84e3081610a45d4904d11c92dfe26e84df15e62dcc2708bb908fa2e946bd839316fe2c640f089d8a0b3138c5d65057895617e244ccff7012e06940c984dd16762cfc257905712de116c2298b3716820e745868b3d01de036c44c505796763fdc59f80970d5613542018a84a0ab12bc35650538b8e04041428260a0a3159c1db8b6aa047408c0334f33809a14c41be4e678b763ccc733504f89be137427088db086e23725e9cbd30c6941361c980ee8dc71b8c3ae4af9884e2be2825c0db081623723e1c20d0f85412626e89750992) (ReplayFast.packedGroup 6 0x4d6062813500b9253e563894f06322a7a430c95309922b1234ad0190d290d3e363834f0e9a1f8c5aa86350c062182835c307063a0c7c4a2470f8a3a2d420c1c70f030541a62b783cc95f7021404181a6914b2bec83488a4a09f00fc0574e758d6e1ad48278fbb1ce941a621188a2a0cf0424174825aa0cb15c41015063874e0eac253838ca0c3023c0d3505f894e3ea2820ca1d2082009a82ec013003602da82dc139200e0aea82cc1230575413e2b88200a09b1aa4350868ca097070415d504782b6047408f8fc6a08304740ad424f85ae093a318c1b1085213b219fc1ab064a0cfc1038630a07f0cc43475035a06a242418589eea06b0c74183890ca0630adc15a81351d4540be35486af04ae40bc15d45938376164a817c1950605408e0de81c105691af62b887ac8a6714cc2b146238b46188a318c6bd0bae18c280dc32b121d40661b1835f091d401e0e083630ba2144242ac85310aa14427f7c2c716a93f6e09682d91df9093e1278f629faf09e46b646959c72125231bc5c50bf518ce31b86950c6522460d688909fab176c2ec89de9f9b13442698a2e9d971254765848e9f77022c1014ae395c6176c5344fab8bba24aa45fc423117d2936214842f14993e7e36284ec9eeb008c00e80d49e77092c7374f3382720aea57dc42f15f53bfe6478eff1ae13c366b08c8904e234023cac0491fbe1e540334eff84e23412765c133089d3aee0ca82ba9d4b1bbc36d4e67897e12e40b78f009c671b242764b6780922d9c8144d7f8526094419b4d0385e6069a5e9ca4109ae28925e5c109034d2f260ba816d089d2f1609c82b896b714c45ad4bc182122de25dfc7c308092ef617382928de71aa435086f2976f0b9c19b4a538b7a294a5dac8a9084e22925d7c05703b12eae6a58c8504e233f25d3c085015d2e8e72382ba97432d3469d8b9d87d630fa5cdc17506052e6602d8ea2972f3adc0364b1780ae2c5a5c0c04716a11c5638a854c969f2d3c5fe48df91be108c46a4b7f869e2df6103863496f71fac55e4b7985d209825bbc013207d2dbe6b0826b1a010b0e1618a03057e287a3b5c7190ed63a1a58bc2a903b11fae0d98b168e73021405b42a18e9a1cec30341858fc21fac39c8753054206141a74b6d85da0812161c2c3059a27f25b5c10104bd2c5e3668f75162d2d9e77f806696c7008c0574b61820e11425afcbd309d92d56302863496a300bc0338eb70f9d2c263af8b0894272d4418f830714252d46502831314412d361f483f118612d26082825e968b00bc02384050f86019a5a1c03701652cfe2de8ea4967b2de41b54b3b93860cb447c4b3981e6020259bc99711e20c944c44b358036080a2c9c35b0b252cce7fb8b6c965709dc7f740bb835e02ea44cc45f113115ae28d856a80c707740314b258a2a40ba054c02b01511dee214877a96430b5c7dd47f79faa1fda3fac2710fe923be08488ee963f03a47da43ff88be0ffa58ec5191e752b3e1388ace8cc70d143314b1b8a2a40c20f8c20d03e12c661908f128e7b078439e47cd83721f3258bc6cd06992c360648eb4961714ac2968d7e961314643e74b07807e2c161fd8ed695f710a44e241f180f615a40f84af381fa0482577c6191f552ba629985350d712b0e2e3827f0bf5279629c89e4956f1abc35485d31e512a162b783d080ab01540d34a59991a09b468140bb86963aa405d48ef83360664473cf7904c1239627080c9034d069624f81a48f230fcc1f08dca8ebb1d74264894f084e25223aecab7084e2b0a311c59f0a21177e05e842b0b22104a258c5c70be911fe043820488771a84354868a876f1b3c32c41a58d8a3efa0bcc7a90ea63d0a040c5bd0489012e2a38081034a05e4595804b150a151c025817d0d6a1a8c2708963177216dc213897082f305e41db845308fa137c4b684c908fd0ede7fb83b6834b06947fb843b02f2188c35a86a30a8e16dc25885df076e137c23e8453095e2bd42d68bac89630edc23fc4df09ba11f42298af2887706943118ff7010205e426e84e10a8e2ec45df84af20662f1c5dc85ad08162bba1ffc0f514b10ebe26488e4853f127c4eb41a5810205e41bc8547074503e62e385f6810302045ae829f02f21ad435184e10a8e0ebc02483ff150a00b407c85150b6e2d9c81885ad0f762ba437a842900cd03e61ff83af073a3fdc5dd8a8502f206940c980f901de10ec59640f989ba13843118bb30bbe03e21ffcb770a8e012c1d7829f16ce14540bc90310f661b643ee840b164a188c5b143af873a3fdc0bc84dd09c2151c58d83af00962c2c3119033163e2c5c58c85ad081612bc57743af873a05e45428b190a8e2c7c81985ad163206940c984e115d2102c2148b1711ce188c07743ad93a2109c4ed429f810206940c983ad07fe2a141d78b5d073a03bc14f8b2516ce410458943af81022d7404083ad07fe2a147fb81790c460e745bb851516d62d8c5b38b1301ea19441d743ff87fe2cc21d6c1e309622d72040ca95010214642a38b25009600c454280f506da1d843868117053f05f4592416b8f221f82040ca9516ee1d740a88b310c9e025c4778179053e00d428c8a8506da1d5c36c8049068211fc3ee87610dee1c343c580f516920d5c78f811700ca09940d480bd160e25945a881bb0b7e1ab436b87130c3e0eb40b5808091df0564589475d8a32)) (q (ReplayFast.packedGroup 6 0x3eaa87ac5cd0b921ae224bc6110d72173424b45d995ba299c2ec8adaa1e714e40ec45c38f0a1d6a2e0c5c30b821ae283fc1af0d8e41fc1a950f18cde0c0a877c5610b6d3b460608ed0a1db182c30485108b5f164421585ae81c306bc07050e985b21fe2393c5611c75038639380e09d97156487646698cda19a435384a5076e17b4765838714511b2636490e88c431b141668621034943b62af8a28a1d70e047db46998d3216c2874c1b1086213b2873c5e7076d4396306849480db01b4000806a9fab14fc35c45dd9faa24ac4ee85dd13c5438e0de82309edf3dbc15d4351835e0d42396c3430b2a1cb410e50e18e4e037a71bc12d02b5295e0d78206941738dc52b89f5060e282a52bc31b0612295a71bca191c6e297a7dfc5db1f7d437e1058d28a14f0b448534b7d96fa0d4a86ec6a90d3a16da86dc5570aba28a25d1c13915de39945478ba29c67156c2aa8a288097012c5b948f7861a23da4dac8f913860c644da497f861a25fa4a6c4d5098625324bcc4d5098625e25e2c4d52175018e0168062849f184c1274b998c322f12547c543173118960dd8624950f169c2cd8236935326a45478a8715652a3e16282d1151d2a1e1648a868fa31f447194c639ad2077c66d4c4987e20f64624479d8f3a318a86cd0d921b60fa41f88c46a1b7312c1fb8da8a1b336f46d783eb18a1435e2c190d59ce60d9a869c5830f061f026d3c3d91b4d43466f98d2aa19f431c6af50c9940207144f44c319862083467350c39446109c5154df3a192430a634c56f0791281e50a8a071221318e63183db07d637ca631cc6307aa31a2864c20f041630a2861d0c3185d416e82d8e64a17f05040d3448780ee121a85ac38115dd2aee4a584c91575411e0288daa98bb024425a8176932731744c94f13806a32223e3d0bf1ad51ad68648d18890f32842ce859b0b32121c35b86a90d6a1abc76e81b501de03146d5906306ba3c4c85a90468e031c043e384f093570b1c4d54bcd979a060485b50cd82f6323a29ec53d03a9432e1258f2aa193338c1068c2ca18f30dc1068ceca18342c4860909a9b8b285416289fe9aef26244ca82c7130926a64e689bb058e26a2607cc0f1aee36bc5a28dc4a18b34645fd81dd19bd430e106820f19c9430610690b6a16342c45e750bf99de083461d50b1841a2f9262ec42713191e763ce83f107d23172633c3f107b2319a778c0a51de207c2843d0b117f53bee4a18efc8fa73bec3e99086a01701fc80550bd943224541858a0aa177130c4804ca1890e328285cc1dd19c1328665082369d73013475c50b7987a07846134a3d947a109c5184ca1818e3a1260bca1d1e59121e24386b70d521ad43578edd182e0d74650843b18be3c4c85accdd214942ce6a981e119a942c666f81e11add3296023804919a532861ae86a90d4206f462f868a982f1aa435786b70d6a3b742cd8599074e0d7c21d8c1718bd327664e8ca508c232826e0c2d1059227f2231c0f508c63c7a601c02f167d121e35486a10d1e121c1ae8c03087617ac2f78283051214cc6e044879806121c21d85ef0a660eaa243cc030d521a84243835d07361a3c3458f13050617ac6e0d0b319ba42946e04cdd99ba2fe45f181df17d1337685881e303ba3372859c6af037a14f477a903103a9121e60186a90d421a3c3458f13051a17ac2f78533074e03ac11b8f19090d42c666681e11a2d121e1af86b70d6a169c0638ef5034e007c243906ca15f147428c8d6e9b833bd411b4dab8a7a3a8a60bc01f20c5300e2f9843a968b07845a24be197c211e42318dc097c336c42328daa97bb16ec2de8c0297b7305c5ed8bdd08c22f8260bcc1708f2118c60d4c17982e119460a470f87d21c3a2f2c5bb0bc942b65f58d2903c2333a855cc9503c237f66b88dfd191d42a6145815ca14f15241034c5f8be6429a010c6b70d521ad4357802118bd1bce35486a10d1a1bcc853c5eb1e51429641c84d51015428e16d865ca143344c84fcbf303ba335a604cdbb1aea0784604509d882e2fca84dccf103c2332220bcd5d03c2335a116c22d20c902e620b80b8a13328740b1509788aa11b460d4b978f9e00bc5cb50778ba241da84ac0f31d493dde28e8ebc9e271aa43508f768fa31b243e84ee38d963b8c7895093894e3a9a56bc4c915ad411e0da80ef1286411a848c4a112ad41ce0d59072a11f31441ed8db48e571cac7494a0786160c8450342078d8e081c1a94a99862a2a62846c1070895283e507891b06122502845c019004a02da844c6cb06a5421e36585aea10b06cc6e5c6cd09da3a5c7744a0f86420c2c5074aab815602b454e4943831a067407744818c061202319c3e707ae372a1f1c3e3061a0c944a143e393020c2c55543dd87ba0f8c1fc83f51be5081e1038632a10701340e54d879b0e1442840c5eb05290c4e188831312a541fe1038fbea0fb36ec3138dbe9c2f36e470d86291c2d41ee263894ca0f306cc27648cda0f223325afc6c50c06127c5af4fa3894e3e8a83cc42d118d41de086844ea0eb094c14750738c0a0b1c5bf4ab1886210bc558507183560c745bf506f870a0172801c013200510f62de843c97970bcc1484b798d6e1ad435782bb034e2de435b86b5020a2f2a836c53b071936062e3825e9703032420e4b7f8d8e2dfa563c0c500b92b1628e83e917012a7e02480471b01) (ReplayFast.packedGroup 6 0xa1c8bcd0f106610d3e0e081bd0932129c1a78b7f0c020aea8bbc54718c921fe214887e98cb1b442db487f90fe135440e488b87c20fe463240e1817a0382442c5491ab9220e6808d1304d23222413c23f103e2214441888b09b6209a441c81322ee40148bc833711063b8e40784db10ad220e40980c721c6163c42c81bd037e37cc2be80e910ee220c41490ad084e151c7715179a2f245dc6955179a00a0cda442c81f1026031c8718487200a1aa4350903e903f221441184c3103d221626484d5110945de182917322ea212440c831510d145d68ba880f0616211a8bac3090642205a844c1af211145ce0e081bf05f60bf40cb86a921c545c61cd8400a16f42dc5e7516f861a0d4242cc0d30b4e438a409c81309aa2162802c17520093e961dc8fa4a2ab1684118510b8d8e0382877c5491d4942ae1b08e331db93a6e12a830296ab1b145aa45e38b7a3a6c2f14b2b806a147c5954ea58366109c2c88ea48c8f087c11b463b8c76191c35c507981123d8243dc4f310f50a7e250829e983710c421688b0980b182c2a2433d806a03d419e836c8aab0d8433986770aa92f765ee8c050b7e306a75cc5311d71407e234846708a637fa654c31914c5315e62b817d195140160e081bf0cf20c0a7e1cfc3063e0c744ba4fc394ee0c944944ee59f8623fa752c6cb203d22266878d110816344a443d0ab17b520ae369900482f31b340bc4825a1622fea1b0d0ef104a0d84415482586c243bc26a888890433a94032436186c22082034cea500d1208641284c309922082412c88709aa20920bcc17920f1091e2df82469bd306540af443f9de611f407d85bf221610fa6ebcde908aa375a0cdc19b0d713a66146833a8e3f183c15a424781f60b84123871f1dc91dbe20591550ede1cda70dce991c350f7e2b383df0b0d45b60f08cda9ce7147410685871ce61f3a8b5c6a70d3a1972841c53121054546353868ca2230aac0ec4363a10e1a14856436186c20d8c54550ef89b6134c41044838da643ba092c6d7024a10e424150f9825e129c248506b8b36106a821d0431c8e04247304fe98ac212948884bbd977a0a5a74cc3251fc9386e7f2906b1fd132f65a68e9898fb32f4649826f18f932f613682791a11170e2e1843292df37d470d84791979131626284d909a225ba82dc09107a1408687c8d3c86bf0d7c1c3902122a1340e26d888c9603186482d4aa98b8a17f2156c2ad1a0525c64b884db160125fe3678660929f107c89b4941929e25fc4a08325155125fe185897ea2d30fa41ec8d30a02313f480849d38852274a8b3cf3322cb0434732516387be36ca8b0c13322a142be35786a10cc10f1606683c49ba342bc69d85151a7132c62f385ed0a21329e6e89161194e11b4658516188de11c46eb515f8692032c04881a6a2bb0cac55149e18942126c4f0515b88d232e28acc0930801455e29f860d071945561f5803306d5454e1c6850307a145463068492a29f09b468244b189620a3a45fca4d117d45362de8246a29700cc169c5190a5a2cf20f9c2e105a607ca1e2c3c51cad452661e817d191d451e2cd906c8193032488f5145825e1834254849294a30b245284f9f83623e7a8a1c12d175d09162de826b04893cce30c8f32a2830e0488e513f808e44fa89bd1371af544fe0ee8068a27b024c2bb8202a27743d422751038db21f722eec2650bb943a630790e8a0c313f428585fc9fcb3f94835831312711f5e01a87d69b2709046c94f7d89be3df27f6cf7904c5361e717892a950316ec07a8fec891b0894751437f891a0e320c3c0391b0d038e10f8a8106fd037606e818701c51a66361874d0e9e1f8c3e486990c6940660c8819f02b92cd60ea81d30a062cd264ec1ff011641825f0c2d11e852b8e5f08c9c8bb317647d58ae28f2315240f246338c661e446ef4ead81f6440a70ec20f1859383e80c8493034e040c7e34c6d87d60fdc6af4c619d5a0fc41f48c6098cf38741ed8e1087cb383c6338e0b07ca31b2707ce1918e60f6c7074ddb8a0613f42b14dd99bb237742058ddaa27314242808562a1c706fc87151379cca2702126c24d056530c66188d3aa26b0a6c4cd50a38a5a1532477c12d068e1ae43fc82bb05ae0bdc4774add8bde428a2a7c95709b62b72122c52d0536077c2a787b31c7e1cbc0e5800d048944ce0dc807b0dad3ae60db8eb8964b1ef45924e978d923a5c84451318692169435c512f851a0a240af5123850639ba0b9c1732245443601b910ca25b183482f512b8b6e1b4c36885f4867f0b1c19f512982ea19e417f4e958c1a129474a51178746445c1d451278a4216da892c5210be9448e0b78026a1471b3c8515121877e0ff22d1c3830b4610827d0c41b083a1aa47d04f6782ea3d9a338c6710cea144288fc59b1cad44760648420a23714d43088510a233087c547511780760dda3edc7850ecd1e3e3c787daa22b1e0c3b851138da616da888c6d30c1a1962887c6f500d902ce04480b2a21b0224013510b8f161e5a884c7990ed1441e04180891cad441603386f70f11361e081802686bb0d741b88d86a02f405c1b551038b7e0912880c06f1df943fe0158066a1fb38fc7d945858d02146c2c250fb8bce17b43114a4f868e183c35c455b8126293a2aac55b0aaa14427d8c61509290bbe1778fb0a1f3320c1388cfaa1ef3de412e4fab8bae)))) (q (q (q (ReplayFast.packedGroup 6 0xfe426e8ab7956e135456b4ab792b6130c4ab4aab8ba60d3a1fcc3f915560fb41f08bac95572ecc1eb8bba87f313742708eab207a2aac5cf83f916512aae1f983f516592a7614491229453023c0a990be8be317c42f4834e943b2c045478aee8fb31bac87480088dc7147c23983f30cfe1b8c3ec486b84c6097c13d8ece826721ac0998490843b006410e8840910308346b94835869620d243fc51102b921de29085fc80ab016402a48758abe15641a7487382ea19e47e4844d05fd21c6255872690df34b41388cf890db0344013486b891e2bbc308825e82330fec75084fd1c490006000800d02311be637c837c90670d2c41945098a1214e429b805d004d21a633882f902ed061636382e5058e18140c248678d5e1a8432d476b815603ba2a9c76b210515462a984ef0aa1219629d8fd486c30d84658418786c2061a431c361221919c61b0867090bf0d8488d417386c205ca42ec3611d9519a61b0866890b70d84719485986c243b242bc3611ed1214e1b090fa90a30d8486d484f86c24262426c361182d212e1b08c5e8de70d84379484986c22aaa422c3612081188e1b08622907f0d8455b483786c23f1a40ac3611d2120261b08ef48ffb0d84794478786c23b323a5c3611d111cee1b08a288c0f0d8454e451186c22872267c3611c71009e1b08026869f0d84288434b903a1d2c392834b058a21221a5c7250f0e0d3c267874b02d20c1400c88490ffa203c24381ab06961d343a4873b0e52181c768884f2282212a267c169065e40144078857099e21423a5c74b069d200e85784828ffb0cdc0b447878f0e0d3a3a5c7250e95143e2cd8482869f1c940b48331101e401442884cb1099086600c81c50e4a05a418282150a1e07040de88451e66213c3c3834f057a0b6411b8235109204b442981b501ca1ff45bc8603101e31940d582190a8e2dfa3c3c725003207143a5c57d10891c960b4830500321e1c40e8809057a0b6c143828905ae20dc04b80e91006071440a886510ba1b1c108c34d0e961c941084803803206f40df8803038206f46658c7919c22f8c0168477178520de00c8809103a1e1c0de81bf106e0714421483785ae0b6c15e8169060a006440a886510ba1b1c1a687490e523a4c7a6885e9013006441b81c510b220240de8019106e071440e80e919ba333416282c90ac221d241bc1c1037a3c9c40e8787037e20546648077106d205600c81e910b620fc802881490b306f40df8843984e210c66f478782d20cc4802881e8e6b1e1c39a48558a3a1fca423cc271087083466447878f0e10ca41fc16910b60cbc433483d81e616f43124837837e338c0ee8e5a9053426c5f24827890e3192411c5bf049120665a38b7103be2d4a40bc5610c1a129471d419b987a33c41068d6e833306640cd480b8d8245ba403c2d121dd1dbe28e876e900b06cc74b47fd867605a23e9c16d1d350dfe29f837e8f9304ac880424d82620932304c60921cd167e19790ca878b167c1e2450786c2085400c85068043167401047478ae239d2280c2cd20e10c4e2e28b32860f0c1c189434381a241ba172c6c71fdd08760e28864843307040de8f33109e143c280850d0a12127c41342178ac23e320d6c51d0b0506267748ea9043905a63e48169038206fc3a38f2b22ea21220b4c7c9101e06b40e081bf0e8e3cac42381690fa607040df87471e56211c67c82e5003206f4667821704321ff4422884900320d0c0e081bd0d9a3ba43a887490312202c3d547fd900e00623e4c7d30ffa07040df87471e5600640f488170f92422c69181c1037e1d1c79584c910de19b434786d11f4e21c4213886a8ffb07040df87471e5600640f48817064221a23e9c7fd038206fc3a38f2b0fa621223fec1c1037e1d1c79587fd10d21f4e8ba87d28ffb1ff418a87d28ffb1f4c18488188e8f1ff43a3480187ce37523a3c8050e8e134c43647fd9dc620043fe481590c6133c40a4805a00a1d1c26d84c7104520063a38ee306460cb440c47479dc621dc3a3832110511d1e7718019108620140e2886710021d1c439482d860e0afc6c94827a1d2215240ec019042a08d2409c12d0575202e30090589013006410a8236900f07144164805837a333a401c1e9199120060e081bd037e0bf417d86a71d751ff600c8747837e1d1a3e9c1bf19c91f260df90d08e8f07a467245b198c634522c8c1dd19b515f616b834f838206f47934019902600641a7857d0b6210a43fe457d90b208cc41b8427107d0d3e00c8813037e0d3c3fe8233018e438c4168833107e163c35086a90366164441883090fa6431c2be80e91086328481f4591a00a20f4264880a869f0d3c00c8832869f164440980190b6202f436681bf105a0c241a78f5e8b23204c00c8591038206f40df87470b3a20c41189005032e20f487884c710851d1e00c883e8b63216441b45918d9a06c442c88011dd2372c24c859110d6401444084c9103916463a787c90ea21d1c38385911d1a177c2d8805f06f2151c1d44801860a45cc418434f812e433a00cc34f1026209c11981bf004a006405790cf0fff203c26a884c869f204c413859d10fe120c0de8233037e1674118819d032e0d3c404823309a620121a7c803100e0b440d987ff038206fc8788c651002151c184834f0ffe00940df8019015e138c3e3487f9026216443f517b8766) (ReplayFast.packedGroup 6 0x25ce58184db12e5260626989809fdf185c309834e9fdb085400c834903ee0bb428881a69fbb19c47eac173097d3f1e102850b04c5237e46788de9f7b15cc35c48df885e237a7d6c28906753e9e721865e9ef7085400c82e703f217c414946498c7a192435c4f799ae63dae23b8c909ed3186c35c4f618d720c0c594861a9ebf0bb41984f2985da069a6f6c6430caa1ae26f5c3490a222f0a6d2c08b01a936866d08da51bde18ac6f54da58c5218b46f647e58fca1eda6d1c13f0296069a6d0cda51b46189c6d048dd8b1a0f7203cc07911b93c5e0b486d110a21a32785c54122213bd601785189dc71b3c34645c38a3a0fa42e187ce9dbb12ac30d4eb79d6e0c8c19089749d9b00bc0238ecc89eb13d42a64eb795820cb44a547558eaa3adc0364e139c263222769c0870aee3bdc7e483d096772cec1908323120d3b360338b510dda13bc81b4ecb88161f763ee87db8fb610ca764c9c1074d3aee28f8d729d530f545a88e9b8a3e3e346b94b3d9a42102c68f45198a322cf274bc15302822bea748c1530282069a747c0470a5a40b20aac14302aa069a13bc2771a593a26594834e9ceb03ac07281a6955314945544e6b987e145461e4e69832e06740874e638786025272ec73b0d15396e3388d9c83fb09540fe802685870b0c4f689f1058e24aa71ec33b176e0a4a71cc173097938ce33884b8998b33147fa4e1384ee3582341c6850d0638826eecddd1ded1be628d86f89c1f133c2484e0b812202345984ddd9f92411253dcb2904bd29b653d842714d936762b983d0896f12dc0cc4d8d8c9a0a2416e42479c2636746c68ddd048e382a6e5cd5f0d0a348a6c9c671097d35f633889ae8aab0d142aa86b8998b3cf47d64cb988fa03d42dd9009067932d64fc84db121132c60be8c36994330cc6a4820d19d132760b88c9982da009a5d9c13b028e2eca63cc131021d318e0c78f6a98bf0d1c09681a6982f3b3c83b4bc7823a047c2834bc3836a031c0d3486f90de32025ddc1751ded2ee6784840097672bec7b04bb1a152058a5d6c50704612ea610f913c973f015c02981a68e2304342e887109727145c71e4b3984e22ce25c8cf870b8a12942fd4a75892a439453a4b8f971e33142398cb4971f116c22e8cb8971b034c75a4b8b811e069a4cec3cd079615cc25e499b8c3204e45d19167004e20dc0b881a680ab269c4cd892b058e2672025c04b00a9219602588649453012c5144b89809642aa31dc04b0c752e1e02590f6970b012c8af4b7f809644ea156c04b055918fe025863e925f012c4974b73809632725b8c04b1c1d2d860258fec96bb012c89848ef809623ba5a0c04b2119125e025849691cf012c4734afb80962bea599c04b21e9170602585c0949f012c5274af380962bca598c04b1cd52ba60258ae8965b012c76e46638096198a594c04b1ef120560258814820f012c0834b2780963dea58ec04b1af91f7e02587de962b012c78547f780961fda589c04b1d911e1e025878695a7012c7314a9580963a3a537c04b1cb903f602580fc8d73012c35c41a78096069a4ecc9e113b926be02590f516c126b620f8af092f3102c02491050865256e7de895a801713dc27a83b500160df2470c8e111af2b4c21488d692cf036c1f587f28faf127c537478d874a14dc2b146ab89fe158a26ec51f09b91a8e28285fa8ccf010409045e388b20fe22c5c039024113868848ef289bb09c464c42458c520912229c2c91d0510de14d85e2882314dc1c643f988fa0cf43c68fdc867b11f474341938fae39a2025c58b165a012c0ac819309c1012e596819300962dcc26e845317162cb40c9804b16e610dc1fc83d3067a104458a433d83262dcc2298b8b0a320d545968ff71726162c02581b7086e0e5c0a78b8d16622c74026803501ea0cf43ab86d702fa01e458f8b2689bb077c26e44e180962dcc27084dc83430b44809419392ce2cb459486ab0d461a3c3338193051a3c5a0c9c6ab16521a8c347866712ce114c0d0819316e2058a333cb2d0a42193433382890bf5259e1fc8453080e0ff40448b1e8ccf114c33383f889bb10dc26e84de88a7114c2c546b192da127c4b944e183c22c4a229c437165a13741ce839b0096070c229815119ba137e47f84c913b1114e59486ab0d461a3c596839d03260e6c0d085250956056c5618b2d032606840ad82890096070c35882bb05b910de5968b290d561a8c4b3868f152a117c2298b5d086e0e6c1c8839f0342064c26e84e116822ea41468b330046058c3268bb91f1a102c28583d1176110de5968b5d152a114c22f86ab16521a8c347896709ba2dcc598828d008204848198023086e2f1c5dc85ad12f110de02581c30d62068429287d905761374270839d02a20e3c2558cdd0bf6142c1e8843709be0a6c5c78b9108162e3226fcb871712102c5c2443789be13744d68437135d2d7654a845b16b92dc659683f90a42192c2fd86678a16101c33383fc952b2a54596493f898613544a68919061224fa599c39f0342064c020839b02420a2c0b14b2d96521aac351868a96532cb45949048965b130c26e84d509a625f24b3cb2d0996137427084d512cd2cb626e84e10986259a594c4dd1603136c7694af988522ad2573c071004d2b8624f8b02947729042638a3a95af2be4573495b95ae2584263895a95af132426d8ae087f3)) (q (ReplayFast.packedGroup 6 0x13a63008b59072a34dc0df854709d218bc41185828c5f1a0433e8323065a1eac4a887e10c5d208e3df87c50e5e1bd40328029000a00b40138c8307123c1c8be8d350532208a3c1cb3b0cf6160c3e2806b8dea01aa3acc04d1fe208cc7f0913d01921eb42ba85650b56035c28e85c30f9e1d6c73885830d7e2cb4300837f05da405466a8ccf081e19f4191832d0e5a248a395c233227a16ac06b869b1a5e334420a8d308d37329406b885488ab08cc89e80c90f5a15d428585651fc23fc40f385ab01ae2fb45f18b0f17e214745968601082a2fbc1ca837f17ee0bb45f5845506ce1d643ad87831ce210cc2c1840d0d7e19f4191832d0d361cac491445588aa2f245fa4415882a102c3ed437f81d60dfa63cc04d01ae03a45f98d3307e6335c023885498db14c41a0908308f60a648be4bdd81d62cb41bfce7500960dfa5d1c0ab0a2120865f78bf317ca2f8c4108bf0973b15b44104b95972a1bb2551d0d308652a7e19d833704f62e6a50eccc90416333a4a9c51d08e619fc86b482180fe102c81384148e1f03a4026c56100990c5e288802701fa057a10ecaa3128a24e418b8952814701240238d78809b01342da85b30466035c86780770346287405181b501de03147a88395194208741cd8c30843b20940248299005e087403282d70dee1d8476a88210dfb1fcc37e851f0b8235ca37ece9b0fe50876412802f00921dbc033870f0dda38fc8418cde8147287424c804d00ee209486782330a8e035c77c8395194201241cd8c31005e019437b87611daa028c5ce87f30a3e33cc61f8d730412363486840a3a19e2094017804901ae019437b87611daa1bc437e86ed1c7e06d407780c50186250c35a8f2d218a01546798c3f19be442403d8c6d0412028c10e908320e620ca50ec04d00ee2da44a185b504661f1c37c8ec3036a3bf4077815d05ae03147a885570aba211c1c683a500822764392883702020aec12c86a70c260cc410b90d10d1a45fa423c619143a2a545d1482187d60fa461f476f8d6a20940ee884721891be64a181b51dfa03bc0ae82dd0186031408e811f050e05a40134201868e0d3c7f78b2920610136119913d0192079c0df85b50b56035c100834700ee250c5b481b501de2dcc04580c51e6a2a544f285030a1615d430c838d009a45c41cd83dd0df21dbc8628151054e010c41b8c791eba11223b7c76f194a215469987899a62000c69746f99376273410d82cd057a45d44cf404d846644f40648077036a03bc79a8503018a08042da8943068e2dcc54a8619071a142c27e856513ca16ac06b816302ba0e9416b82a700823e340908f0706ee03c41e9804d1ad635246838cdf1ae6462c6b2404d809a356c5fb8d511a8a2a7c001404da31a013465286f9186634fc67e802b00fa0d640dd88208df3000c67f8cd51aae462c6a74003881610cc3c087890ec61bdc0018064809b2fc45f18bef17fa2f741ac81b7009a102c29886f8a31b335c6808d411ac235648c5c45707f146262de8d608edf2fb45f88bf3179e1dbc5f7421b9376271410d89989117222c6af8c3f07b635520ffc55d0aae06fc2da85b313ca0aac00d903703fd222e44583d907e230d28c3c5750d711cde2058737222a10ca445c88b1abd080603b8b69034615742ab81bf0b6a16cc11981b5040203bc81b8f350d4e142c8be84a721263f4416e828704fa0bfa847cc49211d46160478026a307078c0cd5181987a08346784df1a10a26ea6cdcdf11baa32bc26e8d9a82730d1c09c8619034e0be435c4a519ad2078c5fb49e380aa24ac1688a50936726cc4e182c713c540be8569087041e42da100c2010a0615d435c820116e6142c097861a962b337440c8b1503a92de68178b78a2ff2a8c7f2517d8a6a186a8bac1b522123cb28b9c1cd004d2516184832312892a8e190832d062a2a8a8b7c6d10d19459e2e08b2905290ca618d83270652254a815d02b00d9459657d87faa2bf3fbc7b15141833a063c63183a102bd2db60478b6ca2770b9c12e850b08fd064e23c8192a26315e41a750ed867643b419b4b8187222c1c5c051238cee19cc43a4e9d95d23a7288dc03d02c11b0e3618634a22302b4055884ca21b147c7bb8d72a05b0c0c339902ca213047c4225105807a1ce2880c24b066d35f66be86b8a1f702242bc50f7810e02da87ac27b050e043a7bdcf7b066d43c635786a10cb943a68b28e6ea06f0d1435c8db3952a40da6cac57910bd2cbe35390e8887b36dc6ca8db31b7e10f459790549e533ca45b950ef90b21962876c27b060541ee26d907aa1d315e47f74b9b8cf22e6a873cafb016d40f60558027066e05b481e50e580960e3286dcb331e01432e1818336877b0ef472b4c758382009a638cc710c5231d2863c5c10bf613ec30d49d9853e276285fcb9f03a526764ce83dc867f181419f50ab9fde1ae2854c05303b133de19b8487066109c668d8cf704e231fa84dc4a702b9423684683a6a1331414780508d8756129483650718d9e293a837c12b00b9416616b8f62a0932c540ec504185561ae254ec9c1153a35ea099ce8b026540fe23a8b8ea07b094418150378ce60d3a7becf7d0c2a0d3a475c89709b623aa2a2c3870a8940ce2178aad88522ab212cc259060640b633b834ea0270d244328eb2a013109c46c5005820e3c027fbcc4d0c4e313a581c2ed066d) (ReplayFast.packedGroup 6 0xa2c75d413980d60e6402b804d072a03ac0728b75071204e47e891050e8904e605580ad0271019e1ea8bfb005e35ac5ba875516a2019c648851f0dee35cc3b085c106d23aa44f0828b1d4d04e601380fd10fd01ae02b855d0aae01342d580d7161a03a407282330b6616d40758d5f16ea2fec6a4804900d606f477c8f510532004c00d801d173e04e46aa8b051dae396c69d83d3165a00bc15786191fde341c1df8177135e0b7c6b2845b01f616fc0ff836882730664005c40b05322dd421987810db21cbc3b1837d0016402c2798cf3076a3f84156800f05be0924683406b80ae01346af806b07a604e46aa8089016e00fc1f38d3a82730f4c2ae83d50f5e34ea035c057009a337c6a48d5f0b56035c20a8d55011201ac01f83fb016d01ae02680570466035c2d58d5f1a92337c20a8d55227a33cc04481b701d22fec024835716ea16d42d98b0d0aba155c69d83a5005e01ac05681390e4a396c5d18b2d1cea2b1c158802701e2042c07f81091aca3c0c68383690b7e1d5c3c586d7088207b40f584c9124104e601781b700920d5c5ba80671d9a2d4437686f70dde07ac28f86d90ec21b6c6b98e8706d203c421c85c108f63c046b2406b80ae01340748bfb1a7600bc1d2823301ae16ac6af8d4919be10546aa913d19e602240db804906ae2dd42da85b3161a15742ab877d1d420f2c596850d056202dc01e8c9100d6431409c84b51e0635941b480f50eae1b5c0f681eb149504e6072892e80d73b340f489b680c7102c21991152015015e031805704662a3a02bc06303862d1c0de804d027208cc77c8f510026006c00e805700d616cc2da8e75160a062210ccced0416348a0c4c55d0aae0622035c06304663d4402b801303862d1c0268e7500d606661e9873880d70134031813904663d4402b81c3168e39d40758f5900a6007400d804500263be414c8557161a06f42ae85ab01ae066476b8e5b165a0aac1578fef0c2618642b283bf08a205dc16f8e530432215467d8d3501f616fc12487311ce24444579828d00d508662068be717ea147422d80fb0b7e0d9c0ffcf230491066602682331ea2015c0e18b471cea16d42d9801d0036155c77c81bd0aba06265978199206e19c40bb413980c60624031804d010e08b420781c3168e16ac06b80e901ca08cc2da80eb13ca3be47f0913d027201145cf829903fe0ab41768175135e086422a826709d321543c4426797de2fc45f48be717ea102c13387351d5911565f58d1d167a170a10ccd3317e638d46808d590a3a08643e7440f87a6013482e89e484333c8c7564189873608cc4f28ef903fe1f2209ac433222a0ec2031c55d009a018c01f818900c60e44586804d023204d402685570aba018c01f839f072203041cd85ab01ae08642718cdb1a8a2e746a8421988aa332209ac04d0aae1574031803f073e0e44060839b1ab633b45b285b30b6a082c691821909d20d3c207857307f602245968739026913a63928841094220e2207c55d0aae0d3c2bc88510cee0cda10ccb6516521704599918c83eb0f6420a418987a60dda060c5b50b6608cc0df8ff1010e1eb47f0850b206e030473a8ac7193104d673a80c1899e13a2031cc7907da018a035cf771a7a19fc2c1406398f2018c035839509c634da002c005049101ae03180d70b56013463c806b026a025c07b855d0aae14742e187cf08121d6c73881f5011208642b4820b0b06030433d84ef1cb6062428e80d7066e0cec0ba8eab015a40f402287f28433035c10c41f598f2035c2d5851d026a170c0358219041603040fa8189a02a2872060c01910661c940608595158a06220fac0d70aae157463c806b026a16ac2d985b5043214743e7875b1ce239442c187570ec6393c2e190150d7e19ec66a807f081e3ffc332833705be40dc0fa86010e59086628e90151991018e0268c7900d62c343178ce719a234bc5ce8d3101120864026862f18f201ac6738cd11a5e2e74698808904163474298813500be0e946528b0d01ae16ac2da85b3012e03dc2ae85571cb62cb41588337066219ec33e8ebd05060a341448cfb19063afc686829b172a018a33eccd10a620d5c2b481b90b061efc36c8e3f0e263a1c2dc847b22fa31b416b8ebe8c5f1a6c09a42b181120ac222acceb082a33a209acc79009a10341f48134881b03a45f64135809a01ac63c845501d2103409a44ef811215742ab8e5b17b904d60748be504162fac2b4808906fe025c07b855d0aae2c341d28bef026a086628681c1003208641e881e9173620c209acb0d01d616d42d980e9011216ac72d8b2d026a0ac6158848889d702b401344899cea122414e44e98c0e45f209ac5310a3a0d540db8337066219ec2c187bf0f8a1b64389875f1d0e16e476a847b005245f409a82d710891156026806b18f239440748821081b0e542718bf686ff03a45f142b1832a05b40ba8ac7004e02b4755429d9cea0c0c1588f60839302b45d1406b98f208cc89e916918f201347f8808704663f8489e870f01920b7c3d685750a1615940f385ab01ae115439583950eb234dc5ac8cd11a622cb41bf816705da05b41798d1d19f610342778ebd00d63afc773828b1c5501ae03589bd064223f2035c40f008e13ac0e4806b0e3107260238fb303920a747f98e92881b3344023913d1a621e0c0ee84e9081a2a8c191832d1291))) (q (q (ReplayFast.packedGroup 6 0x3c1c61c85bb0b7e31040048c2a83db07b46138c3703ea30d20f6c6510c5e170c84e84ef03d90df6015866481f327643e3400b99be10546aa4003961a013411985ab0d4a03e407480031a92035c00583a71abe33cc08c80299aaa0f5c031400b81d6039406b81bf010e44f43d68fe10a062fec02483a7007e144473a816d016e009c1e98ac703aa357c0058d548007013407c80e90da61b44352869d0d3e2c3411985ab000600a2154c02f0cc900a601480d717de0e9c01f8ce91a8e06e410585151a3e0df41d986f1190a34fc016835900fe199466981bd055239d40ed873906760cdc67e903d04ca0a2416f80f3008a352c370873322990df66a38515007e03ac06b8d0f0866078c2c08afb1cea076c15b837d03aa14a481545818b020ea2001c5ab009a08cc586869f0d3a1a9436886d301f203a401480d706ae000c33b869307661bc43878e510db619f46a98c870a2a14ac1568e7503b60cec19b8cff04ca0a2416f883d1aad1b6e1d982ad1cea076c19d833704ca0a2416f86da8e1f2fcc37ecbe50d362fc2378c03f07f61ce41568e748d27046437786930cfa0862377cbe504162faa36dc3571aba14542958e511912358441e8d008d370f640314677809a03e407483a68883437c67842ad832a43b2154c1950552099a001c02901ae0ab41d384410cee39d41d4867d0d36076c19b8b9b103e000a34dc1190d2519f61ec806308161f746784003807e012406b873903b62c1c19d833707a60adc5cd8e5104ca40f416f816d158e129c0ea8003089614a46a98cff1a9e14542c9467781ae110401f83a90b02345c58288891a220f643ee458181d610cc09684e9832a42fc66e813f222226cc2c089a88883357468985150a56078c81542ad81d6035c1d3803f17ca2fa45f98433055a39d439c8b0707a6018c5f8443390661c944209023058e20ba156c12d032a42fc03580890a21076e1748336805303ac07280d7037e021c3d68fe10a0613f428581db055a351c5f78515005239d47948d1f1d6e17d45e48d4b08ba350a014cb170a22334c0148664855b3f8416f87ad0a16159489e8087037e03ac07280d7055a01242198441007e144473a8f2921ce0bcc1e984e90a2a14ac3ee840b167a33fc19485931792353a274c3d31aa634a42058685026a13244b54441a27a035c8b484e888673f8416f87ad0a16159404381bf01d603946ae85150a560e9c01f85111cea3ca41798d231a020ca42c98bc91ab10ab606b8bf917e22fcc035852b07b2102c0718433008a39343c041db8f5a140c7f08087037e0ab466e83a7007e076c1be8d0f1fc21eb428182ad19ba44f406b806b1a2634442208d1680d72fc45f983d900d50ab60ea82ad20610df602a88450a222b1a0edc1bf20620ab442b40f98da21a7402682330b5601dc5b480f903b60df461f840f21da34aa206c5171f5a35ca1becd49227a035c6b78c3f1abe2fec6aa852b00920f6c20587db06f9076e07c807716d20134119869d0da21b4c2d581db21da37ca0edcb690d4a035c0ed8c331a8e2fbc28a802b0cca1034669466583c23a3a206c40d04cf06d485f41dba27a2da44a186a501ae076c1338c35179e30dc61e84ef87b23b2a133d13d0d3e035c27782668ca3170c317802b08a918be6ae822d1aa5170e5f8822d17e513be5db82bb081b06d462f8e2d01162a0a0edd13d16d2035c16e81b5217e076c445909d03da1cdc20a8c2683db42cc5f841db81ae076c7358c27179e30f4298902a83b7099489e80d704ce2edc14382891c4e076c1f8873717e233546a985151d1d03e603b894303d20134119869f0da21b4c2d580d703da34642778d6f194220948c1840d056e30fc207802b1a562d9c28985171ae60a0c07c440d809a20948c18b6912861b4c35286f9081a01547978da302d2165608e850d808220da277c0d71a3244f46af8d491aaa35bc61f8bfb07b600ac0f1897883db01dc0f4804d04661a7c35286d10da616ac06b81ed1942209435a9183096a39ac61e852b205512d6106802b19e2115628a8b66881b013435a882523062da44a186d30da21a7402a8f2f05630a0486541ed96d2250c06b81bf227a0ac40f68bb7056e06d479780ef217e010404580c519ba211402a41ed881a39ac61b8c33186a2f3c61e865103d9110632883d912f11036133840c8563344c6248c2d0562343a21cd0d1187e103e1048cf2881b083c68f440980de0da664e833683b70d5c6ae8d4d191234046b085150a56159c03e80310b7a03cc41e8eb905be335c5b982a903b50ac639b8d1084cf083c6918d21045b0fc439b41ff87d221520f6c1e316cd07a602681e883d713ec28285f483d301dc1d3419996da069a0c4c09102e60f4209cd11b109d01ae06b8bf317de2fc420a837e809b1584026406788da300a02bc46d167d0136026809700ae019c0b48833060a1b340d9821280cf0134033805700d60e645fd8233151e337c02383911a76357c1f3839917f600bc07585b50b660e545ba85ab01ae1bf43f980650a3e1bc46b98785176210cc0ca840909dd019e02b806b073201345fd8233151e337c02380eb0b6a16cc1c88d3b1abe0e5406b8d5500ce1c94035839900ae01341198a8f01ae0e546af83911a7616cc2da80eb17f6337c0238d5500ce43141ea80c916ea155c09c838d0026006c43f86fd0fe6) (ReplayFast.packedGroup 6 0xb1c47c4055809a08cc001800b01ca03ac1af8195151e03a402c908700521b4474f85b70b32121c0fa82b90ff2015468c4195810e1eb47948af1017f140c0fa4059809a0d7c00580eb01d2000c0f680591cea065410d81db076602fa0edc00b01d2076c001421b801601341af8e7501d2000c15c81db871e3b820cac00b009a0d7c02c8e7501d62bec1be81ed01ca03a41198003151e16ac06b8dd1032a076c19d83371736099416f816d04360ecc1448b411e063b941228725213a0aa41f680ad0a9d0aa639c802707a6011442a8c83005a33443328d38848b0dfc5fc8bed17ca14b41aa856917ce2f5c41e8bfc8437002c026835f00b239d40ca833705be0cec13281ed03b62e6c014823300062a3c15d8dd106fa03ac07280e90b56035c66e8f2d0552441414683d31682086c5cb8cd11a7a33ec1228d38832b002c026805903da03a4014823300062a3c2d580d70da20ae42db87f919ba0aa4243805480b30df40f6804d06be002c07480290466000c54785ab032a01648a385b70d3a1b441c3838f05620ab40b042b185620cea1c3c12d070e05141d5438781d6035c154843309d20eaa154cdd117d2333468682a91a2d0df60f6800b01d603a40979093057204bc1d9909a86bf1a9435b85b68573013400580eb01ca08cc0018a8f18ca209c67b8b7905b9086e66e8be906fe2fe429689b30af62f9c2c98bf483db013400580eb01ca03a4014823300062a3c7f880870f5a3f84578850309fa142c3ef81ed03ea3ca473a82f302ea0aec16e81fd071217d414a8151043642b41b18eb709aa090e261897c84372cec0ffc9d91a4d07f60fa881521360e320fac059025e0e320f6c7ad0a1613f4281808715e23f847f881bf027207b4849838d0bea004c025884d17962bca0f6cf2900b20e3c83140c983c214b438a873c801701dc02680c90da616dc74f861d001608cc0018a8f0b56035c4a181ed210e35bc41285510f761bd40fa804719bd07d687f8c3e83db165c0df9065003641b4252908d03da3fa2064c0c9036a002c02680290466000c54785ab01ae35bc03b894303462da484388251d8603bc025806d01861bdc3de81f503fa0e348a385290b6e15343688e6b081a103c86841fd809a08cc0018a8f00ee3b0c0da8b690346012c0148943070e129c831815d0df2010415d81c116e107d60da87f90d6a3cb4219910900a903260da804d0052000c11981bf227a032403b81a316d2250c010804b070e129c831815d00822dc2014c69f162100865b481a3004203ba005c04d0466000c54785ab01ae002c03b8029218242c48c081f50c3a154488787ba83eb2da44a1859b0b321adc357804d0466000c54781b501de012c061906d20c6129c776815d0df2040c0208c751e6507b6292835e805301dc119800b0b2e3eec742400b809a08cc0018a8f0b56035c2db869d0d4a1b4403b8b69001643048588df32302145476181b52056012c294838d21da424a005c07716d2250c02685b70da61a9434f823300062a3c0df913d0192002c1c7802903d20aec0da8c5f02ba012c5b98f35008207f20f4c94305ba06d40ae859501dd00a60268233000616dc34f86a50da601dc89e80c900160e3c77d400ba27a079c5b48943151e0eac20083dd001606d449784a70043012c79a85030719002e66e82b91352086a002c3370676092c1814003800a3524026800b000a000c2db82330d7a165c58685ab01ae07a40f68cf30052357a002c04d000616dc119800b0d7a03ac35b8b0d0b5600846a3851503ea06f429e8dab0532004c022801b173e33a40dc85690416347c39c8cf705be0ba40ba8cfd150a34fc1ac807f07fa07fc1be872f000a090a1bec3d307b5090e1748cfd05be03ac072872f0dae090c079826515e632120ffc5b90b7a1ff42928d4a83eb013400580211a8e14540748bef0b56035c669806b8a5a07fa010c04d001603a400185b704661af407585990b2e1adc35486af161a16ac06b80210a7a36ac009801b003a2e7c035851503ea07a434981ed0e7233dc72883d305d205d4818837d09de33ac67f83d707b71efc2c184d316010f5e29583570db2187c7ef85b90b7e11ec2288d4e86fb14ac1ab8ced1a020df472885150f7e160c33d86da86fb1b6430f8fdf0b7216fc23d84511ab107d606b86ef17e633dc0ba8a850df901ae2d5804d04662c3400185b70b2e002c07480210d6e03ac6d58b9f00361af45fc8d5d01ae11040fa8a8502ea33da010c0d70042145429583a703da01ac0ff8cd709de33520ffc1e12055008635e80d717f2357401081ed03eb19f46a941ed87f63a82010cbf90092357406b81ff1a71002e0f68d49009a01dc0f68b69000616dc35482330b56035c005853d1b56006c83288251ade30fc015840f21a233dc18182a30496095c68c833b0042460c2898b6680170d5c8438d6f001620940248c3f19be33cc01590ff0cca1e54376851708f638fc8998d730e7a03c481282991aca03ec07a8d0700123242005d13d1abe30fc6aa83db001507b603b804d000616dc11985ab01ae07b46509065003636ac6a38c330a2a2fbc1be8cd283db013411980030b6e01dc5b486b703da36ac0da8b9e83db0d5c2d5804d046601dc06b81ed227a20948679181218214ac22a8b1b096a309c71387b318521b6471f861f1fbe1cf42dc847b0532)) (q (ReplayFast.packedGroup 6 0x1ffc02a839f073603dc09142018aca1b7a091c06f00aa0e6c1cf855d0042058408f837680ab01bc2ab855d0b6a16cc132802100061ffc11985ab01ae01dc02a829904021594285812307a60df40da909308aa0a341408f0705663d44022835f1eee161c3df87c50e5e1bd43af83b710aa0d9c5fa846117f90ede1db80651a7a001c67d43b7982a3ab4600435f9a762fec75d87f286ab147486a858682871f143af87cf17d1048e02a834700ee01bc2ab8021046606d40968e3706aa0a04159405580ee01bc01080030ffe08cc77c8055036a03dc22a8395027e047c08e8ac7106e1dac422405580de01dc2ab85b300aa008400187ff036a424c0918143065e21441af815b051a39fa1afc5b50b66067c09f8129165a2d848be82b18b820a4a0a1c395036a08cc77c80030ffe050c563815b22ea0cdc15480c3068a368a0a1c1b52126155c2ae85b50b66000c3ff819f027e0ae419b8293032a3a22091c1b521260e943e48efd02c207d42079107221103b675f8c0680df01bc4138029081901be0a188270042048c03780ed00061ffc1b98455066e04741a288371b4605d452341438042048c03780ed0466000c0da82b1028503b600187ff01ce00ec07642b199ba20640e990bf00260ac2037c06f004208cc00183a7151e33744c7882709a6265a0a1c98b09b223c2076c82708120eda037c12306be050c039806f01ce03b400187ff034e15342048cf718c90ede1af8154824701540108233000601dc1d48379151e33744c48995130a3ba4302874d0f2606d48498efd1322048c24f848480ab158402a40f78f9206d477e8161128602ac884405580061ffc01086d30b6e165c2cc85f110cd008601084a700aa03dc1db82dd066219bc1a286d107b62cb43098f8d0d150f6e0108055000603dc1db8331028a06d436882330b6e1d1c21d85d50a1a132c1ed837f0366188448b84d5147114367e4844d17350dfe50c821789aa243a0e2c1c5030903de255802180aa000c3ff80f7076e0cc416e83450cde00841bf8b2d1e42184c10b44cb93ee132448444338942105624f8a3887b7247451f84cb14890dfe09680030ffe0cc433781b50da208cc2db87470fa60f6c0ae8e2b01de1434203402180061ffc02a80f7076e0b74198866f068a0dfc59682a7068a2cb430c812d036a01dc2ae815d05520c0c4728e7500423d1c1d2437f80061ffc02a80f7076e0b7419883450da208cc2db8e9f0b320dfa1edc0e7208e2de21bfc12d036a01dc1d583a902ba0dfc1aa8041133641b21dbc05505120edc36880030ffe214434543b7904e015207bc6d105b60cc407b86090b6e2c8c156c5ed0ff9068e1a3860f17120edc30486870bda1ff483841958a06142c30d8a9481ef1b4c2d986410aa90156001823300aa03dc03b8195073643740d1833b066e09ec21983fb1e7a291a0d1c003034506560da80030ffe06541b9833b07660b5c0ae8ba303d1065600187ff032a16cc2da855d0aae0ab40f4803f0e7243dc19b83db21d90ab60968414832b06d4119835f21ba0ea420a819d12860654156443396d2100c89e830283db0ea40fa815c81ef1b4c2b085b7005212ac07b41a39f9a2f4a07bc5610da607b419d40558676000c3ff8233051209ec03b858100aa15742ab8433072a06d4253814505ae3be456381a3012e039407b892f1e522bec19b8a9f02da009c056895a834716d42d9828700061ffc0218b69034603bc41b90f5166611248be85958ce22cb2219c0550aae15742da85b300ee0a1c00187ff04660e940da8fd12032103c0ae80e5032a0ab419b83db8d4e40da02ac28900ee0a1c001823306be43741d583a7151e129c0da814500aa03147948a9f16820f6c4438a3a80ab0b5c1d58145036a0e9c547837909320a2414387ff00aa039473a8afb032a0cdc54f816d1682009c1ed8887015a10ca02ac145036a2da476080ef0042030c02a458180061ffc11986d30ac23fa474f85b70a4e423441f801b003a112c8328a9e886728942198a188af733946918d1f00c634822a6cc9d02a915160b984ba8a530ca4493832312590c5618a892689d30c24190893a898b0aa46d144b585ee042413144a586120c84492447b868e181c01381a702120aea22ad11112863cb2219cee909ae1d3454b8af70f263d9220ac1b51dfa0ecc0ae440f96d2068c76090e4881b0cec19b824b849641621edcf031dc90f5e26a84d3120d015619b83030382015419d4387898a2ada1bfc0130562012a1bec84912850d56751801305622e7a15cc5c10be90ac639c8b68855344145b44245892e3ec41a740eb8c2a1512035c59d208d01568769174809b0d140d3400b934e278a001c00b009a08cc02a86d30b6e1af40748003151e16ac06b80eb00d6002c026800304662a3c07480550da616dc2cc80eb0d52165c122816906c21a32075c04d00aa1b4c2db85991d3e0d7c00580eb01ca03a4014800303ea12ac0ae805903db196414490ae80ab013400580e90466000c5478055043607b4122d087167634aa0f6c055009a002c074823300062a3c2d580d703da01ae50e86ef08821454035421b8da216dc354868e80b300f45794055809a000c00580e900b208cc547908700aa086c1d9833b05123de4772421b80aa0134119800300162a3c0748059210e00a43fc8d191366136c0edc90511ea) (ReplayFast.packedGroup 6 0x185c7ab47819f6e16323bec29722020a4a3b5c6a70d3a19623afcc1b14551aae28286aa88b7116c7114759937e277c19288fe8eab11341474747927a25d4186894a8e8b25a4214889a8e7b2ed44e9843117691ce631184208e6b272c21888a28e6325742a4895e8e4b2b6c4e3854915b11a367f7868c8dcf1f343738ffe8aab22d42148a30894b1b4c2aa432987ee1c9218dc31b20690086194802086370c6c252467386422512061c0c30ed519a623c8b2a8ccf217433445cf8ce6199a1bfc5cf06fd1cb61a48bc2896b173c25a472b80062072392c5691ce51c562328a808c4306cc31046f382d21bca389c41f151d1c3e55688c68dfb28b44588a27144606c42148b5e8df30f4c46e46f198c2380463983eb1c310f561ea83e922c50f566da83d51b791b86565842911a1170e2e1846b22b50d561f483548b87380c23b8cb68593000c40e85c28343068454482c9157d1b7e0458a288db70b5c3fc46c19c020fb46fa46bd9c26344a35bcda9193e11e46df4607856e408c30346b38d661adc166848913991ade4dd82cf15651ace4cf848914b51a9622f903f1bfd1a4e1ca913686572b04195894a89833c1c260468da046215a33ec9dd135626fa33bc109034d199e12982fc8cb71b4c32d465192a20b24498431f933e0c7c4e7462f825e3ea43598244861718bc4da8325061626e2317c90711ee23e230cca591a4d18566548a54860f0c1c8ae44cf8a1615d48be86b88927133c249440988123bb22e1c7fd226115ee7dc857a8b03041c5bf457b8a9e134c26a89608a9b18344bf453d9efa1ae2280c85b162511564fc845513e1039e368832f01cd0df650989f9061a27ba010c37d004113be8a181b5173e2f0c75144618b3a14f221dc293065e098a204c6a71ef90f6e1678489143d0dfe175825c846702441e541238aba0d3a001c0030245039e337868e8043406c51040038042000c1bf40218042000c3ff82330b6a039c42883050d1d099e2e08f8c8467039c01083050435039e21d802100060df465a800307b6008423082d103660d4c3a487290466099c2048f9905ae039a244c2cb05a224aa230c91d064a292221dc561087511561928908887708cc03b84ab07522a3c219c3b709c6427220ac5e70bda1ff42db4409804208cc00182671f32039c79d825681cf075407343db8d8e1b0452443b797ee45b46b4437d863e0c7448f4267860a291c4398257a17a075626a84d3123d039e4f48a3121923b42010c02102450316250898e80e7040c3334021804208cc00180d700e6095c03b81b503aa039c133806f03d238dc0968f511dfa0114062839b098a0f4c5f58d1d10aa34aa133c0730042342a0eac07703a907a65f581dd199d07560108073038b342c69481e317d503066858ccf03be34a2039c0030ffe08cc03985b30b6a15742ab80c103863be47a88b470556006c00e80c5165a40dc33881b502ee317a060c1d500e6155c2ae85b50b6601dc12b80210006035c5ab80c109320e6c0a28151094e099c16b81c51cea23bc35382a70c263e348b78d9b196a3ddc8108b4f1e1a0fa405187f2838b155c2ae80030ffe0714596885103d107162a380210006180435382a70c263e348b78cb5080e408471881c484cf16d42d9802100061ffc16e9167069e45f43ef8b2d03d319c452341198d8e0d32060c02100ee075403982570006349c0608aef0405030600183a5161a155c2ae85b30ffe07a401f81190182099c82f82c38d4e3652133c00304050756039839504ae08cc2ab855d0b6a01dc010800316ae349c0ea82d7108e080a0eac0210b6616d41ca8391036a000c3ff82dd03aa0e542ab855d04ce04f408f811d15f6009c1c48203840610cc24d8a4284cf3f441018ca70b820ae41a7917d0fbd080e20a8a3e83ab06d44a18b6901de057402580c3032b047c08e802680e701dc12b80210466000c2d580d7032a01cc58683a7215a2d5c0da815103aa396415182030232086c2fc8cb5169e34ac77f8bab1e1a13bc6904203804208cc0018b69173e36ac75184fb0a0a17ec632886f196907565ab90ad01ae099c0e981d516d2021400984fb0a0604641bb820307a615ea039c233004201dc03942a987d20fc462a429da10a285212bc4ab00ee15840108233032b0ea4039ca8f21590086001802101ed01562b088028043015401080030ffe095c03b80e700e611540ca89431dfa0e6c2034195836a03940568af280e706d4010805504ae01dc073854700e6000c1198195025a38dc77e82a9073612642628e75018a3d4485090c50ff218045a681c593e62854516850112210656010805504ae01dc07385b50b66151c039800304663be416190c5038a039419d833120ba198c3378535053a13147968f19025e12240ca87ac853b03940da8ee102c23a9c40a829c838b42844a18c2d1dfa0fc424c89e7142a28b40e289fe84af01540108233036a01dc40c8cdd06fa0cec63286af1b563d8c5cf8cf704ae2f021bec2330a7a0d7e632833a838f45e419d40e7968e071c5a940738ac21b4c02a8021046620640da807319ba0d7c3078c970cb6171c5e08b9f06cd01ce03980e70da6000c3ff80290b6e196c33085970b3205541b0840886bf08cc1af43679b5616da1afc6d321ba2c52091c00301ef263c26a88f080df370450f82c51405015603780210006))))) (q (q (q (ReplayFast.packedGroup 6 0x47412780271cc60d3a1bec5b50aba1fec0448023165e2cb47b19037040638ac4288281043a033e2718d2280cf16d402b853913ca3d442ae90f32286058c0c78ee1046e13bc0de8161074a019c067820303d314e487485951cc9033e35a84391066101c359811f023a093c1408027069e39bc04a83c50ae624b2033c7fb0112267a02bc161069608d402b80130036007409587c9019e14243fd805d068608fc1c883890aba16d42d985612142431411886f900ce1fe4793868d0c2607e45dc905311ae1c3c7bb82d112cd019e86290a1069608dc267834f0b822ccc7bb8967034221144ef81dd212d015e0b08235069608dc3c687370ac208fc77e81b5018e04a402b80411286009c40a80ab12a23d04878405786961e3439b8561047e3bf409782350ab2151c770840f218a015c1f48f4d00ce37141ee858d120e254443a90f10bce3bac2f48333086e07a424d837d1435019e03380ec87d33bf409780c7036a272c09c40679e9a30b41fb8a2b14463a9450a40578ac208d42af823f018e0d2c2ac90c5036a3bf43c683e900ae25444bc86a100cd015e0b08235047e031c0da8efd046e20544ba805700ce1b3c19d4067825204bc033440f9dfa04bc0da840f018604e23c6c23502c204b43fc8f271dfa058c3578613020208fc0c7855d04623fbc0fd81f9004e047c5d2473782c208d411b878d0a461cdc11f85331dfa06d40638943102a254239bc1610f1a01041c88523046a0d2c11b85ab0aae16d42d989cf031a0674097851113a608c42678093102a0d3c599873713c206824e7c1610b6616d42ab80030b561e341c882351f6e0104291834b046e058c0c789d304623c6c4e78163031e0d2c0b087370016047401381a103f6091486d89e193be077479f8bfc93bf338422b8cd8939f411477b8f0916663f223c6c9e1031a0674097878d02c208fc11a834b07d2273c005478d8f1a27840ce818d02c208d41a582370b66431411890a11eee20544ef478d93c206740b08235069608dc290878d13a714842ab85b50b66274a4f0c161046a0d2c11b8efd02c608fc0c785570aba16d42d990c50462428478d89d31eee277e4b3800b197a047c08e89a922b2009a4b3c0ed185a33344b38be893a717041a781fb032a17ea21bca01058227d2033c16121e60d2c30e8237218a015c715876f04461e1c86d8a7b1eee019c5f68bfd17c62f9c84b843680cf07740338ce104d6332a02bc237051a015c8788815046107ee0fd8230886f09ac21b43e981da431406b90a107d22fa442a80471999015e3b789690502015a3ebc7d71255273e88489cb874a14dc1c6882f083e024c118492d9af6404c8aa46e7895e1b9a472c92d1171223621080d11ea10d5686290a106aa03b239ecfb70e79103e20783a48b232fdc69b8d6b11ca336c023851d005e164480b4719813e02744464405880a2d1438c809d161126e62d389b8937b294468a4923924635aa4dcc0d3046126de0438230936b3dc41a749af843e08d243bc8770d6926ae11882348b2b16cc2da8003103a2dfc245859492cf011c4b34737985a428486283f117d2344468780db0e6d267e1fe80b4915307e4454499b843e2cd2432c6b910ca186a4bec01b02ee2e7a4bcca1d03ba1bba02bc0570c5642e45fe49758872191c4b4d0c503d2083c5e781dd184d254611a823f018e08c202bc2650c8e019c5e78bed17fa2f9c019805680cf077475f8ccb00ce3382440cc41110233d24a7c02f00c925261058ce2920f08d4483823e928b328c6d68dc709ba365a49ec5210ac524ee11a823f01ca08c22bac5710aea2b4a3e5c7cb1a3124c608282628f97387468547138e2635ea2d7c5af0f96177a496c4291469249e7fb8c52924b088c832492399de082c6934921901208e2483c0c722a921de8c188248f0f191431c8786891f39944e0848f092215045d747878f0e170443b45918b222fda47fc6d3047d23de69382751ad923d6082826090630bf417f81f71931090e26a84d304851e46301879087d70fac6ea431990622a8418c8ac886573f0c1958a5e86933edc11e4237869208d611b823491bb3bdc20f474791ba1d1c54d8ac091df21ac83b486f9ad621bc61d48e587d2356a2a9c47d0aa523765538746919310bc21188c8919f16dc74f9068917b293445e48a98a0e455244dc561047d222e57c88ca8fcf25cc4b885491dc91e463c885490e361f9c361486f841e349a433cd5f186e083c691485ba312340221ccdf30871215e8a385b6909308d47a9823e846f000c11b4847854a0ba40d348459a7a34dc22b8d34908311b422b8dce907f31f4437483d9d6e290450c8325122920de413823090672e84637483187c62542417c5a720d9156e2ad841e904f2a1c8364823a30a069a1c1c38307760d3a410c429142d206633884bc8fff253c54747e18d5e2cba33bc42314650416082867681d703ac39d46a587fa108482d4581971e11dc352456f8ade0f2225bc4b70b0104266c085c7009b0424082804d04b90f3e1e7856f8ade3ef23eecd9d150a293a3edc8cf11aa10a456847d3885e10b445447c5a29e34a2137c26f1a011ef6535842714e51dae343876a8f77293c824432d865a0c8453142459e3a09123c0c78122791eae1a390aa8f2b3edc37c4789865e1b523c2c50309fa142c5dc4783936e26ec18689ce8c2f) (q (ReplayFast.packedGroup 6 0x1bdc3b082c706d51f2609f91648bb343642ec8d1a8f1b1b4c3c3c00310911cde7808ae2882b1b4c001881d08291c660bc89c28e1f05e451046ef82f22622360c88f0852244a346c71911f60264451466f8dde2fea317cd03115916467f8918708fd0f9e1f386c08aeb16442ba431f863e26ea2f4c575114616462f4859101b6301c8a58bfe8b232f44623802f0b22310a2f4cc0d01b6313a2cac429131916462968c4f0a32311a2bacc091b7636a46ba914b189515ce511842911610ad60fc87ab1fde0bd415a435586d621ec28c40ed81da3eac1aa451f9b92362c6d88c110652314a1aad0c506aa15a467143c590ce0f1445244c18aee024c72d853c892f34644a48d0a889f1264002443b88760a5a224c377002e2dfa1f1cb3308910f562e0912482c7058c471409f8e8e128404f43c791921c3a07cc3d301f241e486c431982c6050e21481430942126c57641638942126c47641439f2e10a424f8ae4827324ac25087d681f30f546d78da71b5103b686280ed09e214740a1409f87c60c62037c06f1aed027607c809f013a225a07cc95701322342061c04115e5015e4c48985130620b44c3401b91ee3452002c057003642bc0618fdb000a058c7ca89508187001411f401b800a015c00d823f046a06d410a801901f223c426c80c3131503e611a82150032001411f8efd025e06d43e480570036058c07c81390112107c1e34163846a085400c816284b33fb419840c382c2030c12c83aa886f170443243e9a18e1ae21e3c3a91af607a6413895082c70014204816303d10966020884e83d33a1411f416382c23c6c04381b50271040e198833b03f20d82002c00500ae200a002c2350b3a1024081823102c6015c00d8ee103d2000c86e884907521b4400289c083d310e4478800310921b4412c410380ae000c42486d1046a087c01487f902c6207400d81611dc20eac1d48103078e07a4033833b066e276468a843703b50f1e478825989b6265a081c0411dda0e240818027024207dc7fa8337052214947fc42458b36000c88387fa832304bc5778fb103b1058e001816108123c6c11a859d046205840018f1b00ae0ea42a182591381015e1e38409047e06d407783c702c608fc02b8fdb0f9243cc5c0819121160fa411a419180360f1c11f81b5015604e477e812f1076015c7ed87c921e620e424d824482c7064420481b502c603ba163c51f1101058e0c881610f923bf4097841100ae3f6c8798163078e006c1d282c71e8243c449d42c7836a02ac852813882c7058c204816103221f240da82c6833f06fc2ba85f10f0d06461e3823e82c706440cf8162881f073411a43c78ac2015e2048057046a08fc3e48efd025a04bc87983c7046214cc413852307490f1e02b823f036a1f2411b816108120b1e40a80ee848b164468a41e993b221ba02bc01b01ee058411b83c70b66102411a82310aba000c2da821500ae07a440e801b13b209120f4c1e915dd015e29c9143103a006c87989c1002600745bb83a5081e03e44ca8989130a2644163849f00ad103e24784970c5e113c33a8579077e0dda1e3c9af078d10260c78ec4878f000c40e801b02c2155c2ae823504420f1c4ca8989081204b43fc8b990f1a3c6c309899100ba3c2424f839107ca2ee44c54409932a1b14001889f0362151c4c28605058e0d4c3a687e3018a18d21e3c235044215742ab8003103a006c0b08ee11e360f1c09687f917321e34353861300ba0d0c784839109822ee437c89c90986271a1e3c16100063c6c11a855d0aae20742d985b5046e006c1e383db0812002c198833b1a2a07e4337853d13b110260b082370b6a16cc001881d0aae157411a8f1b078e0f6c110801b1dc2047c08e8281081e0d3c599840913b234540ed8437066e157e4288e7e886f39b426d89b2881f133c0fd812f004e0fde1c4805c87b71f2c005811f023a0a445b08b2911520d3a1e3c2210aba155c001881d0b6616d44e985c1025601741c484cf069d0f164b487ca80cf0a0481c401b8036019c66e8803047e3f6c7ca40959e820eaa033c067003608dc770809509de150c1d4409580ce08d410f801b047e02540e7825910ee26f4770884900524374368840d038a0c0450884a1217909660b087fb011202d41d583a9005243743ff83711ec61744164409580ce006c7ca406799ba006e11b81611dc2006c6fb834b046a0894792821f0a720854277823f0aba15842da8067039a091412c809500ae0df624483db13e1025608f811d049e0fdc013834f06ee02541e283c7074a2dfc89b425982c20d2c6fb8f25048a16d42b0855d0a721fec0448023165e2cb481b8f630ce2414c5bf8d1504b235b422e8d6284b328fc1688a18848b157449187c70ff602245978b2d10a21032033c235042a37dc10f90f316ee1f1c03780579816370c6dc8d891de2313200dc2371dc2015c29c84ef1136015c29c8ee1046e13bc11f80670aba015c29c91431dc208dc2778b7700b6007400d8013037a08d4792821f0b6a07341d2825904060ddc7078495092e091422783bf058509660b086b50872002c146888108d20682033c0570a723b8411b84ef1136015c29c8ee1046e13bc11f80571ea216742ae90f30a72450c0b1818f1dc208dc27781bd02c22794033839115de0df4101804108720ddc02083f702420cc412a825887ef) (ReplayFast.packedGroup 6 0x19da136cd0104da348a276c85121b90f2e35f84ec87930d1c2b783cb07920aac06543eba0f62182154c2a907d5082e8438829041642b21f5c3eb18b512ce25988ba82672bbc099432393ea29dc52f83230fb50cb6196852884b7096c53d496b8ffa08e2450c8a10852268244ec96b085222724a5c4d3117524d649a894b12da3db43d3499d922a265e26d8a40867f26244c288f1132e0cfc4ca4991810603524c3cb3310c9234e24f88d293030a243268f3890b30d8442c8b5c92f30e3c20e48d9884610bc46c497591da23dc49549738b023b924b4c96914ce134c534496989a2135c53b496788522992115c22b1b49104620883a492a7063c0ce8bc702bd21a6214849f159912c62588296908b077c6ae41e39a262fcc0f18d5c8dfb08c47348bac8ae3211437e41fb837e21a2058d0030161032e06581fa845f15c41174949868a3d82262c14f098924ee1e9899c85871abc1614869811e21a249cc3f312a520c61218f4e84a7094c418487d90fa10c480449378b4e0e141de489584ee2dac7174385870a172a3a2c745086222520c0c937030205fc6104895912a1d12193c3bd07190c3e193831b061e24e249bcc9b02fa3112158c2b1140d22d6487891b100a223a04dc09b116922de04d898a8ab7156c4dc475f8ebe10bc21688b6919b2ac4466492d82f22afa494c9f509aa242218ac31b14aa0c544f844cd9252299c2668a70845f08bc7dd4209986e33b41048d2284f31414309903084ef09e413ac27504ee320213ac27504e6324a13ccd0b1a3609e463f490780ea2b9a47bcd131ac209d469148ed9c2e41f4315862d1c3d22460d8889091c71abc5d648df9a4e3f5c64648d79a46427418548b1916211dc22e8cba81a3107c54780d08c47188c72b416b82d6315a458ccbf08be3852456c6111dd91fae3f582dc91530a9c17586b88b970334210425b868a096a1dec027019a0ef229fc53f0b9502c640e80b110c5217e16d8e2a8c0b217c7d444858a1a0cd20b5c17f0302308a093c605093e049c242816b16a90f5e1eb8ee48a7b25cc26a898081d703ac29e48419082375a44dc6d5057121b656d849f15a91fae7f7881281a3107420d80d11b551f6e3f58a5e8fa7237c3ed432b86560c1c2e685808c2b34a469386271a5909b61368c88860f18547f28e1b060d185670d86151fc91cd63e98734819b03344364895884e2252409c81305b909be1378d2290f72d042e942f7834e0bdc47a40eb8d5203aa43acc2f01b6348a427cb331e0d1bf653b84c714e1116e80f845b08e61bf222dd01f08b6380a422c4c309a629f2328c65109b61ac22e6cecf20ee0bf417d85cd179120ee4df89db138e10b40bc483982f226fa2ffc5ff04be04a40ae482d82163172412cbfd1ae2078467048239a42402c6724803806630da137c26f1ac10136026825e8edf3edc4e089b88dfb11746fd467d982e3fd2328cae115ed17a66918d6104f232222eccec713820e8a1becbcf03c630f214ec37d05390c3651b8a17061a282202ec05d0aeb12ac002451f82f22852267c5070469076e26781da89d3068433e42b189d22a644a3405d80ba0b1c15844cf8ca20b441628936899723ec26a89c687b718ac3168c768563132c1ed82b100ba00a441987f91351132e158840687b70ac402e80030b560f6c26590d90bd1132e158805d000616ac1e985750c5d0f6e02e8cdc8563000c158803d0ff62e9c04183c5800a0b3611b8da28563017415882c78da21e1a158c16118c6000c5bb80b501da01741fe8849046a1a841188cdd094e0ac47a582b5978a3b92158ced32132418a14ec989132a0b344c14199866e0a045cd408b81162e2a0c6cb27136903e6867829c81db005c5b1405d8b6a16cc001881d0aba00141ca8235046e03b479387f9025a184c353805d1c6e1bac1e28ba5056a08c40cb87d706010176001881d0aba03b43fc8fef0d4e00147938395046a08dc2da85b3031e08c42bb805d04ce40e48b7899f080e1e5435985d880bb00141ca80ed025a063c02e8003103a15743fc8fef0b6608d40fd824d004e052c02180ed031e000c40e855d0ff23fbc2d98235046215dc4cf40ed800a08dc11a8395094e16d42d98003103a16ac3b7818d056204fc1e2800b04ce03e41ed8199058e147c07680f68333133c110819887b7000c158881d0b6600141ca8235046e063409f83c5001603e42da82670ede3edc253855d0aae151c1ed84070df90f165e3811d023e01744118230856306343b78005072a08d47db8237094e15742ab85b50b66000c40e815b18c604a411890db0f2a133c1a785c10562002c0218ae30a22024c8b88acb11a210a468942b1846e16cc2da855d0aae000c40e8005094e08d46318231099e0d3c59482b0831b1dbc0028395046a3edc11b84a70aba155c2da85b3000620740c5818d031e052c02e8231099e0d3c2e08b291666043c4018043004e07dc049833122e212ec1e28e2f0995200e2d985b5046e15742ab8003103a00142538235031e08c4267834f165217040a582928edf08dc00280030ede1f240028235046e129c2ae85570b6a16cc001881d1e32318c11884cf069e11fc2e08b27177a40dc3ebcf2106751dbe0028395046a3edc11b84a70aba155c2da85b3000620740c78231016a133c1a78b331da60ff2163c825186232843b7802f1d06))) (q (q (ReplayFast.packedGroup 6 0x12ac0728499036a000c036803d027e2bec873805901fa0f4c09a8951090e337411a86af0d5216842d28827150e1fe4022801f039a0cfc10b41cd851a0a040cc852716822aaa09ac1bd00b6009a036c3a7036a38dc0ad812b046a270441b4065846e1afc01f838f160e004425384ab01ca06d411a821500320194189852506ee02ac88881c91bd6016408e828d050a45d456381d1039d019611a8215003208dc35f80e5007e0e3c00884a7095606d4001806500da0a5c148813f023a368c57d8027158e07443488227039a1b5459484b51ed101b60da8af31c6e002c24b888680cb08d410a8019046e1afc0728759007e0e3c5838011094e12ac0da8003042604fc02c811d098a368c1408afb04ca25e401383d306e2266c036833703320b7c5a081db00c901b60da80d7065e25f425681db00da078c68b8d191112394468885ad0269076e27484d503b5084e01f8b07036a38dc0ad8f19222204a41bb84fb09fe13bc802804d0876337425d82b4839f38cc0bb8f2b0b9e17d20c2c2431d6d01b65f4806d0dda1d8c6718fff1a21019603288310992135456b40659b6e36fc22e843c80c7000c06b82f30fcd00460a281b50d7e08dc072801102a2129c25581cf0626018c1d380e5000608d40c2806504260e9c2fc82d704fe27043b782310d520bf4508830b043a250444284270619084e11a8237036a0a8472c82131e560c52150c2dd1382121a032c235074e06d40018dd100ca42b464089c1054633e40798d1d1e063c7a032cd231a5601943b78e5911e613544d14065932601942204185846a0e9c11b80e5036a000c0c242179ba2000c06b90ad042e264c337881f16a2374a10bcdcd172e304a0c2c26505ba17e42ea82131e56061418d8a0b061e085a109c2a30b8e08c417b8f10830b3dbc6918d291af606141508f0304263d2c39242a187da2002109cabb20a215243108af4830b061448185ad195e11d46ea4185937e275c31089dc80c708dc25386bf01ca06d40e783130baa24bc0088169028a054415e84ab0932000c583838f007e1d6429288bb15860f4c03182d7046a061410982a1055607ac2fa8e330b9e0fac3398a4685572a2c7958a1109ce1d748538a0e85434274113889b151605e43ed8aba8427084c4c983ad1676130c26a8a8b1201084e47c8838830b05a40018d2306b242b464081c31a4a117c0c2817303a238ca031c0030bf22a2c7958063062a348c3de84c314d9018e06b8a0d1a4634a46958ce51a3e34842d6806280cb0eb448185ad00ca32ba0e7c6bf002205140a884a70956084c1d381cf05ae0a544e0844d090e1604772820b1339073e07281b500060b7411a8527046e05a4348832b0daa0a847b7883f1b36089c15581cf196a35f422085810fcd0a86151844d215a25ca109c145036a1afc11b8afb01ca24bc008816902a2129c2558b07071e00fc45d837104260b5c14a8235089a041425a802709722b1c0e8897d044e173c89842138d2208dc0b481b5000608d436a82dd0fc2084c4b28227039a20fc25b85450ae1084e563847a80cb117c6f34011828a054425586bf01ca06d400883471cb2317c57d823502e20cc4009801702ea13aa008c4a709561afc07281b5046e08d416e82150ede0a2413d801900220e9c2938d7b0462121c35786a910122a7c43d4011846a085400c86bf01ca08dc49784ab05ba09ec144876f060a05140a882bd094e025c24c81b50006035c583838f007e22ec1e9837112f2070c113801102e62d041a68359030a084c15080650092351a150ced917bd084e1508d7308ee1174661418584262aec365900f0e9a1f8c8288549030a18d43018a9086b30eb448184d5084e23f21a6cd5d00fe22c44e1407f8fb620e2008c1c3042a006416e827b05121dbc18282bd01ae01140e889b500220a84032cd53191e33c45fc8d0506b201fc01681b9212a0192150c00301ae16b410982a108ee31ec6428063190d0a8667a8d570d36352a109cabd15ea2a4c27282a10699004602280111ae63dac0018213147900466c88e091b3e384460e8cc703720d5c079856d00fe102c01680110eee0ed2109c30500061f9c790873b0d721aec17d84e70425240e26a8902936b0a2418282bd137a000c6b08d5d136a270e5bd8549125926f641c8d61136b11dc6444979890e2b1c1b44759960e25e219fc75916760cfa40fc66f199e01b45cb852d0dee2c946ea44eb903e13ac1c342fb956a109c55e42cb838e0bea160c2cb058227f2243c003090e2542351c4fb0d45253e141902c809b38dc78c804d038d24a63368e66910f09dc4944171842a00640b8456f9bfa0bce5ed88870ade3252047c08f020a0bcc7e348f982f2135447c46bf836a1afa4a6c227208123d604782f3169623d23edc179129911ee825847a865b394c3ed402180420cb20c1cb190356060a471cd1d17d600bc7e5894e88ab253c017901c865b0cb422a47f991c61fe24d9c77d067526865028311121d05c60b882dc85d30c1c8564193995a374c6f78d991bca03ec0c9417186620bb40b6817105d245cc7b7499f861e0c524cdc7e120b1096611a8259038d25b628b8d6f0a3635c228bc5170a2a35ca45dc23721cd21867e48ef7040a19d425c47db8b9e0d3a35fc0ef018e08d233bc439133640ba0f4c003075227040f4456f977e01b2294d0c3085a) (ReplayFast.packedGroup 6 0x5b648c84c31229059e3ea8ffc82bb10b4217891b0006223a0adc4110755036642e8ee2806700cc06c8f72828b3abc70c412b8d720a9c5c3410985021dd206ac00b047d013e02780d481df3094655817d18b103962d68664818f4214487407f854a23d40d340778636267c4d0831480b314b40e5404d8c9601163558f8c801708dc03b800b046a06d400280c701de039402c82d700fe000c07e885f0d56085400c803d027a2bec01385091bb60d3c29183a507123c1c1bc80450e5a059c45d893707a60a1c1458111057a025c2a3845b021204ac02683ad05f6051435883210305051649a83211a4d013606b804c8257080c51e8d5a824f210469340e5846a085400c807f001606d40ae81270a460392093c00300fe08d40da800b000a085400c80c701de05740e48589025a04ac7e883a50a6e20bc0fa80110ab619e458986ab200a3f22084ca9315ea049c57f40e5928607243d7407f80ee01fa05fc2150032301406585f0816f0acc30b8f6280ff002c002800b036a000c1d583a90d7e00fc583807f05b60b5c4e080b7027a0a2c08e828704fa2bec873816906e2009c348834300960e241c586d5046a02fc11181fb130e38cc21982b4817f05a419688d7017e082c10183b6817f27644918992816f002c1d5803f075206d47e8815d1eb63b9c0958827046a07a487180871bd501fe35f807f02d2002c1d58b07007e0ea40da823501ca107c5798fd103da21fc389853b136d01fe00583ab0d7e00fc0da823501ca2bcc0ae8ee7025a01fa056cd2107b234aa055c65f12fe17f203fc21500320b74198833b00fe1dac30486cf06ea17fc40482cb0c9207e4877407f8676096430485fe80db111425d400b80ee002a032c6b50336077c421401191ba1dba005c00b027e1afc0088ff101ca06d440a89af158e368c2628343071e01940ba8f8a80cb41141fe40638a2a16b43f28b1a8017129c25586bf002206fc032806322221e040da815b025604a471b8ff101ca01b40058297051e0c4c2e382631ece004435f808709d5002e03686bf0022021c0df8065109a00fc03191110f0206d40ad81291e3238dc7f880e50006002c1d386ab200a3e3444a873709761332036c6bf0022021c17781bf00ca213401f81b51c6e018c4928ff100060e9c03686ab1bb645f423f87890d7101b60da806500221afc04381bf109a00fc03183a722223c647f880e500060cec355900502e1019600886bf010e249403180e51fe224bc0568065028a000c3238ac7074e376c23f817502da13aa032c6bf0022021c49280e51fe224bc0a282bd00c644740df849900062c1c01f839b016e0dc403f8647158e05cc013816d00da42b484e893f00c901fe15e8087124a44747f881e7037e039404b81b500060c147948f5f16da0bbc1448b03043e140c285868b158e3f7480286bb00da427403f8825011f11dc22e8c8a80ff2aec1088a3c80db0d6403f4063894e0e3c35f8011010e24947f881bf01ca12640da80631c6e056c78c9111025606142558395042a087c66e806d011e02ac83a900510c20e1a055c1b50006035c005883b01563c14894895a81570424226856e811f3bdc1028e57017d01b666e81b502b604a471b892500060bbc036808f177a38f4102850b0875023e04786d5086d023e34485eb10c901b60da8e370006035c19d800b207220ec481806d128a1adc2d68c0e80db1a241f440638d7e0044043892501ca3fc449780ad223205141c781b5072a07340318e59046a023c0c980ab039e140c036847e83270c4c14a40ab836a39640018ff1052a064c36a81eb22ce186c055886483270a540df90810be60ff41c18ed280c706d40728087124a073488c8ff111ea0b7415d8fc5046a184c10a9005039e0f4c7c080210bf2018c41f8192839f021c82e9063135a2eec2ad41cd9fe2021c1768b6d16063bdc281850b1cae418c802801d05da3bdc5458176830b3fc404387ad15e2140c0fe40ad9fe2190c32a8ded01570be42c8401189560042026cd5f1a6621545f94011802202b4026813f0d7e00f40da88bb036a1afc0728011009a05440c28395027e02ac0e6857d2212103c56341cd802201340da86bf01ca0e6c0a881850156000c89c9109008a0f4c05180d703b62fa43f98d0c830b08dc02c40a3a21a3af2026c0a30d7e004425580ad009a05a414b827722221a444b4404d836a056c09781291ff638dc07280030d5644e4802804d0876444419b8fc912b505c6730838681471afc00880e50932051432b84a707360e5411b892f014602b600186ab0a423e342fa8bd9090d028e11a8fb7015a06d4072823700061aac8028ddb01460b5c14a810510d6416c348858107fa153c4ce81850c65028e0da80e5046e401411a8fb7057a000c348858112e200844ce866f0146259441f87bd0645028e06b8d2b014615fc47140ad836a039411b80030d56401489c82351f6e05c413282d704f60a2405681c317b23c94879804520ba144c18280031bb60af42a380d70b021a942568a9f0cf607340e781d108aa079438d874f1dd20bea0e8c5131c8a34d467d85e50f1e1ab20e7c00301ae2dec49686991a66046422a8791157107361d68838815b121c4bc8a9f015a0e1a0b8c23501ca05c419880ad00db05d41c34065947a0bec5078309084e2a92008c6bf0022019411b83a7094e)) (q (ReplayFast.packedGroup 6 0xb044c482bf1309149e4c189f1053a0b1412b89ec865f0cbc2e145139afe0cea284d1071cf10d3e2908423069d02c607480b08a071484325856286c3260434483608a03259411383f483f706bc0fd44fd835e4382277c39507360cfc1d0805c89d712dc0c34445804e111471c44e7912e10a44b144e5904222ba022c0450b66011426cc6d104cd04ae173812a8993108c2fd41818f960604053432389920c8c268c4691925083660f820d18f513360be8bce8357029c0d581a9115d13261918c9308ba3302262c4c51a2513062608c2c898b211466b44c1987a077c61344bb987a43346944237846e3a42108c237042112e611b8e96896f08dc70541b5846e06d2045c2370115061611b818483ef08dc0fb40c7846e031a224c237089104ae11b812a80ff08dc03f44b5846e211a256c23711e9030e11b80c2894b08dc4a64493846e22a2246c237109d03ae11b80ea87c708dc1f143d5846e0f520a1c237028506fe11b81be890f08dc86d419f846e067a1e7c237079d041611b810488f708dc79442b9846e0ae218bc237062d055611b815488cf08dc3244455846e42fa220c2371ce9012e11b804a887b08dc36f443b846e18ea21bc237125d10ce11b8b40885b08dc473442b846e2bea213c2371665108e11b85c0883b08dc579441b846e2cc2209c23715d1104611b8b2c881f08dc5944107846e041a205c2370fbd0fd611b8b1287d708dc56943e9846e29ba07ec23701f90f7e11b86b8834f08dc0d343cb844e411a1dac2850ee90eb641884c909aa136c57e432f88ea0cba1c5c80903910e1601c877484af183c16c887101a9087610e825687071b6c4d442b5846e0ad21bdc6a71b650dd6143824106ea052416e8f5f18bd0dd611b8287018e03521b0c2371d3a1a1c4c043598016231a1aac23701160c5a1a6c3830c450d1e236846f1925003e1fa817d001d0d164a7833686873edc11a42179f6e44f410b433f8b363edc44640b387f602ca133c23704cd0cbe2398c92813b148c1bb409b813a026c053432d8f86420a13cc1bd0ffa167413c84608657033420e42e3a09a3192169c471005a0b8a054c5ad0e0202a20f0c1e105a50c8e235847708be388a190c00b1cbd0c6e727872f0b7a07ca18acc89005a2fca127c505049e0762189d00d0a95090e294800304850b8e07985bd05c5082e10583d91ab90c3e08682a30ba223ba105ce0d07b2354a012c025041506c611b81b0839708dc0e542fd8a3a0f7a00fc01f05f90c3611b8bb283fb1abc0fe405380a61232115c0530455032e2d080ca836706cc005889086172f3485643098a2a0d520dfc1bf0981094e0b482528333066419d41438c960f5206bc0d7028506360b4818c85fb004c1c242fb846e45920cfc521033d0be6005889e85ef0d3c1df82c883ab1a3405388b7113d023e0478c9308be359a019c0a703aa265a018c6d310ad003e018836b0ec21c34019800f022d0bce1cd800485973dfc73b42b78a561d9436e837b093e152a15ac63f16260012159c4070b190aae431805c82d705ac05342a5814e13642d4419d833a0adc85442a1847e08d42ce823082ff44a4183411b81e605fc23a803502363b6c1b742638ac2035212cd0af22260352121c573085e108c4594241844208d2117c4ab1645085e20d822f0839084e13b892a84230764282893084170d3c40480ca83fb1a7c153825a83f71b1c1688b7c83ef3bbc85787ba83eb002c05a41ed8da63d4a0f4c8e1078e0b4445241e5831e3d520edc023002a07dc5d641d18e7a08e20e7c2d71e1d072e0a581ca839b002c07641cb80161f220e4c00b0471039606d80e4836b00dc5d387fb01062cc20d8c149027a45920c9c69f1025061635c863b1f261d2a0c1cf930bf61d2c2e2849282db1a7c8a840d982d203620aec50309fa3e4c72e4125975a08e204dc09b144903be07780a681bf3a2c7e48fae818f000c40e86410a02129419940b99382156a053c9150016223c053815d0862246a053c0b90932128424d891d122e07548a2860d014e203c367866715ba293c35c89091d16242c1a2890f121a0c6c1988241170502e648780b91216002c44781b101be247c1e587a90ea61e9c47840b98016223c0d880df123e0f2c3d48753024a247430780b9018d0496487800b111e06c406f891f07961ea43a98be111e1037e487812511e205e416880df12390496478890b121e0b140bc40df814e41c4336816c8173243c005888f123e0084405824b1219029e357880f0172246c2cb8599014e2474255882b122a0d840ea40a7824a002c3608913014e223a05cc5ab01720494489800b111e10ac053c0bd0362061405380de8173246c05c8183122902e648e86a90d421abc407800b0956198432c82bd05b6245445a849b0986075448b868f123218242f6905f1e620cc440480b91e79060e005888f0a8e163c35781b108621f4424d8467122e417c1c88d32824b166c2d38e810305029e0c981b1030a3a3405e86c50b1e3e7c3bd879f0ef2104c1bc80491f3e1e843c9807d00561abc408880d20be245c48a860309a2029c09286fa8327128448a4185817a163c35787030e0a1de43d184131f3e0de424f905f122d060e005888e82bb000c360859b02ba244440789150986075448c84ed1f4905c624c8f910a8e155c1ca83a10c6a2e3415e8ea300b9) (ReplayFast.packedGroup 6 0x7741cf803b029a0a5429280d5040a073c1e58c6503d5081611a814d052a16746328ff90bea29fc37e90dd04a610f410241ff873a349c69183930076002c0ee82d700e207fc87c8163046a3edc06b421380e205a464e8251099e08da108c07102a6074c112823708a208420ffc1690cfa043421e802683bb0534640814107260e741cf81dd0a4a18dc2fc8a75158607fc30c87c513b2347c67c8d2508b210fc23e83f90a922bd4667806b18c907fe0ee852507260e740a08a750272349a0eec14d073a0e7c30a892b11be138c2f4401b83ba0e4c1ce839f1f3600a44388fa9003614942fd85f90b8e319413c81fe803736844958203003507761ce839f03ba42bc2418f9a83bb0e7c1ce83930016077469180c103a207fe06080291f5207fa0eec03b073e0e741c981dd0a4a01c41e5824f0bea31947cd41df80161d146f1887c83bb01c40b48da10cbe0a5c02c8195096e0cac51a89951bb203040c882028103368432f821280b304740808d86801b1cbc71f829b03be0204006805880870a0c2e380430bf901a60158068800f0774315829b05aa1cfc3a1872f0dea001c89f445180e201d464e444382a20ea218fc31f0ecd11061c98fb703910396015851501c910ee25e83ac841b083464843eb88e232e21e7c8bf11790ef61ef82eb085902b60568b3d10450eee452906b0e690ec659d8b368747002c1cd839f007e397c8278b77000a020c16b90f3054102ce01f80b2871719fc6ef40ed81da397c5d643819a0234cc6b0866919110de620083dd01290d4e1cf82f284bf0e4c12f42b7856e1dc218fc5670ee639c41d884c70b0509862538edc82630b9c23f913b0a1609845e080170262110472f42ad8c7a149c2f385ed10110aae002839b00b9097e1c78004812b097c15682ab012a25640018893128e0c7c0bc842912aa3d0c3a6879320fe08d45c68379090211744ab42ab812a0aac4ac425f812a25641568353055a187447d873112ba0c7c04a89590c061b0c3f487a50016097c4494353893a255a18fc947063e0ab606a82ad12aa143c4af42ad8006224c214894712be23ec255809512b20ab41558178855b0af416287270c1e24ca155c49b12ad097e24f86c8812b251c12f84a7128e0d4c4af82ab1fd2158404a82ac86a7251c18f861d0702129c7d486012122002c44981af0d8e0d4c3a687e30c3a129c31a854707020ea212fc8fb04be0af4168895f102e0aaa12fc00b112606bc02f812f04be255474a8fa30d9a257c30083530e9a1f8c1c5843109c6257431a854700510e2e8488178855b129c40d81611eb63b9c15e8947071605e44ab857b070e11a423584a10cda39842218c9312be0ab4233438b894e002c449812f08523cdc4aa438192be1b1c0058893035e0d4c3a887a5070225548488630863f0b4447d42ab92ba44b41bc84a90016224c09782ab1d2a2552155c6cb017a177c2d787ed0efe151c3a9908906a20af4342854d12c1097e0d780bd08520384746910b0d2e1c0c4af87791f0644b212ec0bd09f909560c58de8847721b4250849b15bd0706041841a820f041c22841ab863e37c20d1c003103a0ef20c2c4d90bf105760438fb481df009411a40df8de63e04368816910a20f7a05cc86f01dd010e005823f046a037c141833104aa40e4021859d0a4e0abc03a8bac8087171c1418043030a02e47c683aa81bf0a0c0e08689017205740c285c717822d241e782830b8e097c01180df1e920ff41c340b98bda1a1c2e381c101720fac31c8411071502e62f685c70382002c29b85c705061a2402181850016068c12f801d01be0aac29383a322ae3a7c20380b90475068e2f680430d121a1c2e381c1149e068c490418580160972021c00b05060cc412e82ab080e20cc17381ab030a01d402181510d6a029c26a8a24830b061412e82ab0506101c41983ba8357097415584071066061414181ab0777095c35941ab84ba0aac0c285c705062f0434485d504ae0b9c203883309320c1407c83bb0d6a06ac50a8a2d04861d7c10385471d3d0eee12a84cf086d061600583bb03090f3e22082aa830b171c1418bc10556097c0118e8b04ba0f3c49d8feb05ce037c3448687038214fc0c29127087514fe29f856d8b3a08d229fc5c705062f04155825f00463a2c12e83cf12763fac17380df087710ec3e990ce887716a405343cf8b8e0a0c12f802301be1a2434381c10ada08ec20f8fb721d6169c1e7843b0a7d15b62cd912703090eee12e82ab080d0afe2e382830bf5097615582830b8e070429282bf04c209748218017004617ec721856d08050afe29285c70506070415f87fd0a4a120c2fd42bf8b8e0a0c5e0856f021a398400e8023002e0b9c29286890d0e07042b885270bf60afc0c28e430e9618342bc83bb22a63e6c1d445718b8e14940e089208adf171c141825f0a4a1a2434381c10ade1ff42db8a4f04cd15be2e38525038224842e3828304be149434486870382293c0ae87aa855708fc2b780ed16ee1a2434388490b8e0a0c12f82e7038214842d9841109260abc3f08b07055515be2e3828301da09822b6c6890d0e293c42987dc8ab714ec11c454b800620743fe45459c86005c812453b842a00644044537901225aa20ac0d50ac21052294c13d027604fc00245278d121a1c1ef42c18076390a15fc3eb04cd0a7614e852704ae)))) (q (q (q (ReplayFast.packedGroup 6 0xe840a881571cb2098208dc81d047e2144208404d801601341cd80b510650136005811b009a0e542ea82b7093213bc1e381b30409046e08d804d072a002c15b411b8b66155c41a85b5069e06b4144852102e203e67c0840a809b192c1d083950a42013407c81691abe050c28e811b062a0dac3b0875b0dee39c4162909f0a722f640af85ab0aca161c1008218858b2fcc6a089fb1911080628e836b0ec21bdc3ab8e3f135e427c66b81ab17e6350422990828237050c6af80f902d2013432583a1072a1484375811b0396219a08dc51d0a422fcc08d87cf0a722f643ad815f0b5608020a1c39b1a6503e66af804d0c960e841ca839b0a42050c5ec89af00060c1424c80b501f1050e15f8d330a3a046e84f8bf31a82335c68087cf0a620a6c87e8756809b357c6898835028605441b0839b1a66013428e826504fe3224691811b1a01050e1cd85ab0b6616d42ab834f0aca050c69941ad8c963e4a0a1c51d02a20e8418a836b0eb639c40d6867b02850b0e144852706690ae62498e8a84cf05240614251860e006a0ddc1bb1a0106be1a3896e834b327418041718c9e0ae20afc5b504a104a6216871d00460bbc150409b955e15ec005823f02e22a340948adb001623440d7815f0a5e1d44383874d0fc6026c0d2823b04af43ac11a41a58b3645dc172417182522b6c00588d1035e057c29787510f4a1d343f186c7138e095c56c81a50932129c7cf8ad503fe180c2cd817118c9069656d800b11a206bc29787510e0e026c3688adb11a206bc297874d0fc621e485a8ad5034a1754276868a84af2b6c40388051596126485a823a8253002c12b89c702523d0c3a887070016234404dcacb01363e2212bc50f047d04a616282571519043e094810e84b316cc133425398ca08fa0edca19147e0b444c741c785e6048a025c04b08320e320c7c2c30fc245f20afc9c705a22b6a081c9d105a22baa06bc8e911960b4445340c184fa1dd205fc4b91f6901de00580d702c5015e250849b12ed0026255800500ea00242b084ab1f360012004c4ab000a095c47f8071017e207477790af0cbe108c5d682310046065c4a981e51f6a2dac181805720c201dc004823e80ef12ac77780051f1e3e6a02bc25704a60ce421c805700ee030205fcec703ed002603884ab00ea095c2b0881710e216740fb860b0a1e0e3405f8009031e051c11881030bde3dea004c511062e057c8978197044200240e340bf817e032c0ed8259067102de05b8fd2815f051c09d8039001610ac057442f8cbe06aa1d7c64b03d6140a1bfc4a708990d361d7889686630d3439c42f1844e0dfc4d781c7066208fc17885b5018e129416e437f85460dfc2808ef888430a8c1bf850087ef2dbc68943e7883e07221efc03f010e2e9c18141b1801606c21bdc33106f60cea1c5c38b1bc10f2647681aa827309bc09c437b9e42198a186c93909ee1b8a129c6cf04a50036135800c8347166c0d142f78d3a0dea09bc13707ed078601781e08317149431b401f832e062a00ec01d003d073e00181ce85e7002c40e42eb8e560bda0bfc30502fd05c61cd817082df197c4ba402d805a1c52036c16f00d90abe2178868851f31a41e440b7825a02da0c5c18b095909c619d833705d60a4a12dc25b055e0ef2134c293114217746498d0904d209c212fc1bd0a0a076428585c722bd093e2fc824f0be906ae0d5890483cf114477041ab89aa27720bcc30d02f206ac1c1800483570c3412f828f073e0e740148fa90476356a0bcc1e7061a0a3c4e689c7094205e42db839f05e505e634f86d1137637c40d5878302f2092c4d442f383ce0bcc2db43838736078a0f3c1e7061a097c14785b3222e149447689cd098a01ac0f141e78b3a166c1868003051e12640fa839b073a078c4e688a3133227147cf879f0e523a4c0f390cf13150c3612f8343061a0e6c147839d03ea000c45281e919ba08d410f86b504850d9e049911e861b097c186434987061aca186c00306a60b561d484cb07260a3c16a802920be08ec147803b072600a440e8d150b620f2c0f489a90d663f042e542d58fa60e4c1a442b786921f4a147c353051e0e7401d8fa6851f12ac32f8f4102c109e61c98004810f021c82742198432357a074c0e901690966367868704a717b442c41238aae048a128c5b3069d08464018d32815713ec282860b0155081e010833b0035081600185470ac207a410388e0828b0f9c0a241a79ea20d9a048cfcf0122069a0cfc3df1dde067c32e41ff91b21b820eec4ab1055073e2ce859b1ee902b60be80a681030a8c108401b801602b41b88081061a0e741cf81cf015a149432f8da106e20e4c005801b0872219c10b88e08037073c00d41d18f0210e2056c1d1185e02047128d2b03fe07741c9800b1e36145468f8d23167a02b42d682b683a3348c04b81ff03ba073c1c9839d00160e7c00d84390f96085c31681d100521c9c10289d5085222aa102c9af018107460e88e55018107fe1cf8d2883bf115c21f41dd873a349a040c39f073a0e4c0e7808103fe149410281df1e8a07720efc03b073e073c0ff839d010209441c98c811a4614941028f8103be14941028e4302d218dc1479077089a19b41e0869481030a5c04042518a4a086c102c4b10bf107fe1cf81cf073a09620eec1e50841073e0e780d5073e1e320e7c07103fe) (ReplayFast.packedGroup 6 0x357c680885b1ac2187c0b340f1873a356c644846b00a20e746ad839f00160e4c0c8821f0796094c0048650800301441c9839d0322356c1cf8d5d1a8214ac6448d2301e2344c31680f31ab211f422c8ef30f2e1e6c36c870d00020d02079c7551ab635740b7817715521b3c0fb40f180a20e4c01d839d03220e7c6ae8d410a560d5c0408153046e357c68081730a2a15a407982e10c4a164c2dc81071ab102866998235005a01fc1cf83931a8232242628cd702b2356c05080f11a02178c6ac80f505b60a5429285c51ff214ec63280d481eb0e7c2628d5d072635040ac8d5b19ae34042f18d5902ee07b406a40f182b2356c1c9807f073e350464480f1072635040ac8d5b191204cc07a861d05b23a2c6ac833d08b2138207acd5d030a05dc49585250b8e35642a4853b0bee11f46328a7881e300ec16b827f1ac20fac6ac82131fe9028669983931a82322401d81530142340413d80f0814334cc1cf8d5d072635046af85150a5632242f18d5902e203542d581ed05ba0a246b0862706263ff203fc39f07263504644803b042a006413280a1098a335c0ac8d5b00fe054c0788d011e1a178c0c58d5881e303c46ac810d1c8e3a2c28384b481e30fac19e847d08b235843b48525057e1e6430e84a280ff0284644803b072617a413685250b8e14ec6a08cd704ca054c07885071b0201fc5d640f19a46357c10a80f1021a04146ac8221067a116467682190eda15a438687231c9607bc18881168143322410a80190142348c13682730102344a050c2150032028435e80811e19028629280610086220a03cc4b9163d018610a80190796089402882371e16114416140498a26009a016cd3303b608d46998061005a3564024807919120c5406a859d0b6a031c0dc82b91c8d01e603080451ac2322403c8471025501e60168d590092348c50585cd043e2fcc030802d1ab201246af80451ac2348c34085e90a36148c10a801903f201e40cf87eb0cae356a03cc10d05ea07f420880d480930184644831507460124433816a809309ec68080f3037601141d18c3704ca357c6b0851b17e608541c88d4106ae01240af8ced135e335c29880790e121fbc095402d80c201146b08bf31abe322418a8215086a0d6c07a8465022a0e446a08049014200b413d83a30376340461b815f19da26bc66b83f9025502866b081ad1a4500b65f980451ac200b405081b8805b357c28d861d005906e668080451ac20b7414c87f502570e6c6ad40a1808a02846b0411580c201146b08c8904ca3c342f480a18842335c1cd83911ab60fac6a0406197e60c5410a909d043e089c676811500c206e46ac80a1001604aa0dcc265042a00643888f0d04da062e55482ad031502860fa83d307f61b9c6a6406199da06e46af8c89186e433c11e81f100f61c8437f82231ab20d6c07a86e500c232c4050422384ca1c44786826d0a8a2aa40c5860d0a4d045684e821f19da06e46af8c89062a0854005812b044630dc0f8807b0e4209446ac811501e60c3c68041159dbe32c408a42519dbe2fcc1ad80f50dca01240008d4108b209361c78d5a847b30dc0f887210dfe0f4c0be8fe6844733b46af8d5d0a2a02d41e983fb1a9a1f3472787bf09f239ea095c227043e0864867803f047e2e9c86e8c6521d904a6207827b05ce04a4095407981e616f403c86d6842f000c1d182f0840b0114867821907460dea100c1e3008a35820edc38302c106ce2d985b5077906b6644851b062a22646ac419f99120b4c68040b7816e13120c2cd610bd23f8a0bbc92b0316189c6b041719a660a6416c82d7159e062c6b0416985fe048a0afc07b1f3a07c206bc097219e219c5f980d5046a05340ac8241000608dc1768b6d1dee107c0af8849073e03e437c878501ae026a0afc6d1066d050e1f783ed18a1048e19a8250823740a45b387b3084a440a081c37d185903be005881d01a60d544dc40df9f0e113414840d792de06bc6fc8471196501b606b842902050116005811b00da011406f823e808b03bc022811a80db01b4146811b0d121a1c20980ef04b224f208dc0ef0016207408d40ef81f201342ac85610c8a18e400582390012088c0cf406d84c6013407c816100ea0e641cf807100162074290811b0246050c06a85b50b66155c4288423069e0614784841101de009c72f824d0f0a45f40368386828703e4026816100e20e7c1cc81230016079429081430a6608c411e414381f201340b08071073e0e6409181e50b6626aa091c04d0016207408d80f902c2148429c8bd913ca064412f833f02be1cec16481230286101c1e18b1e828702d435a81e9219d048e1018d151ab6076c0f484e505d605da07cc0f901a9015e02b86b081f303e4005881d028503e60b485eb0016207414480f9024505a63268557001620747c9815e8287193408dc52103d629fc0af8562809b01341cd83fd0736046c005881d028617142bb8123047d050e1ca839b023601341fe8407042e3b4a08dc00b0286140c1d785350235050e1d0800b103a013432584990a8e155c2d985b502be06141ea8423081619ac89085790c020f0c0a1805d00a6129c13083e30b3e05a4781817082ef13540bb84c312f505de16890ba82e3414455d834d03f6137a081c103156905a6166811d02ed050e32585b30b6a0f54005881d0aae057c2058423030a)) (q (ReplayFast.packedGroup 6 0x27c1b687571c9e020204fcc37001e011423985ab1c4230641948d8e813b003c24c804b004a087c15582bd013d012e012800f0b6a01142ce8003219e219c6b0821f04420aac1ba81291a66012664484dd1a01009600785b50aba155c022859d0006207461b805f00960274867886701ae087c1108d1300e201d41b4841b00920e042078024813b003c0228165042234cc1cc883306d61d6c73887571c9e3edc10a8c37010234cc2d58d5f05fa0acc6a640819abe07c4676404b811606ac36288330116003c0d583991f6e0e8402f804502ca08446998215000630dc1b587571c7e012c86780d71ac2087c689862b1b062d6c702404b9ac2263444f89891ab618ac070400f8116020415e8c370096017c06b809d1ba234cc0a681591912356c237800e8103344c2ce8c650052022c040829d00de092c206821d1a450206025808b219e3574040821f035618b46ad85ab072e0e743ca8b0b1a66084428c404b8b3a319402581e307ad012e2ce8c650116085415e80a1043e42740d5804b013a219c6ae80a70c4e1ba46b040a790ce06ac15e871910721ba42eb8d608097427415e8c371a660eac24c86ef1aba012c2028cd681430af404590cf013a0eac24c809f9066101c28f409d86ca00040d580c50ddd022e2b081ec810330dc86789af098a105c06b407f98ca1ba203ec47914a5007e06989b9003e317a03dc2650d7a0fdc47b810104b501a68838b4280cf00142a1840d1e1d01864e88429114d016e182830705ee0bfa02cce291dcd014e0ac832e808f176c04d4043889e4212018c629035500b623584d0804718ac0d5400d800e372a004c2191e36219a003cd330002001c0068009029a05441d485430059002600481cb000234cc0038009071e008c08e813f0296129c005804100622ea486780f6806306f41958031219e087c115847a8063100c1bb857b054a13fc494402380821dd40a58121083a008c01886070a82014a018c14b00821074714822503a500266998001000e00246ad402780a2016c1d4400d82560026004861d09320034013828d1f0a01cc45640279e62010424c802700e6048438580ff072223b402983e8804f187424c81bd00820a1c47685230722027487c86051f52142c78a83bf135e063a006c29f001312640208009001a0a1c0398149024238a406181ab004e0b6487983a8804f150c8b08eb31d45003600481ab09320034292828d1e8201cc02283a9037a10248a28d7b0662182474c400d8932197c878916b05690026028814d093200241cf81ab0cbe07dc0a3852500861a7c06180ab033900260a6828d073e10ba003c0011a66002466b800d0932001c01382870061009e0138073008e189c6ac8d5f08ae16ec5c987b90f6215aa025c0d717a9011e0068d608063197c1e44027800e3572006c0070932009c00683a8804f0a3429287d900e6009c0a68d12801b0104003828d0a4a1f6403980270932344c0058149103a0032013c499057a335c6808d590536154c13c8d40803314546af400d824238a4061802301fe00348a28031047d003637486a30bf6060c344804b0845002669980010012335c6ad800d000e0e741c78d131ac235745f98525051a2e443ec852d1ab234042df80fb05363ecc38b873304920b7c6a08357008e06dc00c8c3700d201ec03e8ced1dee353200cc1cd1c550026004800d82a2356a004cd330082042469980010012340468980071aba09ac314892b0e3e335c1359134801334cc000800704ca344c6ae8cd71a0218a4006829b1c91001e1cd800904ca0a1c14682810746356c1cf801917e6344c66b80071a0100661cf8dbf183236146848e4105360e44703832d1d0500261a980090c820182004c00b00e6148c40e806100ce01fa000cd330002002400c8523004e0a1c0398059069601843208067001601fe03f828700c20fd4891885d066901fe07c86a90b66174c2ad40678c82194c1438101001606cc1de823904520a1c1f482d920cd018614380f90a4601040058061020207f403381b30a660492030c2870fae204a02cc019001214e4016c2870082014c0a4841c804f0004699802700e600641cd80091ab603e4020802d02da3bb43ba80d9027100b601380211a45009e00c839b001203e413e82db1ab6348c348809f22520eb200cc019029a002200cc009213a006454784428033002484e82250032348c14382668033002484e80191d62110a00cc009213a0c14013834b008200641458f4102a201cc1d4848f151e075c02d85431d660c9c0a480fc804f06c443340199aba3584182826f213a145c6af8d0110b61a044d78ced0ad20c6c3df87d50b0a15242f0400986a60d2c02081e3098a0e4c028800b029e051c0c8802d0036006401383b5016e38d4112821f08360c5c04284b7041200241018246804f01440a3813b029e002c1e581c300be197c47680590b96009c045842b041228d405388b903523a3438187291da227ac112841b03ce2842016c35303c613140a3814f005a065c029822508aa150405b8b21070900b61a981e300821314028814707260d2c20d80fd02e6162c0f184c5029e01440c88147051a0a0447684331ab635646a08d0103be358200cc0df00e5000611a8215003234cc0168393073e32246a08d5d06ae14ac03f80a1043e0894676839d1ab60004078808100c2) (ReplayFast.packedGroup 6 0x2062036c00b00d905ae00582f082cf002c134416580160b52043c00b010d058e00584e482bf0bcc228415d80160eea076c00b01d9053e17984ea8297002c4c8413f85e6111209dc00b1f2d04e600584e682670bcc1a24131801607a2095c2f3193904a600582a0824b002c827412185e60652027c00b009d045e1798e5c822b002c0ff41138016252a088c00b11a5042600588a0820f002c44e41058016155207dc2f31fa903de1798e3881eb002c46c40f380162332078c2f30c09033617980cc81d70bcc07540e5801618ba070c00b0631037e179818881bb002c1e740d98016238206bc00b1149033e0058b76818f002c44540c580162322061c2f30f5502fe0058734817b0bcc1b440b785e6396a05ac2f31b2502ce1798fdc815b002c47540ab85e617c2053c2f3030d028e179835c81430bcc338409f85e605ca04ec2f31095025e00588c08103002c46d407f8016058a03dc00b118901be00588c280d3002c46a404b85124042024d0b707e2421a021c0450051000e001881d09d900c63688003103a13b473f8235008a3d4a017c5ad045900ae0678d268047348c01184e31a4d008e00d8beb004630bc0fa8d2307a60fec695838f073634a42d685151a42347c59e831f0f69008e6958d23073634a404b801b17d603946678023190200ac6908ba9005d00ae1cd8d291a46006c5f585ad012e21d4116802a8047008c015c38f1a3d008e04b839b1a52348c00d8beb0b5a145443a802b00462d9a017c43901590096089809a804705440e24019903a00dc72f81a4801f155426984b280130f4c001859b00d23ad41c986f0800f1b4473e4001800e3574012800f0006011400c80090bd2008c1b283a300021a4401889a48047003c00180190012009402285ab1a66357c04f8c888033009400c807f003200940d88235008a000c18a8d611912008c10b85391a66028c23c8b77016a07643a083d305320dbc3ab872f16723402011c023003208d401785b3046200940d88d3307363d6a011c0190b6601142da8003103a008c13d80c705ba0a9c249841110a20cca017c019004a16d42d980450006090409480871a66008e00c8025036201246b04019800e357400c802f1a260aac0228d610742356c2b080228033003c001804b003201142d985b50a7226bc6b0807b228601bc10280811a6500be0078019008a16cc2da804300f614e401790cf1ac20004001914300de02067898d5f0b560c32037c1cb05f6051c0024043801e00bc867800106ca000c02e8037174e010c0e087fa808700bc00c800106ca01741d0800303ca0a82017c00106ca000c4d7805d02ba0092007c019008a000c40e855f001e0c14040805f00de00642b08a4914420274021400f801e0004040802f00be01bc00c80450b561a442b08a49013a08046af88f70619027615e8a4109421c3a040c025000602d4007800106ca000c1fe80891f6a2fca037c019008a357c33f8d6080631a0c1c5400f806234cc0018019113e08d44c4800f0d9a025c05983a3083e0a7412e898c806300642b080190b6608d40078003113e262404b81ab0d8e00c427e80bd131a441c1b287fb008a01bc0d7898e80df1264377403589de0012018c019131206ac3638235001e025c001889f008a00c406e87050e9e0d441828f17076100c600c806f053a0af411a800f008a000c40e805f000a072c2af877c8033001c6ae400d903a2ddc7ea4007804a001c01a8c89000606d2003c547006a3224006800706ca072c1d5400d8a8e00d464481b103c600c400683d301023d04699400d8a8e00d464481b103c600c45f98d5f0032000c2d5809d0142003478d8218801b13c42c3800d09e63bd2050c5470b561f0436e85510c3a086c2fc409d8062348c01a8c891abe00642d58265050a340404e8ced043215a47ec87bf0f82393c39786dd09ea07ca04ec0031e3500c62a38035191206c468980291ac2196c018407f800602fa01ac547014234cc01a807f1ab20064014800310921b443698d1308c609cc4d3840d1a4500d60508d3308ea00d400c836d0eb639c46af83f3013a000c05380bf17e5029e6af8547003216ac0f08cd70ada319411a821f19da3f647d6821880ff15b42a380a11a6611d46af83f30052000c889807f1a26026c1fe80a707560dfc7b184e8814f02247da407f8a8e028469980351abe0fcc23a801906da1d6c738809d014e372c889807e814f151c6af8019000616ac2c183090ace15a46a68ced01122ea47da909c8143151c04e8525014217142a5912a8143357c00180b31a9a0f842b383650002027400c85ab1ab2117c05085830cf6372c05387b32052428c6a08cd7071e1ffa053c4af0ec61e2c7ff905519da3404141903a81431efc3e0878b0dba13d41ff409d9abe006400185ab1ac2027c69980b3013a353204fcd61022200d449c830d0ad209942f48f0d026233b204ec67f0ace0f8449c85831a6600043e086dd205215446a08627049902061f98d5e809726bc8674025846a003e007802501160d9400081ab073630dc0258d5b13b203140078025072216d47db855d0aae167486781bf0805012e1b2800100060752012c0250da2003c2ab8003103a01142ae8e5c804b003c022804b004a020452084d7080e026a040cd331ab611b46b04025804a003c0228165042234cc10a8c37013a))) (q (q (ReplayFast.packedGroup 6 0x874044801b07f9007603c800b8016158400180010a8e00c400e80358932129c02e813b00c204e406380ad03f6180c26d8af6803b07d4005801d0aae157400183a5006a3b9c7ad803f0d260ff40b68089150a41144d5403f83ea00741d2800b0aae157400183fd011202dc01f848b082100fe067815a803b002c1d18b07073600fc2ab855d00620eb405980590169003e029836302dd003600180d70001002e006800f05ae00c400190dd003a01f4043827b066e002c06781cd0756418c28284a71e023f241d64087a15a008c764407d800200c4001883d00bb134c26a8106803b00c41eb400f80620084018800d067601f416e829900ba054400785ab19022fac694851701920074667833b02a2259441f80b8803b42b44b28d2d003a137467c407d8956017601a8ee7006243741d5803f06420cec1808307005500d60d8800c801f00c43c685f8801b15d401a803100020034001800e806b033c04380e300b9003601880050396033c0068497006a01f413880970132017487983a6813307d409283c10759025e1c789c100b901f601883370676000c022828321ba002c02e8a9d074d00d619b833b13660114014824a801b033c00281cb00620034001805d0002001401a804521e61df44d9827500fa042201ac035074d003600082350b3a073406781f5000a072c018803f160e03b40d1839b21ba00341b884a700da093c225808e80fb122404b407785da10da028c8810c4e1f1a021c3f10596029201ec043022900ee1058c67187900d62538d7a803f34345f48d19073a344c05e8d15003e00d401e83fb072600ec0668393073e2bbc7d4869f0d4e1abc3fb83ad06e201f4075403b8c3a00ec7d0837100ee04bc7d88071016500f600f8035073e437401883ad07822c7a01ac39f003e02c41c9816507b2344200fc035007a0e4c30e8051073e00d40148fa921ba345401d807106e20a7c02b809900c6093c00f817d075a31fc0a780f68133015c03f839f013100d602883931a2a0e7c065812f15de1fc405f812f0726124424a86110d5e2bbc3f880710146053c2bb81e50069032e30e844100ed02fe05f816507e21302028cd1500a2032c06a40cd8c3a0f9c03b40cb872618741cf80291f520a7c03f80570133130404c820280a3034402883930322187403b40bd97d20354001839f005238ec1c98d1502763ea407040a788ee31fa008c359014e0042046c08d046d029e819800301e5027606a80978002025c214843114ba000c5304043808630c203ec037163e0c8487d405b82660cea029c59505f1010e1068479110100e60298114806b08c40e4401f924e0f6c638401d80463472008c00101a90026253855d0aae205c001800106a6001403a80710732064487c905f15de03c43578043046a03b40658173014e042c086851302ce0a4c02d8181194e0682001c00304ae0022001c59b18ca000c20880451e41002601c859b003a0334004803500524374008816118c63ad42d1838f00ba058478c81d91ec60dfc21d4011813a08d40698437003e0b5c00881750759007e04e8035046a2e341c781570b3616dc01c850f20ae0b740108299003e0a8c19d8c81107e34b467c807d1a3902e64d284d31345007e00f8192813b00d4066800900720eac1d48f5b223e2c1c0148001017210344e08040806b03340048039006a03e404e8f5b1d6a447c1c88145065e153c1dc83ac813b0e541a14009807202f4004839922823ad2004c039017a08d45c683971a2a034c00483930052166c04e850f0172019c2038348817b01d42cd801d02b208d4069823702be02f410e8d26819b0d0c2cd80e5013a03341c98406819b0394287859b0a1203341c9834281cb15ec24c80391eb6166c4d883ac819b20cc11d40a98b6a103a020c3b718760104072409da20e2c7a020c0db17ed00f60a18178807300e4368857b008200e4368809d007a1a742cd801d034603fc08e810105fe0c1c011404180820914203404180721b442bd403d807a0104203857a813b00e4368869d0b36007419d8337023a048408f8281025603341b383028073166c2db802f007202740028399068502761438375046a05ac4dc40398b3616dc017801d0a52027400280390732051c11a833f01dd027612285290b3616dc0228f17005e00740008149046a095c5c6841f01a60e445c280fd0242008424384070552049c04d406982de04140b181710bae295c089402f8736072c203839b039620cc00bc09b09aa025200ac5c90821004e0fa839b002e30f47a081f507360e3c1ce8015002e30fc72180131c4e15ec5e78e6b0cf600bc85b80d500c71b447a981a6805f30cc2d68b1b02361edc0318e710ace13c40e88c34802f05dc00a839b03ea3d041f880170976025200bc3f1002a15ec33d839b0b5a005c06d8069004631941078359013a02a418e806e802f0fc400a839d1e822fac04a817b17ad0056721801703ea3d0400a8c1f187e0fb404d845f1872129c812401582ee0e740fa8f4107e2005406d8bd7099a025200ac3f10af61a247218015071e0e6c0fa8f41005e233c03485ad22920252017c3f1012a05f48a48c87005e32120bbcf4119220fbc0be809482e70bcc483400b80160f7a00cc00b0031003e005800e82e3002c472405b85e6016a006c00b001905be00584b280c3002c030416d85e6) (ReplayFast.packedGroup 6 0xf12007c005001a06641d6400d8012003421c8032801b002c004840306e2000c8228ef70aee024c430912910e63cc48034001846a002c1b980050182001c0a6800d029205441d4813d0012100c014800100062e141d98011001e00240a8886f027a001c0a6802910260aec0908bc70cee04dc4ec40118a862c7409a400d800e08ba002c0070f1a001c86e80290002000c00282bd00da00341ce839304aa0c8c7d4844d05260cec0b4400d87ae001415e8161094e3c6400390dd075a14f425e82d1059e1134149809c800b001c014800d002600541eb8011002e41640068005002a004c1eb8011002e0eb40bf8023135e121200bc00721ba0dfc1518f1908750046096800700521b6c15d83ad00220dfc7e44015801a004c0028003000e0ea46bd90dd005204b477382bb089a10ea009c36500be007c16b8206800b0034002839d07262bba002c4a7000a003425382d706760084015400d801a002c1b9800721ba00a482f8389075a0f0409f400d86ca003402f801f05ba0eb4038800b06e6001c86e80030782027c07b8017046e11341108a9f052900360038001000600241eb800d18fe040c68d817d014e04e2006c0130016002420180070002000c00a90b7104a421c33f8107061605f400680191ded00561d6800b0012100c00a8bbb075a002c0048403000e1434416808f0e8e2a7c043401582ae10dc11284548027001c000800907522704020807f13b2015c85b882501b614f40be862717bd001e0138007001600240e383bf0805001e012800b000600242858007029a0e7c038814100ea054c20080df012208dc00d83d1088e073c054810e800f142c012800b01f20af42b085570aba151c0008003004e0284003802d003a0dcc1c880f1002a16d42d980c3084e0b740b68287032e027c8378013040601a200ac02501f2009c003802d0aba155c0508ee7002a05b2016c5610a8e00040018034804f009407c85570aba0eb43688116804b0d4c00ec00b0012101a00cc24100ed005e0278236802700244d7843880230cd4174400d801216ac85b9087105225b40218bd68017003400e801705ae00bc00480190022002c01880130cee008c04a82b1064a039c5174013803a005c144828700260064016809a801700dc01790dd00e201d400580fb12b50066001801d002e0b6c00c80d900010066006801d002e0b5c0098499005e000401283a913820062012c00900160f7400082c10071005e11a8025002e0cea012c031002e008401140178b3a005c01885250da2105426440178016002401283dd0002005c00180d6802f00bc014801d002e004c24c803b05ba009400c802700c6008420680228077004c24c802f1645009600080170006025401d803d004a004c24c802f0756007459182dd00e6399411d4025804a324a01ec03b002612640178b23008e036201dc96700dd005e00e8013093200bc0a681410006005c1c9800100522c8c24a80d900720abc0884039802600bc00580090076189c6b983f107b231aa00bc003003a00e400040138016002400b83dd002e002c00483e5005e00f4000801305c615ea01ec001008a00f41c7801d02b20c1400b802f001641ac06b80f5018a006425381c306be007415e803f01b204643a487290e9a1f8c363858f0b3a037405d8ed101023efc03d4045807a0e3c00e8159002e00bc00582d700020114230801902b901160178c650af500fe255803d8016005c00483e4806f1b443c3802f806e400401e8037005e00042da85b3003a03e4001811508b6109c0e38f150cea1044245814d074900f601b802f000216d42d9801d01f2000c08a848d08b500de0188003000204541cd8523006e16d42d9801d01f2002c19184270892071c33a8ee7097d00c60058009006100de000801d01f20e7c0018038803b0024005801d02f200c61bc80030002135408a401d8006000400580090f3a423c09880010ac2015401480130cb5002e001800a80330024024400b8016006200dc08d02e5006612180008017006c001801900160004004801d10ee035a00ec019001210e43c386d1153e006400484390f0e1b4486e823321d9006601880030012006c00c843901f22204000856105ba0a1c00e820d0f8e11c408a40318006002400d8019087208d42d985b500160a3c2ae85570142007420884a5054e08c40cb917b1eb5007607c8001001200bc1cd803c8033002c00c801b8006163200cc003000a0024017804d00020d4c01e400b80020024001858d001615841cf83a1008a1f1c44080190d6a18ac06c4019800600040a6803880170024001858d087200040cd800b02a608d40a081590f0e022c5c286d101b20f3402580508017000c00080090d6a035c032806b222604c2004c00b006e00c400180090da6022c2b085b7005216642cb807103ba21c40a580ab046e054c0a0815f01be22ec09183fc8013002400580190002155c2ae83a1003a000c01b80310b6601142da83210036095413b8297031a027408483070912342a00dc0af0015002600c801d0062002c0048557006e16cc02285b5163e0c8404280af04e226cc4a483368033002c00e8019000600c4000802921ba2c7c041808502aa02bc0448037064201c402f833b066e04a4206830300ce06442ec828306ca007c662832300d9006600580710062437400c80e9163e)) (q (ReplayFast.packedGroup 1 0x3fe46ee800b0002001c0f685f903d60dc400686e9051a016c19b815f1e3100060008005001600242018235001a0cec08e8bc7001e15dc0498b6d02e6) (ReplayFast.packedGroup 0 0x6a8007058e002c0048407046a0004005800908060dc4003800303da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27401 : (runProg 6 (evenMask 217) (s27401,get4 s27401 0) p27401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h18 h46 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),(R (R Z5345 u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6808,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3018,(R Z7761 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z218,Z4630,Z218,Z218⟩,⟨Z1320,(R Z5591 u106 106),Z1320,Z1320⟩,⟨(R Z2210 u47 47),(R (R Z7042 u18 18) u82 82),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3195⟩,⟨⟨(R u65 Z440 65),(R (R Z5068 u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1497,(R Z5851 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3380⟩,⟨⟨(R u46 Z691 46),(R Z5192 u78 78),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u100 Z1796 100),Z6276,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2773,Z7365,Z2773,Z2773⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4164 u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1158 88),(R (R Z5372 u86 86) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),Z6889,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3075,(R (R Z7832 u104 104) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z268,(R Z4770 u84 84),Z268,Z268⟩,⟨Z1366,(R Z5661 u96 96),Z1366,Z1366⟩,⟨(R u48 Z2254 48),Z7112,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5090 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1514,Z6028,Z1514,Z1514⟩,⟨(R u113 Z2569 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3524⟩,⟨⟨(R u79 Z753 79),(R Z5227 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1864 100),Z6568,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2847 127),Z7638,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4246 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1236,(R (R Z5402 u86 86) u106 106),Z1236,Z1236⟩,⟨Z2108,(R (R Z6916 u18 18) u82 82),Z2108,Z2108⟩,Z3106⟩,⟨⟨(R u15 Z320 15),(R Z4815 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1396,(R (R Z5737 u96 96) u106 106),Z1396,Z1396⟩,⟨Z2347,Z7158,Z2347,Z2347⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z599 76),(R Z5135 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6152,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5266 u84 84) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,(R Z6668 u118 118),Z1906,Z1906⟩,⟨(R u113 Z2940 113),Z7677,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3811⟩⟩,⟨⟨⟨Z147,Z4446,Z147,Z147⟩,⟨Z1286,(R Z5539 u96 96),Z1286,Z1286⟩,⟨Z2144,Z6996,Z2144,Z2144⟩,Z3122⟩,⟨⟨(R Z378 u24 24),Z4881,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1452,Z5810,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7187 u18 18) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3323⟩,⟨⟨(R u76 Z615 76),(R Z5164 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6202 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3641⟩,⟨⟨Z980,(R Z5301 u84 84),Z980,Z980⟩,⟨(R u46 Z1932 46),Z6747,(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨Z2987,(R Z7717 u104 104),Z2987,Z2987⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4046,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1084,(R Z5355 u86 86),Z1084,Z1084⟩,⟨Z1977,(R Z6822 u104 104),Z1977,Z1977⟩,⟨(R u127 Z3045 127),(R Z7794 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4672 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R (R Z5601 u96 96) u106 106),Z1327,Z1327⟩,⟨Z2225,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2225,Z2225⟩,Z3216⟩,⟨⟨(R u65 Z449 65),(R (R Z5074 u78 78) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1502,Z5922,Z1502,Z1502⟩,⟨(R u113 Z2533 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3412⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1800 100),(R Z6424 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2777,Z7429,Z2777,Z2777⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R Z4186 u78 78),Z35,Z35⟩,⟨(R u88 Z1165 88),(R Z5385 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 Z2039 48),(R (R Z6902 u18 18) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3086⟩,⟨⟨Z273,(R Z4781 u84 84),Z273,Z273⟩,⟨Z1375,Z5706,Z1375,Z1375⟩,⟨(R u76 Z2278 76),(R Z7121 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5108 u78 78) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1518,Z6064,Z1518,Z1518⟩,⟨Z2594,(R (R Z7245 u18 18) u82 82),Z2594,Z2594⟩,Z3536⟩,⟨⟨(R u15 Z760 15),(R Z5238 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z6584,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2855,(R Z7645 u104 104),Z2855,Z2855⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4270 u86 86) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1261,(R Z5417 u86 86),Z1261,Z1261⟩,⟨(R Z2130 u106 106),Z6974,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3110⟩,⟨⟨(R u79 Z335 79),(R Z4851 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1403,(R Z5752 u96 96),Z1403,Z1403⟩,⟨(R u48 (R u46 Z2352 46) 48),(R (R Z7173 u18 18) u82 82),(R u48 (R u46 Z2352 46) 48),(R u48 (R u46 Z2352 46) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u76 Z603 76),(R (R Z5140 u78 78) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6172 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,(R (R (R Z7263 u18 18) u82 82) u118 118),Z2665,Z2665⟩,Z3614⟩,⟨⟨Z940,(R Z5280 u84 84),Z940,Z940⟩,⟨Z1918,Z6688,Z1918,Z1918⟩,⟨(R u113 Z2952 113),(R Z7687 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4470 u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1291,Z5558,Z1291,Z1291⟩,⟨(R u46 Z2148 46),(R Z7014 u118 118),(R u46 Z2148 46),(R u46 Z2148 46)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u88 Z391 88),(R Z4887 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1479,(R Z5820 u106 106),Z1479,Z1479⟩,⟨(R u48 Z2471 48),(R (R Z7193 u18 18) u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3327⟩,⟨⟨(R u15 Z621 15),(R Z5169 u78 78),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1734 u36 36),(R (R Z6210 u18 18) u82 82),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7284 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨Z1025,(R (R Z5320 u86 86) u106 106),Z1025,Z1025⟩,⟨Z1936,(R (R Z6752 u18 18) u82 82),Z1936,Z1936⟩,⟨Z2995,Z7722,Z2995,Z2995⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4127 u78 78) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5361 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2001 u47 47),Z6828,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3056 127),(R Z7815 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4757 u78 78) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1336 u82 82),(R Z5632 u106 106),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2237,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2237,Z2237⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨Z459,(R (R Z5079 u78 78) u86 86),Z459,Z459⟩,⟨Z1506,(R (R Z5962 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R (R Z7230 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3464⟩,⟨⟨(R u79 Z745 79),(R (R Z5202 u84 84) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1847 100),(R Z6468 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2814 63),(R Z7486 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4206 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1181,(R (R Z5390 u86 86) u106 106),Z1181,Z1181⟩,⟨(R u48 Z2050 48),(R (R Z6907 u18 18) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3094⟩,⟨⟨(R Z295 u78 78),(R Z4790 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R Z5722 u96 96),Z1383,Z1383⟩,⟨(R u46 Z2302 46),Z7127,(R u46 Z2302 46),(R u46 Z2302 46)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5116 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z6104 u18 18) u82 82),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3557⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5245 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1892,Z6612,Z1892,Z1892⟩,⟨(R Z2884 u24 24),Z7651,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4294 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1267,(R Z5510 u96 96),Z1267,Z1267⟩,⟨Z2135,(R Z6980 u118 118),Z2135,Z2135⟩,Z3114⟩,⟨⟨(R u79 Z344 79),(R Z4869 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,Z5793,Z1412,Z1412⟩,⟨(R u48 (R u46 Z2359 46) 48),(R (R Z7178 u18 18) u82 82),(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z607 76),(R (R Z5146 u78 78) u96 96),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1630 u24 24),(R (R Z6184 u18 18) u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),(R (R Z7267 u18 18) u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3618⟩,⟨⟨Z962,(R (R Z5285 u84 84) u106 106),Z962,Z962⟩,⟨Z1923,Z6719,Z1923,Z1923⟩,⟨(R u113 Z2958 113),Z7692,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4502,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1298,(R Z5567 u106 106),Z1298,Z1298⟩,⟨Z2152,Z7028,Z2152,Z2152⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R (R Z5057 u78 78) u84 84) u86 86),Z406,Z406⟩,⟨Z1483,Z5835,Z1483,Z1483⟩,⟨(R u49 Z2510 49),(R (R Z7199 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3353⟩,⟨⟨(R u79 Z658 79),(R (R Z5175 u78 78) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1750 100),(R (R Z6222 u18 18) u82 82),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2739 113),(R (R Z7291 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩,⟨⟨Z1046,(R (R Z5329 u86 86) u96 96),Z1046,Z1046⟩,⟨Z1940,(R (R Z6756 u18 18) u82 82),Z1940,Z1940⟩,⟨Z3006,(R Z7732 u118 118),Z3006,Z3006⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4146 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1142,Z1142⟩,⟨Z2022,(R Z6868 u104 104),Z2022,Z2022⟩,⟨(R u127 Z3063 127),(R (R Z7825 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z261,(R Z4763 u78 78),Z261,Z261⟩,⟨Z1341,(R Z5654 u96 96),Z1341,Z1341⟩,⟨Z2242,Z7067,Z2242,Z2242⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z483 u12 12),(R (R Z5083 u78 78) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1510,(R Z6004 u104 104),Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R u79 Z749 79),(R Z5213 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1854 100),Z6540,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2837 127),Z7585,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4226 u84 84) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5397 u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2087,(R (R Z6911 u18 18) u82 82),Z2087,Z2087⟩,Z3099⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4797 u86 86),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1392,(R (R Z5732 u96 96) u106 106),Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z7136,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5127 u78 78) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6136,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2624 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,(R Z6636 u104 104),Z1899,Z1899⟩,⟨Z2912,(R Z7668 u104 104),Z2912,Z2912⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4342 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1280,Z5531,Z1280,Z1280⟩,⟨Z2140,Z6987,Z2140,Z2140⟩,Z3118⟩,⟨⟨Z364,(R Z4876 u106 106),Z364,Z364⟩,⟨(R u76 Z1430 76),(R Z5799 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 (R u46 Z2363 46) 48),(R (R Z7182 u18 18) u82 82),(R u48 (R u46 Z2363 46) 48),(R u48 (R u46 Z2363 46) 48)⟩,Z3318⟩,⟨⟨(R u76 Z611 76),(R Z5159 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6193 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2681 100),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3633⟩,⟨⟨(R Z967 u84 84),(R (R Z5293 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1927,Z6737,Z1927,Z1927⟩,⟨Z2978,Z7700,Z2978,Z2978⟩,Z3847⟩⟩,⟨⟨⟨Z194,(R Z4594 u106 106),Z194,Z194⟩,⟨Z1307,Z5574,Z1307,Z1307⟩,⟨Z2156,(R (R Z7037 u18 18) u82 82),Z2156,Z2156⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5062 u78 78) u84 84) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1493,(R Z5844 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2524 49),(R (R Z7216 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3366⟩,⟨⟨(R u46 Z686 46),(R Z5184 u78 78),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1765,(R (R Z6230 u18 18) u82 82),Z1765,Z1765⟩,⟨(R Z2750 u118 118),Z7344,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3680⟩,⟨⟨Z1064,(R Z5339 u86 86),Z1064,Z1064⟩,⟨(R u46 Z1944 46),(R (R Z6761 u18 18) u82 82),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R Z3014 u106 106),(R Z7753 u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4006 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u86 86),(R Z5350 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6812,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u63 Z3024 63),Z7762,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4646,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5596,Z1321,Z1321⟩,⟨(R Z2212 u47 47),(R (R Z7043 u18 18) u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u46 Z3196 46)⟩,⟨⟨(R u65 Z441 65),(R (R Z5070 u78 78) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,(R Z5852 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3392⟩,⟨⟨Z692,(R (R Z5194 u84 84) u86 86),Z692,Z692⟩,⟨(R u100 Z1797 100),Z6406,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2774,(R Z7378 u104 104),Z2774,Z2774⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1159 88),(R Z5382 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2032 48),(R Z6894 u104 104),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3082,Z7836,Z3082,Z3082⟩⟩,⟨⟨Z269,(R Z4775 u84 84),Z269,Z269⟩,⟨Z1369,(R Z5662 u96 96),Z1369,Z1369⟩,⟨(R (R Z2266 u12 12) u36 36),Z7115,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u127 Z3251 127)⟩,⟨⟨Z512,(R (R Z5091 u78 78) u96 96),Z512,Z512⟩,⟨Z1515,(R (R Z6034 u18 18) u82 82),Z1515,Z1515⟩,⟨(R u113 Z2570 113),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3525⟩,⟨⟨(R u79 Z754 79),(R (R Z5228 u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6572,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u127 Z2849 127),Z7640,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3761⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4250 u84 84),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1257,(R Z5406 u86 86),Z1257,Z1257⟩,⟨Z2121,Z6920,Z2121,Z2121⟩,Z3107⟩,⟨⟨(R u79 Z328 79),Z4817,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1398,(R Z5744 u96 96),Z1398,Z1398⟩,⟨(R u48 (R u46 Z2349 46) 48),(R Z7161 u118 118),(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z600 76),(R Z5136 u78 78),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z7259 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3586⟩,⟨⟨Z917,(R (R Z5267 u84 84) u96 96),Z917,Z917⟩,⟨Z1907,Z6670,Z1907,Z1907⟩,⟨(R u113 Z2943 113),(R Z7680 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3813⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4450,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1287,(R Z5541 u96 96),Z1287,Z1287⟩,⟨Z2145,(R Z6999 u118 118),Z2145,Z2145⟩,Z3123⟩,⟨⟨(R Z379 u24 24),(R Z4883 u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1464,Z5816,Z1464,Z1464⟩,⟨(R u48 (R u46 Z2465 46) 48),(R (R Z7190 u18 18) u82 82),(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩,Z3324⟩,⟨⟨(R u76 Z616 76),(R (R Z5165 u78 78) u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6204 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u84 84),(R (R Z7278 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3642⟩,⟨⟨Z990,(R Z5312 u84 84),Z990,Z990⟩,⟨(R u46 Z1933 46),(R (R Z6748 u18 18) u82 82),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2989,Z7718,Z2989,Z2989⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4122 u78 78) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1085,(R (R Z5356 u86 86) u106 106),Z1085,Z1085⟩,⟨Z1978,Z6824,Z1978,Z1978⟩,⟨(R u127 Z3049 127),(R Z7798 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z5606 u96 96),Z1330,Z1330⟩,⟨Z2229,(R (R Z7047 u18 18) u82 82),Z2229,Z2229⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨(R u65 Z450 65),(R (R Z5075 u78 78) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,Z5956,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z7227 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨(R u79 Z742 79),(R (R Z5199 u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1801 100),Z6456,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2778,Z7433,Z2778,Z2778⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4188 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z5387 u86 86),Z1167,Z1167⟩,⟨Z2040,(R (R Z6904 u18 18) u82 82),Z2040,Z2040⟩,Z3087⟩,⟨⟨Z277,(R Z4782 u84 84),Z277,Z277⟩,⟨Z1376,Z5707,Z1376,Z1376⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7123,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5113 u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1519,Z6084,Z1519,Z1519⟩,⟨(R u49 Z2597 49),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3540⟩,⟨⟨(R u15 Z761 15),(R (R Z5240 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6600,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2859,Z7646,Z2859,Z2859⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4282 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1262,Z5445,Z1262,Z1262⟩,⟨(R Z2131 u106 106),(R Z6975 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3111⟩,⟨⟨(R u79 Z340 79),(R (R Z4852 u96 96) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1405,(R Z5789 u106 106),Z1405,Z1405⟩,⟨(R u46 Z2355 46),(R (R Z7175 u18 18) u82 82),(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u76 Z604 76),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1627 u24 24),(R (R Z6174 u18 18) u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2668 u36 36),(R (R Z7264 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3615⟩,⟨⟨Z941,(R Z5282 u84 84),Z941,Z941⟩,⟨Z1919,(R Z6712 u118 118),Z1919,Z1919⟩,⟨(R u113 Z2953 113),Z7689,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4482,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1292,(R Z5559 u106 106),Z1292,Z1292⟩,⟨(R u46 Z2149 46),Z7015,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u88 Z393 88),(R Z4888 u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1480,(R Z5821 u106 106),Z1480,Z1480⟩,⟨(R u48 Z2472 48),(R (R Z7194 u18 18) u82 82),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3328⟩,⟨⟨(R u15 Z622 15),(R Z5171 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u36 36),(R (R Z6212 u18 18) u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2712 49),(R (R (R Z7285 u18 18) u82 82) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3649⟩,⟨⟨Z1026,(R Z5325 u86 86),Z1026,Z1026⟩,⟨Z1937,(R (R Z6753 u18 18) u82 82),Z1937,Z1937⟩,⟨Z2998,Z7724,Z2998,Z2998⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5362 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2002 u47 47),(R Z6832 u104 104),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3057 127),(R Z7818 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4759 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1338 u82 82),(R Z5635 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2238,(R (R Z7052 u18 18) u82 82),Z2238,Z2238⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨Z478,(R (R Z5080 u78 78) u86 86),Z478,Z478⟩,⟨Z1507,(R (R Z5964 u18 18) u82 82),Z1507,Z1507⟩,⟨Z2541,(R (R (R Z7231 u18 18) u82 82) u104 104),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u79 Z746 79),(R (R Z5205 u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),Z6472,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2820 63),Z7567,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4210 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R Z5394 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2053 u36 36),(R (R Z6908 u18 18) u82 82),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3095⟩,⟨⟨(R Z296 u86 86),(R Z4791 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1388,(R Z5723 u96 96),Z1388,Z1388⟩,⟨(R u46 Z2303 46),(R Z7130 u104 104),(R u46 Z2303 46),(R u46 Z2303 46)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z551 79),(R Z5118 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6108,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3559⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5246 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1893,(R Z6624 u118 118),Z1893,Z1893⟩,⟨(R u88 Z2892 88),(R Z7660 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4306 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1268,(R Z5514 u106 106),Z1268,Z1268⟩,⟨(R u46 Z2137 46),Z6981,(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z3115⟩,⟨⟨(R u79 Z346 79),Z4870,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1415 u12 12),Z5794,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u48 (R u46 Z2360 46) 48),(R (R Z7179 u18 18) u82 82),(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u76 Z608 76),(R (R Z5147 u78 78) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1631 u24 24),(R (R Z6186 u18 18) u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u36 36),(R (R Z7269 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3619⟩,⟨⟨(R Z964 u84 84),(R Z5289 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z6720,Z1924,Z1924⟩,⟨Z2961,Z7694,Z2961,Z2961⟩,Z3832⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4510,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1300,(R Z5569 u106 106),Z1300,Z1300⟩,⟨(R u46 Z2153 46),(R Z7029 u118 118),(R u46 Z2153 46),(R u46 Z2153 46)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5059 u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,(R Z5838 u106 106),Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3355⟩,⟨⟨(R u79 Z659 79),(R (R Z5176 u78 78) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1751 100),(R (R Z6224 u18 18) u82 82),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2743 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3665⟩,⟨⟨Z1048,(R Z5331 u86 86),Z1048,Z1048⟩,⟨(R u46 Z1941 46),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z3009,(R Z7746 u118 118),Z3009,Z3009⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4154 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R (R Z5367 u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),Z6873,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3068,(R Z7826 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z262,(R Z4765 u78 78),Z262,Z262⟩,⟨Z1343,(R (R Z5656 u96 96) u106 106),Z1343,Z1343⟩,⟨(R u48 Z2243 48),Z7107,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z484,(R (R Z5085 u78 78) u86 86),Z484,Z484⟩,⟨Z1511,Z6008,Z1511,Z1511⟩,⟨(R u49 Z2546 49),(R (R Z7237 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3512⟩,⟨⟨(R u79 Z750 79),(R Z5222 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1858 100),Z6548,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u127 Z2840 127),(R Z7586 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4230 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5398 u86 86) u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2095,(R (R Z6912 u18 18) u82 82),Z2095,Z2095⟩,Z3100⟩,⟨⟨(R u15 Z308 15),(R Z4798 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R (R Z5733 u96 96) u106 106),Z1393,Z1393⟩,⟨(R Z2343 u110 110),(R Z7152 u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3264⟩,⟨⟨(R u76 Z593 76),(R Z5129 u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6140,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2632 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5259 u84 84) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,(R (R Z6648 u104 104) u118 118),Z1900,Z1900⟩,⟨(R u49 Z2920 49),(R Z7670 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4422,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1282,(R Z5533 u96 96),Z1282,Z1282⟩,⟨(R u46 Z2141 46),(R Z6990 u118 118),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3119⟩,⟨⟨Z366,Z4877,Z366,Z366⟩,⟨(R u76 Z1436 76),(R Z5800 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u48 (R u46 Z2364 46) 48),(R (R Z7183 u18 18) u82 82),(R u48 (R u46 Z2364 46) 48),(R u48 (R u46 Z2364 46) 48)⟩,Z3319⟩,⟨⟨(R u76 Z612 76),(R Z5160 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6194 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R (R Z7273 u18 18) u82 82) u104 104),Z2684,Z2684⟩,Z3635⟩,⟨⟨Z969,(R (R Z5295 u84 84) u106 106),Z969,Z969⟩,⟨Z1928,Z6738,Z1928,Z1928⟩,⟨Z2981,Z7707,Z2981,Z2981⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4617,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1315,Z5578,Z1315,Z1315⟩,⟨Z2189,(R (R Z7038 u18 18) u82 82),Z2189,Z2189⟩,Z3177⟩,⟨⟨(R u1 Z426 1),(R (R Z5064 u78 78) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1494,(R Z5845 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2525 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3372⟩,⟨⟨Z688,(R Z5185 u78 78),Z688,Z688⟩,⟨(R Z1786 u36 36),(R (R Z6232 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2762,Z7356,Z2762,Z2762⟩,Z3684⟩,⟨⟨Z1065,(R Z5340 u86 86),Z1065,Z1065⟩,⟨Z1957,(R (R (R Z6762 u18 18) u82 82) u118 118),Z1957,Z1957⟩,⟨(R Z3015 u106 106),Z7754,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),(R (R Z5352 u86 86) u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6817,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u63 Z3025 63),(R Z7777 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4654 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1324,Z5597,Z1324,Z1324⟩,⟨(R Z2214 u47 47),(R (R Z7044 u18 18) u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u46 Z3197 46)⟩,⟨⟨(R u65 Z446 65),(R (R Z5071 u78 78) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1500,Z5882,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3395⟩,⟨⟨(R u15 Z727 15),(R (R Z5195 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1798 100),Z6416,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2775,(R Z7382 u104 104),Z2775,Z2775⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4172 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1161 88),(R (R Z5383 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2034,Z6896,Z2034,Z2034⟩,Z3084⟩,⟨⟨Z270,(R Z4776 u84 84),Z270,Z270⟩,⟨Z1370,(R Z5680 u106 106),Z1370,Z1370⟩,⟨(R u100 Z2276 100),Z7117,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z525 15),(R Z5103 u78 78),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R (R Z6036 u18 18) u82 82),Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R (R Z7242 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3528⟩,⟨⟨(R u79 Z755 79),(R Z5234 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6576 u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2850 127),Z7642,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4262 u86 86),Z88,Z88⟩,⟨Z1259,(R Z5410 u86 86),Z1259,Z1259⟩,⟨Z2122,Z6971,Z2122,Z2122⟩,Z3108⟩,⟨⟨(R u79 Z331 79),Z4818,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1399,(R Z5746 u96 96),Z1399,Z1399⟩,⟨(R u48 (R u46 Z2350 46) 48),Z7162,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u76 Z601 76),(R Z5137 u78 78),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6168,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z7260 u18 18) u82 82),Z2645,Z2645⟩,Z3587⟩,⟨⟨Z922,(R Z5277 u84 84),Z922,Z922⟩,⟨Z1913,Z6672,Z1913,Z1913⟩,⟨(R u113 Z2946 113),(R Z7685 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4462,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1288,Z5551,Z1288,Z1288⟩,⟨Z2146,(R Z7009 u104 104),Z2146,Z2146⟩,(R u63 Z3127 63)⟩,⟨⟨(R u88 Z382 88),(R Z4884 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1465,(R Z5817 u106 106),Z1465,Z1465⟩,⟨(R u48 (R u46 Z2468 46) 48),(R (R Z7191 u18 18) u82 82),(R u48 (R u46 Z2468 46) 48),(R u48 (R u46 Z2468 46) 48)⟩,Z3325⟩,⟨⟨(R u76 Z617 76),(R Z5166 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1712,(R (R (R Z6206 u18 18) u82 82) u104 104),Z1712,Z1712⟩,⟨Z2700,(R (R (R Z7281 u18 18) u82 82) u118 118),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R Z995 u24 24),(R Z5315 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1934,(R (R Z6749 u18 18) u82 82),Z1934,Z1934⟩,⟨Z2990,Z7720,Z2990,Z2990⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4125 u78 78) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1086,(R Z5358 u86 86),Z1086,Z1086⟩,⟨Z1980,Z6826,Z1980,Z1980⟩,⟨(R u127 Z3050 127),(R Z7800 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4751 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R Z5618 u106 106),Z1333,Z1333⟩,⟨Z2235,(R (R Z7048 u18 18) u82 82),Z2235,Z2235⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z452 65),(R (R Z5076 u78 78) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,Z5960,Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R (R Z7228 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u79 Z743 79),(R (R Z5200 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6460,Z1817,Z1817⟩,⟨Z2779,(R Z7469 u104 104),Z2779,Z2779⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4190 u84 84) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,(R Z5388 u86 86),Z1168,Z1168⟩,⟨(R u48 Z2044 48),(R (R Z6905 u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3091⟩,⟨⟨Z286,(R Z4783 u84 84),Z286,Z286⟩,⟨Z1381,(R Z5717 u96 96),Z1381,Z1381⟩,⟨Z2295,Z7125,Z2295,Z2295⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5114 u78 78),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1520,(R Z6096 u118 118),Z1520,Z1520⟩,⟨(R u49 Z2598 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3543⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5241 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1885,(R Z6604 u104 104),Z1885,Z1885⟩,⟨Z2871,Z7649,Z2871,Z2871⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4286 u86 86) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1264,Z5473,Z1264,Z1264⟩,⟨(R Z2133 u106 106),Z6977,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3112⟩,⟨⟨(R u79 Z341 79),(R Z4856 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,Z5790,Z1407,Z1407⟩,⟨(R u46 Z2357 46),(R (R Z7176 u18 18) u82 82),(R u46 Z2357 46),(R u46 Z2357 46)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u76 Z605 76),(R (R Z5143 u78 78) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1628 u24 24),(R (R Z6176 u18 18) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u36 36),(R (R (R Z7265 u18 18) u82 82) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3616⟩,⟨⟨Z960,(R Z5283 u84 84),Z960,Z960⟩,⟨Z1920,Z6713,Z1920,Z1920⟩,⟨(R u113 Z2955 113),(R Z7690 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4486 u106 106),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1294,Z5561,Z1294,Z1294⟩,⟨Z2150,(R Z7017 u104 104),Z2150,Z2150⟩,(R u127 Z3153 127)⟩,⟨⟨(R u88 Z396 88),Z4892,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1481,Z5826,Z1481,Z1481⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3351⟩,⟨⟨(R u79 Z656 79),(R (R Z5172 u78 78) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R (R Z6214 u18 18) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7286 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨Z1031,(R Z5327 u86 86),Z1031,Z1031⟩,⟨(R u46 Z1938 46),(R (R Z6754 u18 18) u82 82),(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨Z3002,Z7726,Z3002,Z3002⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4138 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R (R Z5364 u86 86) u96 96),Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z6842,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u127 Z3061 127),(R Z7822 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R Z4760 u78 78),Z244,Z244⟩,⟨(R Z1339 u82 82),(R Z5636 u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2240,Z7058,Z2240,Z2240⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z480 u12 12),(R (R (R Z5081 u78 78) u86 86) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1508,Z5984,Z1508,Z1508⟩,⟨(R u49 Z2542 49),(R (R Z7233 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),(R (R Z5206 u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1852 100),Z6476,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2826 63),(R Z7571 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4218 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5395 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2083,(R (R Z6909 u18 18) u82 82),Z2083,Z2083⟩,Z3096⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4792 u86 86) u106 106),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1389,(R (R Z5725 u96 96) u106 106),Z1389,Z1389⟩,⟨Z2339,Z7131,Z2339,Z2339⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5120 u78 78) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6120,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3560⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5247 u84 84) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1894,Z6628,Z1894,Z1894⟩,⟨(R u88 Z2903 88),(R Z7665 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4308 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1273,(R Z5521 u96 96),Z1273,Z1273⟩,⟨Z2138,Z6982,Z2138,Z2138⟩,Z3116⟩,⟨⟨Z349,Z4873,Z349,Z349⟩,⟨(R Z1418 u12 12),(R Z5796 u106 106),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u48 (R u46 Z2361 46) 48),(R (R Z7180 u18 18) u82 82),(R u48 (R u46 Z2361 46) 48),(R u48 (R u46 Z2361 46) 48)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u76 Z609 76),(R Z5157 u78 78),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6188 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,(R (R (R Z7270 u18 18) u82 82) u118 118),Z2678,Z2678⟩,Z3620⟩,⟨⟨(R Z965 u84 84),(R Z5290 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1925,(R Z6724 u104 104),Z1925,Z1925⟩,⟨Z2965,(R Z7695 u118 118),Z2965,Z2965⟩,Z3842⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4546 u96 96),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1301,(R Z5570 u106 106),Z1301,Z1301⟩,⟨(R u46 Z2154 46),Z7030,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5060 u78 78) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,(R Z5840 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R (R Z7201 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u79 Z660 79),(R (R Z5177 u78 78) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1754 100),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2744 113),(R Z7336 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3668⟩,⟨⟨Z1049,(R (R Z5333 u86 86) u106 106),Z1049,Z1049⟩,⟨(R u46 Z1942 46),(R (R Z6758 u18 18) u82 82),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z3012 u106 106),(R Z7749 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R (R Z5368 u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z6881 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3071,(R (R Z7830 u104 104) u118 118),Z3071,Z3071⟩⟩,⟨⟨Z263,(R Z4767 u78 78),Z263,Z263⟩,⟨Z1355,(R Z5658 u96 96),Z1355,Z1355⟩,⟨Z2245,Z7108,Z2245,Z2245⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z488 76),(R (R Z5086 u78 78) u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1512,Z6012,Z1512,Z1512⟩,⟨(R u49 Z2547 49),(R (R Z7238 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨(R u79 Z751 79),(R (R Z5224 u84 84) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1859 100),Z6552,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2841 127),(R Z7613 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4234 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5400 u86 86) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2104,(R (R Z6914 u18 18) u82 82),Z2104,Z2104⟩,Z3101⟩,⟨⟨(R u15 Z309 15),Z4804,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1394,(R (R Z5735 u96 96) u106 106),Z1394,Z1394⟩,⟨(R Z2344 u110 110),(R Z7153 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u76 Z594 76),(R (R Z5131 u78 78) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1553,(R Z6144 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5260 u84 84) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,(R Z6652 u104 104),Z1901,Z1901⟩,⟨(R u49 Z2921 49),(R (R Z7671 u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩,⟨⟨⟨Z139,(R Z4426 u96 96),Z139,Z139⟩,⟨Z1283,(R Z5534 u96 96),Z1283,Z1283⟩,⟨(R u46 Z2142 46),Z6993,(R u46 Z2142 46),(R u46 Z2142 46)⟩,Z3120⟩,⟨⟨(R Z376 u24 24),Z4878,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5801 u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7185 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u76 Z613 76),(R Z5162 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6196 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3637⟩,⟨⟨Z978,(R (R Z5296 u84 84) u106 106),Z978,Z978⟩,⟨(R u46 Z1929 46),Z6742,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2984,(R Z7713 u104 104),Z2984,Z2984⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4621 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,Z5580,Z1317,Z1317⟩,⟨Z2191,(R (R Z7040 u18 18) u82 82),Z2191,Z2191⟩,Z3186⟩,⟨⟨(R u65 Z434 65),(R (R Z5065 u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1495,(R Z5846 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2526 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3375⟩,⟨⟨(R u46 Z689 46),(R Z5186 u78 78),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R Z1788 u36 36),Z6264,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,Z7361,Z2768,Z2768⟩,Z3686⟩,⟨⟨Z1069,(R (R Z5341 u86 86) u96 96),Z1069,Z1069⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z6763 u18 18) u82 82),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R Z3016 u106 106),Z7756,(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4042,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R Z5354 u86 86),Z1075,Z1075⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6819,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u63 Z3037 63),(R Z7781 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4656 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1326,(R Z5599 u96 96),Z1326,Z1326⟩,⟨Z2224,(R (R Z7045 u18 18) u82 82),Z2224,Z2224⟩,Z3210⟩,⟨⟨(R u65 Z447 65),(R (R Z5072 u78 78) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1501,(R (R Z5886 u18 18) u82 82),Z1501,Z1501⟩,⟨(R u113 Z2532 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3397⟩,⟨⟨(R u15 Z728 15),(R (R Z5196 u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),Z6420,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2776,Z7387,Z2776,Z2776⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1162 88),(R Z5384 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2038 48),(R (R Z6901 u18 18) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3085⟩,⟨⟨Z272,(R (R Z4777 u84 84) u106 106),Z272,Z272⟩,⟨Z1371,(R Z5692 u106 106),Z1371,Z1371⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7118,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5104 u78 78) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1517,Z6056,Z1517,Z1517⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7243 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3531⟩,⟨⟨(R u79 Z757 79),(R (R Z5236 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6580,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u127 Z2852 127),Z7644,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4266 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,(R Z5411 u86 86),Z1260,Z1260⟩,⟨Z2128,Z6972,Z2128,Z2128⟩,Z3109⟩,⟨⟨(R u79 Z334 79),(R Z4850 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R Z5751 u96 96),Z1401,Z1401⟩,⟨(R u48 (R u46 Z2351 46) 48),(R Z7170 u118 118),(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z602 76),(R (R Z5139 u78 78) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6170 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z7262 u18 18) u82 82),Z2647,Z2647⟩,Z3613⟩,⟨⟨Z938,(R (R Z5278 u84 84) u106 106),Z938,Z938⟩,⟨Z1917,(R Z6684 u118 118),Z1917,Z1917⟩,⟨(R u113 Z2947 113),Z7686,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4466,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1289,(R Z5552 u106 106),Z1289,Z1289⟩,⟨(R u46 Z2147 46),Z7011,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u88 Z385 88),(R Z4886 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1478,(R Z5818 u106 106),Z1478,Z1478⟩,⟨(R u48 (R u46 Z2469 46) 48),(R (R Z7192 u18 18) u82 82),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩,Z3326⟩,⟨⟨Z618,(R Z5167 u78 78),Z618,Z618⟩,⟨(R Z1733 u36 36),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z7282 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3645⟩,⟨⟨Z1023,(R Z5318 u86 86),Z1023,Z1023⟩,⟨(R u46 Z1935 46),(R (R Z6751 u18 18) u82 82),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2992,(R Z7721 u118 118),Z2992,Z2992⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4126 u78 78) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1096,(R Z5360 u86 86),Z1096,Z1096⟩,⟨Z1981,(R Z6827 u118 118),Z1981,Z1981⟩,⟨(R u127 Z3051 127),(R Z7810 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4752 u78 78) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1335 u82 82),Z5623,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2236,(R (R Z7050 u18 18) u82 82),Z2236,Z2236⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨Z455,(R (R (R Z5077 u78 78) u86 86) u96 96),Z455,Z455⟩,⟨Z1505,(R (R Z5961 u18 18) u82 82),Z1505,Z1505⟩,⟨(R u113 Z2538 113),(R (R Z7229 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1846 100),Z6464,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2806,(R Z7473 u104 104),Z2806,Z2806⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4202 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,(R Z5389 u86 86),Z1171,Z1171⟩,⟨(R u48 Z2045 48),(R (R Z6906 u18 18) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3093⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4788 u86 86) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1382,(R (R Z5718 u96 96) u106 106),Z1382,Z1382⟩,⟨(R u46 Z2300 46),(R Z7126 u118 118),(R u46 Z2300 46),(R u46 Z2300 46)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5115 u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1533,(R (R Z6102 u18 18) u82 82),Z1533,Z1533⟩,⟨(R u49 Z2607 49),(R (R Z7248 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3553⟩,⟨⟨(R u15 Z766 15),(R Z5242 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1891,Z6608,Z1891,Z1891⟩,⟨(R Z2883 u24 24),(R Z7650 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4290 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1265,Z5509,Z1265,Z1265⟩,⟨(R Z2134 u106 106),Z6979,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3113⟩,⟨⟨(R u79 Z343 79),Z4868,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,Z5791,Z1409,Z1409⟩,⟨(R u46 Z2358 46),(R (R Z7177 u18 18) u82 82),(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z5145 u78 78) u96 96),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1629,(R (R Z6182 u18 18) u82 82),Z1629,Z1629⟩,⟨(R Z2671 u36 36),(R (R Z7266 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3617⟩,⟨⟨Z961,(R Z5284 u84 84),Z961,Z961⟩,⟨Z1922,(R (R Z6714 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u113 Z2956 113),Z7691,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4494,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1295,(R Z5566 u106 106),Z1295,Z1295⟩,⟨Z2151,(R (R Z7020 u104 104) u118 118),Z2151,Z2151⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z401 u104 104),Z4901,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1482,Z5829,Z1482,Z1482⟩,⟨(R u49 Z2509 49),(R (R Z7197 u18 18) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3352⟩,⟨⟨(R u79 Z657 79),(R (R Z5173 u78 78) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1737,(R (R Z6216 u18 18) u82 82),Z1737,Z1737⟩,⟨(R u113 Z2738 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨Z1045,(R Z5328 u86 86),Z1045,Z1045⟩,⟨(R u46 Z1939 46),(R (R Z6755 u18 18) u82 82),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3004,Z7731,Z3004,Z3004⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,(R (R Z5365 u86 86) u96 96),Z1141,Z1141⟩,⟨Z2015,Z6847,Z2015,Z2015⟩,⟨(R u127 Z3062 127),(R Z7824 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R (R Z4761 u78 78) u106 106),Z247,Z247⟩,⟨(R Z1340 u82 82),(R Z5637 u106 106),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2241,Z7062,Z2241,Z2241⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z481 u12 12),(R (R Z5082 u78 78) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1509,Z6000,Z1509,Z1509⟩,⟨(R u49 Z2543 49),(R (R Z7235 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3503⟩,⟨⟨(R u79 Z748 79),(R (R Z5207 u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1853 100),(R Z6488 u118 118),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2834 127),Z7575,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4222 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5396 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2084,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2084,Z2084⟩,Z3097⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4796 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1390,(R Z5727 u96 96),Z1390,Z1390⟩,⟨Z2340,Z7132,Z2340,Z2340⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z556 79),(R Z5125 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6132,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2623 113),(R (R Z7252 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3561⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5249 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R Z6632 u104 104),Z1896,Z1896⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7667 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4310 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1274,(R Z5525 u106 106),Z1274,Z1274⟩,⟨Z2139,(R Z6985 u104 104),Z2139,Z2139⟩,Z3117⟩,⟨⟨Z353,Z4874,Z353,Z353⟩,⟨(R u76 Z1423 76),(R Z5797 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u48 (R u46 Z2362 46) 48),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,Z3317⟩,⟨⟨(R u76 Z610 76),(R (R Z5158 u78 78) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6190 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),(R (R Z7271 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3632⟩,⟨⟨(R Z966 u84 84),(R (R Z5292 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z1926 46),(R (R Z6731 u18 18) u82 82),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2977,Z7696,Z2977,Z2977⟩,Z3845⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4550 u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1304,(R Z5571 u106 106),Z1304,Z1304⟩,⟨(R u46 Z2155 46),Z7035,(R u46 Z2155 46),(R u46 Z2155 46)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z420 1),(R (R Z5061 u78 78) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1492,(R Z5842 u106 106),Z1492,Z1492⟩,⟨(R u49 Z2518 49),(R (R Z7215 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3359⟩,⟨⟨(R Z669 u78 78),(R Z5181 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1763 u106 106),(R (R (R Z6228 u18 18) u82 82) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2745 113),(R Z7341 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3670⟩,⟨⟨Z1063,(R Z5335 u86 86),Z1063,Z1063⟩,⟨Z1943,(R (R Z6759 u18 18) u82 82),Z1943,Z1943⟩,⟨Z3013,(R (R Z7752 u104 104) u118 118),Z3013,Z3013⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4162 u78 78) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R (R Z5371 u86 86) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),(R (R Z6884 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3073,(R Z7831 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z267,(R (R Z4768 u84 84) u86 86),Z267,Z267⟩,⟨Z1364,(R Z5660 u96 96),Z1364,Z1364⟩,⟨(R u48 Z2248 48),(R Z7111 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z5087 u78 78) u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1513,(R Z6024 u118 118),Z1513,Z1513⟩,⟨(R u49 Z2549 49),(R (R Z7239 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨(R u79 Z752 79),(R Z5226 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1860 100),(R Z6564 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u127 Z2846 127),(R Z7630 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4242 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5401 u86 86) u106 106),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2107,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2107,Z2107⟩,Z3105⟩,⟨⟨(R u15 Z315 15),Z4805,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1395,(R (R Z5736 u96 96) u106 106),Z1395,Z1395⟩,⟨(R Z2345 u110 110),(R Z7157 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u76 Z595 76),(R Z5133 u78 78),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6148,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7257 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z6656,Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R Z7672 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3810⟩⟩,⟨⟨⟨Z141,Z4438,Z141,Z141⟩,⟨Z1285,(R (R Z5535 u96 96) u106 106),Z1285,Z1285⟩,⟨(R u46 Z2143 46),(R Z6994 u104 104),(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3121⟩,⟨⟨(R Z377 u24 24),Z4880,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1447,Z5805,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3322⟩,⟨⟨(R u76 Z614 76),(R Z5163 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6200 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3639⟩,⟨⟨Z979,(R (R Z5297 u84 84) u106 106),Z979,Z979⟩,⟨Z1930,Z6745,Z1930,Z1930⟩,⟨Z2986,(R (R Z7716 u104 104) u118 118),Z2986,Z2986⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4622 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1318,(R Z5587 u96 96),Z1318,Z1318⟩,⟨Z2204,(R (R Z7041 u18 18) u82 82),Z2204,Z2204⟩,(R u46 Z3194 46)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5066 u78 78) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1496,(R Z5850 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2527 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3378⟩,⟨⟨(R u46 Z690 46),(R Z5191 u78 78),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R Z1789 u36 36),(R Z6268 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2769,(R Z7363 u104 104),Z2769,Z2769⟩,Z3688⟩,⟨⟨(R Z1070 u86 86),(R Z5343 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6767,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3017 u106 106),Z7758,(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z3986 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27401 ok27401)
