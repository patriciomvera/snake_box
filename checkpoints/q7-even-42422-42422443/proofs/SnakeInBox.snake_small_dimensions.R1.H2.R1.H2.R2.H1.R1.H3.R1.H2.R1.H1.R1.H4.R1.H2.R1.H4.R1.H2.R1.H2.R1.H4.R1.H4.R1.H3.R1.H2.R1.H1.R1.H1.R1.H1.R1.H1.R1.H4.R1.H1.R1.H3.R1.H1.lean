import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s34765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 1062957271447273508) (lf 57349)) (node (lf 417827) (lf 7379472327789397770256) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 138550948364346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 1098976173398310920) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3342661) (lf 101167015591986) (lf 9597722763)) (node (lf 1417261) (lf 954857684640038936) (lf 1417261) (lf 1417261)) (node (lf 12249124497688330010636) (lf 1008926170815397978) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 68727060930605) (lf 909804095509135372) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3441009) (lf 9002956965054864048184) (lf 12013756563)) (node (lf 31339638579221) (lf 9298113862040845713436) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 882798991828877354) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980628) (lf 801722100888141844) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237020685) (lf 900814488306475052) (lf 111063962566726) (lf 51129237020685)) (node (lf 138001394393267) (lf 11543642156) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510321749) (lf 14764728412) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3408159) (lf 14093533220) (lf 1335435)) (node (lf 11342766215) (lf 102264245534736) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874309) (lf 16912449614) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 891820483057057800) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3408207) (lf 108863597101106) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 16643981336) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412305) (lf 1826824) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211049) (lf 6789203536828359393292) (lf 7584211049) (lf 7584211049))) (node (node (lf 117108525670533) (lf 3375485) (lf 108864268189756) (lf 117108525670533)) (node (lf 64325524299797) (lf 11274715176) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 1004413780195098684) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 6936777493816350752788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638229) (lf 963872585778118714) (lf 8707800062571324244042) (lf 103914654638229)) (node (lf 33539064438813) (lf 1135001672419491884) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890928797) (lf 891789696731021320) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056891) (lf 801734195516096548) (lf 1056891) (lf 1056891)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 8707691956389057855526) (lf 10000375941)) (node (lf 31338833174537) (lf 1134986279256702992) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181393995) (lf 136354475212896) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642341) (lf 13959299080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301723147) (lf 3490133) (lf 134152364916786) (lf 5301723147)) (node (lf 16040419495) (lf 756690506821730332) (lf 16040419495) (lf 16040419495)) (node (lf 14027391120) (lf 1062926485121916940) (lf 14027391120) (lf 14027391120)) (node (lf 16846332147) (lf 7674692288364302270476) (lf 16846332147) (lf 16846332147))) (node (node (lf 963870385950048390) (lf 89619861766160) (lf 120958896275516) (lf 963870385950048390)) (node (lf 135801968320663) (lf 138549740404776) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 107759119622212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 9002839851673342902292) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 16644595832) (lf 9003002014245277368400) (lf 270359)) (node (lf 138551150084252) (lf 14630469684) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827031) (lf 936830091722391560) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 909824986230177828) (lf 1958111) (lf 1958111)))) (node (node (node (lf 40133852209159) (lf 3424567) (lf 8707755008982864412714) (lf 40133852209159)) (node (lf 12349415590) (lf 774704900767711256) (lf 12349415590) (lf 12349415590)) (node (lf 5033730061) (lf 1008923970718318670) (lf 5033730061) (lf 5033730061)) (node (lf 16040960235) (lf 6567707499954620760076) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 3514795) (lf 882806689014251576) (lf 114909770817677)) (node (lf 32439284441139) (lf 109961632350236) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410819158163) (lf 107758515421220) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329169461) (lf 909804097522712588) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959644179) (lf 1335320) (lf 8707773037675025088580) (lf 3959644179)) (node (lf 66524279021593) (lf 954857684640104492) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675210) (lf 1004423676739420234) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 9002902902068126203924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826959) (lf 954842291477086224) (lf 1826959) (lf 1826959)) (node (lf 117111478853765) (lf 123152819290164) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 6979616776) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1098979471933243428) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 1062958370958917668) (lf 155659)) (node (lf 29140078370853) (lf 9150359758868735950864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789314) (lf 117661166649416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 909828284765110280) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3260743) (lf 9002839868166017318962) (lf 11476787339)) (node (lf 7315234859) (lf 116553870114840) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929465414) (lf 1117015860944175200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 76972793561100) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3178869) (lf 134152767569976) (lf 1220629)) (node (lf 64325524299827) (lf 1008892085954936860) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 11409285162) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 891794094777729044) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127537679366701088780) (lf 116553870114851) (lf 936857581124190278) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 7822320301741961707564) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1826920) (lf 6510321693) (lf 6510321693)) (node (lf 141304224653501) (lf 9003001981259928535060) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 15838576676) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 116557896908816) (lf 12282290311) (lf 12282290311)) (node (lf 12101532530700077006856) (lf 14227996756) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274535) (lf 107759119400968) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 3539279) (lf 8117477217419641045042) (lf 86321394720901)) (node (lf 59927477723149) (lf 123151745400856) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416017) (lf 666609717040283660) (lf 5436416017) (lf 5436416017)) (node (lf 8657969257) (lf 97865930522636) (lf 8657969257) (lf 8657969257))) (node (node (lf 116558232961156) (lf 3473789) (lf 7674755365147364638780) (lf 116558232961156)) (node (lf 93091568025198314593222676) (lf 100066832859176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 14966816828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 7674647256766074994708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719763613) (lf 13423370312) (lf 129755928952906) (lf 121508719763613)) (node (lf 68723570810925) (lf 8265105209906579554348) (lf 68723570810925) (lf 68723570810925)) (node (lf 1008927827197329564) (lf 990868890009567240) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007711) (lf 891806189405683748) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3326251) (lf 7748542329347709157414) (lf 1105927)) (node (lf 2751766537) (lf 9298113855443775946768) (lf 2751766537) (lf 2751766537)) (node (lf 58829979607051) (lf 138555109113976) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129453998121) (lf 1098992666072973320) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187983) (lf 3473751) (lf 7674692312553558081592) (lf 1187983)) (node (lf 15973302414) (lf 94568469331996) (lf 15973302414) (lf 15973302414)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 9002857861673805905932) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143619751945) (lf 837759150552727568) (lf 990895279094595644) (lf 18143619751945)) (node (lf 1107986675685179542) (lf 9298059825442386935848) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 945864779774967878) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 8117414150532183326740) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 117658683621454) (lf 120960372670546) (lf 221199)) (node (lf 565315) (lf 16912449588) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 1098959680723648520) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 97863514603556) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 8707773023381373927466) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 954848888546885656) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6241787973) (lf 1117015860944044110) (lf 6241787973) (lf 6241787973)) (node (lf 16040943819) (lf 7453151215494289850380) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894926) (lf 3228003) (lf 891813888269008952) (lf 114359947894926)) (node (lf 92487031319405306755432466) (lf 119857237147676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 114355585286180) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 936825695286984716) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10537361547) (lf 13087506460) (lf 8707800059272789360708) (lf 10537361547)) (node (lf 16644513974) (lf 94565516607532) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956382669815962) (lf 945870277333106768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 8707773011286746021908) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2214830097) (lf 7822122127965194256400) (lf 2214830097) (lf 2214830097)) (node (lf 954873085387358340) (lf 116560447045686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 106994141370981130044981282) (lf 828753594659684360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 936852081955274788) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 990902974870536228) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 954842291477315600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 136352864600136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 1062950674377408520) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3162443) (lf 103366038880306) (lf 13624500363)) (node (lf 33538124898317) (lf 12482723864) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465225) (lf 81370235961352) (lf 5436465225) (lf 5436465225)) (node (lf 130307833233580) (lf 747674510937079820) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29139004497941) (lf 3252619) (lf 7453367414664683094076) (lf 29139004497941)) (node (lf 33538930286629) (lf 6715389554328785485864) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 1004413779524010034) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130791) (lf 9932406804) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 13087719478) (lf 13288407110) (lf 85837127663781805736230924)) (node (lf 1126003273486450858) (lf 900814490990870572) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389369885) (lf 16376389748) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 765703198936973348) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 1098999263142838308) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 9664593936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362699792580) (lf 14362214486) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911015) (lf 13288128520) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 3342673) (lf 936846586007912498) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 138546787516440) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 846753702135431180) (lf 62128917192777) (lf 62128917192777)) (node (lf 8255348851) (lf 7453313345080875483148) (lf 8255348851) (lf 8255348851))) (node (node (lf 3691192343) (lf 3383707) (lf 9002920938456868274236) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 909834883244310596) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 9002812830075578630164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730829) (lf 14362894422) (lf 9003074068540780544074) (lf 121508719730829)) (node (lf 103916399599773) (lf 9298167914032467279916) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135030266232471708) (lf 747678904554258440) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105595) (lf 990885382684229668) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 9002812842170206535722) (lf 4765048839)) (node (lf 57727112224777) (lf 981863891120898064) (lf 57727112224777) (lf 57727112224777)) (node (lf 128656485138570) (lf 8043744296414825070664) (lf 128656485138570) (lf 128656485138570)) (node (lf 108807751488355205487591464) (lf 15838576648) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140973581) (lf 3473755) (lf 8707709980683172020280) (lf 1140973581)) (node (lf 7583670313) (lf 10469408796) (lf 7583670313) (lf 7583670313)) (node (lf 102157552558725185994768402) (lf 945837291984273428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 8117450174931155845132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330320810210796666888) (lf 13087408144) (lf 9003074060844199149628) (lf 10330320810210796666888)) (node (lf 31339772813337) (lf 8265123222106065813544) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 108858631249990) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 7453367392674450538516) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 117658683834454) (lf 14764802140) (lf 1319067)) (node (lf 1614019) (lf 123151745400884) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 101158828146696) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657969249) (lf 882806686598234148) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 79791760605869320014209028) (lf 3277117) (lf 8707800044979138199594) (lf 79791760605869320014209028)) (node (lf 12550774955) (lf 774711497837576216) (lf 12550774955) (lf 12550774955)) (node (lf 6241787917) (lf 8265123246295321624660) (lf 6241787917) (lf 6241787917)) (node (lf 15772246187) (lf 8707529812508821061644) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570207763) (lf 3178857) (lf 8117477220718175928376) (lf 5570207763)) (node (lf 133603213598867) (lf 138548935098396) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 120952655151140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 9396092940) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14698111123) (lf 774711505823563816) (lf 13154189380) (lf 14698111123)) (node (lf 1531963) (lf 7896026213243641315372) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 114356189388880) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 936830093333495828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509830161) (lf 756683905725431824) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 138550679928886) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1062940778772611080) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1062952873400696868) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 990906273405468708) (lf 1138823)) (node (lf 10847144912192706764834) (lf 1134986279256490000) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 40136939708425) (lf 14630469710) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 12616957960) (lf 7852564517) (lf 7852564517))) (node (node (lf 1946263563) (lf 3375437) (lf 9002857882564526833714) (lf 1946263563)) (node (lf 3020201997) (lf 14362001432) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412361) (lf 115455096930312) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3449251) (lf 882808888037507132) (lf 46732801187861)) (node (lf 64325255864357) (lf 7822194198753371848744) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 12348809272) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 1098959680723779604) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186381) (lf 107214598438966) (lf 1062958370959196230) (lf 103914386186381)) (node (lf 1548349) (lf 963864884029276204) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 76968229961736) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345000124) (lf 936839987327189028) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 7674647266661679644710) (lf 4630618117)) (node (lf 22542605918217) (lf 954842291477528592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 14630649946) (lf 1663051) (lf 1663051)) (node (lf 1108016365720617126) (lf 990902974870536200) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 774704907278172292) (lf 3277139) (lf 945853785262669874) (lf 774704907278172292)) (node (lf 1062952877763674252) (lf 756690504540028956) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553901350691461298454544) (lf 1004417075508805644) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8255332435) (lf 8707691942095406694412) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642899) (lf 3539327) (lf 8707800054874742849596) (lf 14429642899)) (node (lf 101717107859607) (lf 119858042454056) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1004418178778546244) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905708437688) (lf 7748461254658811691028) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8117414157133615939724) (lf 917539) (lf 13959495760) (lf 8117414157133615939724)) (node (lf 103916332482716) (lf 13422362676) (lf 103916332482716) (lf 103916332482716)) (node (lf 778327) (lf 846758097832804360) (lf 778327) (lf 778327)) (node (lf 2056439) (lf 828760191729549348) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 8117414162626811232298) (lf 13355901063)) (node (lf 57728185999369) (lf 9298167898639304491024) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315529803) (lf 1135017065582559304) (lf 7315529803) (lf 7315529803)) (node (lf 7315742763) (lf 129749620686856) (lf 7315742763) (lf 7315742763))) (node (node (lf 5435957261) (lf 3408225) (lf 7674728341350577111096) (lf 5435957261)) (node (lf 1369155862324903952) (lf 85769423585308) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 120410953392339) (lf 81370840555540) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 7674755338759085572108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428900450345582600) (lf 1008895936393117712) (lf 7674755369545411149892) (lf 10330428900450345582600)) (node (lf 66524279136281) (lf 819749693805723692) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1004418179181199434) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 756683904919994384) (lf 16375513192) (lf 1269911)) (node (lf 1613893) (lf 116555749425204) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 111055640756232) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304157634784) (lf 12348489764) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 5033287691) (lf 3195205) (lf 1098971775352242218) (lf 5033287691)) (node (lf 129205167038635) (lf 92366493253656) (lf 129205167038635) (lf 129205167038635)) (node (lf 7315431437) (lf 1117009263874408532) (lf 7315431437) (lf 7315431437)) (node (lf 8389501035) (lf 801717702841630732) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 3195245) (lf 936849884542795832) (lf 12013707411)) (node (lf 1089973376418857106) (lf 8043735265026314502172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 1004413778718703654) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 9003001976861882023948) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 11543085091) (lf 1062957271447568452) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 116559775957036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 1004423677276291154) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 8117513229723985657876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 123156108116112) (lf 756683909751963664) (lf 123156108116112) (lf 123156108116112)) (node (lf 56630687883271) (lf 116560715481146) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892515) (lf 93465468026888) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 945863679390810148) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 1098986069003108388) (lf 155653)) (node (lf 1368227) (lf 774698305979777040) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 7822320309438543102010) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990819) (lf 846777889042399240) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3162439) (lf 8117396152626348228658) (lf 10403029131)) (node (lf 3020251173) (lf 94565516541976) (lf 3020251173) (lf 3020251173)) (node (lf 12249124504285802479628) (lf 9150593986731289870426) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584194605) (lf 936825693676011532) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 3457393) (lf 120958627840056) (lf 14161240211)) (node (lf 64325255864371) (lf 8265123215508996046876) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 1004410480452206634) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982748884) (lf 828743699055018004) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 51131384569877) (lf 981879287706239020) (lf 8117477228414757322822) (lf 51131384569877)) (node (lf 103916399583387) (lf 136350985551916) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 14967079004) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719069) (lf 134150351650836) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597579) (lf 3440927) (lf 990907372917112868) (lf 1597579)) (node (lf 15503532199) (lf 837748703044780048) (lf 15503532199) (lf 15503532199)) (node (lf 44535120437257) (lf 117661971955796) (lf 44535120437257) (lf 44535120437257)) (node (lf 134156258156740) (lf 909834881834975240) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 86321394720907) (lf 3440975) (lf 8117459203021131530290) (lf 86321394720907)) (node (lf 33538124849165) (lf 16912449560) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 120952655151112) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695761) (lf 6936777489418304241676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771907383428) (lf 3391869) (lf 8117459208518689669180) (lf 85771907383428)) (node (lf 64324987297813) (lf 900812289283096616) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 936852082962071612) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 7231925398996240449556) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 102265521045562) (lf 8117513259410799607882) (lf 121506840682645)) (node (lf 68723570860077) (lf 8265096202707324796972) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218653) (lf 909804095508938760) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 828755793682972708) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7231970444888118886438) (lf 13221601413)) (node (lf 57728185999399) (lf 8043735258429244735504) (lf 57728185999399) (lf 57728185999399)) (node (lf 6107521035) (lf 138553498501216) (lf 6107521035) (lf 6107521035)) (node (lf 66527500738633) (lf 990906273405468680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5301723143) (lf 3359063) (lf 9003001997752602951730) (lf 5301723143)) (node (lf 16040386703) (lf 9150341751067296202780) (lf 16040386703) (lf 16040386703)) (node (lf 15034097808) (lf 81370236092436) (lf 15034097808) (lf 15034097808)) (node (lf 16443662547) (lf 103363488743436) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 107212047810576) (lf 12617318460) (lf 13745439023113)) (node (lf 828762948696850582) (lf 900812289685913640) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1108007568553951382) (lf 1062957271447494724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 7231970434992514236436) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 16913031292) (lf 1062963868517335120) (lf 270351)) (node (lf 516155) (lf 15033172020) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 9932275720) (lf 1843297) (lf 1843297)) (node (lf 1153058960071049438) (lf 936846584397053988) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 7748542331546732412970) (lf 13745036271621)) (node (lf 12349415590) (lf 85765396856856) (lf 12349415590) (lf 12349415590)) (node (lf 7315628107) (lf 1135024762163740750) (lf 7315628107) (lf 7315628107)) (node (lf 16846266603) (lf 6789068428839538032652) (lf 16846266603) (lf 16846266603))) (node (node (lf 87970662170764) (lf 3539297) (lf 8707746009480191049784) (lf 87970662170764)) (node (lf 32439150206995) (lf 10469621788) (lf 32439150206995) (lf 32439150206995)) (node (lf 133604958691475) (lf 122608700391460) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 8707773006888699510796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 1597464) (lf 114362363281476) (lf 6107389979)) (node (lf 136901614297257) (lf 963864884029063212) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191345281055680184474) (lf 111057654505546) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 111060607123476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 999887088542466190) (lf 6198808649475800924176) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 125907571875973) (lf 1135030259721961524) (lf 125907571875973) (lf 125907571875973)) (node (lf 942181) (lf 129749620129800) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 882808885621522468) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3408153) (lf 1098987168514752548) (lf 548875)) (node (lf 88253503491431971867082756) (lf 9664102416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 963880284776317062) (lf 119860189937736) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 936849882931986440) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3293511) (lf 7231970451485188653106) (lf 13624270987)) (node (lf 33538124898341) (lf 123151745187864) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 1135030259722092640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1062926485121433612) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944596496403) (lf 3277173) (lf 8707854095871248138296) (lf 15944596496403)) (node (lf 29140480991253) (lf 9298167905236374257692) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 909808493555646484) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280084) (lf 10939662388) (lf 8707800060372300988486) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 7896107278036934131756) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 15838576735) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224522429) (lf 1062930883168501780) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1089541) (lf 3195173) (lf 16375513124) (lf 1089541)) (node (lf 15503646887) (lf 117657408552976) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 136353669906516) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1062957271447273480) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3211601) (lf 8707773027779420438578) (lf 95117487743109)) (node (lf 103915460059277) (lf 1008922871206674456) (lf 103915460059277) (lf 103915460059277)) (node (lf 7584096337) (lf 76972189581324) (lf 7584096337) (lf 7584096337)) (node (lf 7584161873) (lf 8117369110137863028748) (lf 7584161873) (lf 7584161873))) (node (node (lf 954848892909928580) (lf 3506557) (lf 111063291478076) (lf 954848892909928580)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 990895278490615868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259417144) (lf 97866467393556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386137229) (lf 1335374) (lf 134153975529546) (lf 103914386137229)) (node (lf 68723570810909) (lf 8265123224305089069100) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811344028) (lf 76972793364488) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974959) (lf 909820588183601188) (lf 974959) (lf 974959)))) (node (node (node (lf 2617319431) (lf 3178801) (lf 936839988938145830) (lf 2617319431)) (node (lf 7046766629) (lf 8265105194513416765456) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233317385788735498) (lf 1008916274136858696) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500509225) (lf 14093533192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1171595) (lf 3490135) (lf 103366441533496) (lf 1171595)) (node (lf 15973269646) (lf 7822194192156302082076) (lf 15973269646) (lf 15973269646)) (node (lf 50033618231379) (lf 891794096455729172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 7453367388276404027404) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 9663963152) (lf 8707854098070271393852) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 981877083783938088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 51133398278219) (lf 13288333382) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 846758100785922068) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 123156241842254) (lf 14093713490) (lf 188431)) (node (lf 581699) (lf 954873077803057204) (lf 581699) (lf 581699)) (node (lf 106390194929471084095471648) (lf 91262015537160) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 1062947375842476068) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 114360618450986) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 1008892084880637976) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7315529797) (lf 1135030259721961550) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 81373255860236) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3260771) (lf 8707755016679445807160) (lf 1204243)) (node (lf 102816619585683) (lf 123155772080156) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 115455096930340) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 8707800028486463782924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550643867) (lf 89620667285532) (lf 9002947964452679057476) (lf 12550643867)) (node (lf 136351858475176) (lf 1135001672419278892) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 13959422032) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 9002920916466635718676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509830173) (lf 702640714223419408) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 123157516910646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 846767993437601800) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 12616957988) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1062960569982205988) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 981863889644191760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 138551887888456) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 882808885621522440) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 8117414167024857743410) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 13422362648) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510223439) (lf 6375637000) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817644) (lf 6936741460621285212172) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46731190542357) (lf 3375481) (lf 7674728343549600366652) (lf 46731190542357)) (node (lf 33538930286613) (lf 94569274638376) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206611) (lf 11946156082) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 990873288056274964) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 100066497511478) (lf 129755660517446) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 9150485875051465343020) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890978005) (lf 1062970465587028060) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104127525053) (lf 828753594659684388) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 129749620686884) (lf 4630585349)) (node (lf 1384489) (lf 136349106503696) (lf 1384489) (lf 1384489)) (node (lf 13490503876) (lf 136353804124246) (lf 13490503876) (lf 13490503876)) (node (lf 16577781959) (lf 108858631045128) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3162451) (lf 8707800049377184710706) (lf 702640716170477700)) (node (lf 103365704237196) (lf 756690502795198492) (lf 103365704237196) (lf 103365704237196)) (node (lf 53331750363153) (lf 882782499154460684) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679251) (lf 7674674273965792755724) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 3441023) (lf 114361826410556) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 11274928168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 1004413780731969604) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140754200477940) (lf 6936804515414115024916) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6936696433977169445004) (lf 14631329882) (lf 115462680232016) (lf 6936696433977169445004)) (node (lf 139100906021037) (lf 12214255668) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 765693303332175880) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 93465468026916) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 7674674290458467172394) (lf 11208351879)) (node (lf 3825541129) (lf 9298140877041540218896) (lf 3825541129) (lf 3825541129)) (node (lf 1053962173196812426) (lf 8265123239698251857992) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205353373736) (lf 16375513096) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140973577) (lf 3490139) (lf 9002857885863061717048) (lf 1140973577)) (node (lf 7583670289) (lf 900805692213329948) (lf 7583670289) (lf 7583670289)) (node (lf 102158438002440724053245970) (lf 9932890132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 882782499758440460) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 89619861979152) (lf 7674737355146901635140) (lf 10330428900450345598996)) (node (lf 66524279136309) (lf 981877085260431400) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733439179) (lf 1062958370958917695) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7748515297854340235284) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 123156241973344) (lf 129757136912476) (lf 1319063)) (node (lf 1630403) (lf 7516831796) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 103358119837704) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050873) (lf 891813885987192868) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138699) (lf 3350935) (lf 11409358890) (lf 1138699)) (node (lf 11611234443) (lf 92362466721816) (lf 11611234443) (lf 11611234443)) (node (lf 7315529741) (lf 9298140914424935563348) (lf 7315529741) (lf 7315529741)) (node (lf 9224444023324234301610) (lf 9002677717688710758412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570453523) (lf 3211625) (lf 8707773031077955321912) (lf 5570453523)) (node (lf 837769598262853778) (lf 900805692616146972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 122610311200804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 129751768203276) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12550627467) (lf 878296496611885096) (lf 129755526299716) (lf 12550627467)) (node (lf 67623924949035) (lf 102266124582956) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792886373586534460) (lf 8707800032884510294036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805813393) (lf 92368640737296) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 900819988549009462) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 909820588183601160) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 1098981670956531748) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 114356189265956) (lf 1204359)) (node (lf 10847144904496058220550) (lf 100065222246416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874311) (lf 15033172046) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 990895278289027080) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946296333) (lf 3391821) (lf 7674728338052042227762) (lf 1946296333)) (node (lf 7315234853) (lf 14630469656) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434569) (lf 122609640030216) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 8117333081340843999244) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 3506553) (lf 8707746011679214305340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 8264916056523206393896) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 882808887433527356) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 6567806583544469602324) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 12483584058) (lf 114362765934666) (lf 121506572230797)) (node (lf 33539064504365) (lf 1008900880974069804) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 828739301008310280) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513899808129212) (lf 11140382756) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 57727112241189) (lf 963849490866487312) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107553867) (lf 136354072559706) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 111057654333448) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 774704907479523460) (lf 3293523) (lf 120958225186866) (lf 774704907479523460)) (node (lf 1062952877763674252) (lf 7822176177757792567324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085524113) (lf 945832893937762316) (lf 123709085524113) (lf 123709085524113)) (node (lf 8255332403) (lf 9002839847275296391180) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159239) (lf 1597475) (lf 9002947960054632546364) (lf 12282159239)) (node (lf 135802102669479) (lf 123156577386536) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 13154115652) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754200477880) (lf 101165002326036) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414155484147122316) (lf 1335408) (lf 129756331606096) (lf 8117414155484147122316)) (node (lf 138551150198956) (lf 639028) (lf 138551150198956) (lf 138551150198956)) (node (lf 778319) (lf 882786895388639240) (lf 778319) (lf 778319)) (node (lf 2056431) (lf 846774590507466788) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 8707709972986590625834) (lf 13356032135)) (node (lf 12349415590) (lf 1116971880479064080) (lf 12349415590) (lf 12349415590)) (node (lf 5436432397) (lf 1008922871206674510) (lf 5436432397) (lf 5436432397)) (node (lf 8255266891) (lf 1099008059235991560) (lf 8255266891) (lf 8255266891))) (node (node (lf 5435957257) (lf 3440993) (lf 7748515317645549535288) (lf 5435957257)) (node (lf 167133283942416) (lf 1134992876326256668) (lf 167133283942416) (lf 167133283942416)) (node (lf 133605092925651) (lf 1062930883168428052) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867061) (lf 7748542315054057996300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 89619862257680) (lf 111063828348996) (lf 1269787)) (node (lf 31339638497305) (lf 837764092583641132) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733373595) (lf 13556768842) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 9002893894868871446548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 774698303697911824) (lf 134156257230956) (lf 1269903)) (node (lf 5704851525) (lf 1135023662652096564) (lf 5704851525) (lf 5704851525)) (node (lf 9445746397716005126304) (lf 114354578292744) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162371) (lf 990893079265738788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885902347) (lf 3227973) (lf 6936804531906789441586) (lf 2885902347)) (node (lf 12550758539) (lf 94561490010136) (lf 12550758539) (lf 12550758539)) (node (lf 7315628045) (lf 8265123247394833252438) (lf 7315628045) (lf 7315628045)) (node (lf 68726792478765) (lf 828739301008506892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3244397) (lf 8707800052675719594040) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 8265096193911231774748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 11140849702) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 1062926485121990668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944730714125) (lf 11544059948) (lf 1098986069003403332) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 117659287601196) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369947) (lf 115455701016658) (lf 8389369947) (lf 8389369947)) (node (lf 139105067180253) (lf 9002956945263654748180) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 303139) (lf 9297915697060171284496) (lf 303139) (lf 303139)) (node (lf 98531217821735768226848834) (lf 123157785346106) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 1062942977795899400) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 13153894436) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 909835981346619428) (lf 286725)) (node (lf 1400995) (lf 8264916043329066860560) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 13422411848) (lf 127008023060679) (lf 127008023060679)) (node (lf 8929278100447367282850) (lf 882806686598234120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3211591) (lf 828760194950823986) (lf 11476770955)) (node (lf 4094009387) (lf 426008) (lf 4094009387) (lf 4094009387)) (node (lf 12249124504285802430476) (lf 9298167939321234718810) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389500973) (lf 9395535884) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161436819) (lf 3482023) (lf 12348883000) (lf 14161436819)) (node (lf 33538661834789) (lf 981870488190664732) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 1004413778987139114) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 846758097832935444) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 1335348) (lf 8707773038774536716358) (lf 51131384569869)) (node (lf 138001394393259) (lf 138550008840236) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 852031) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719037) (lf 990873288862040084) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3490079) (lf 14764703780) (lf 1335443)) (node (lf 100616656707719) (lf 109960827043856) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259970569) (lf 119860995244116) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 936856480001851400) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3457359) (lf 9002902918560800620594) (lf 95117487743115)) (node (lf 59927477723173) (lf 954873077803057176) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223433) (lf 6980100104) (lf 6510223433) (lf 6510223433)) (node (lf 7584194665) (lf 7453286323483111211020) (lf 7584194665) (lf 7584194665))) (node (node (lf 954848892909928580) (lf 3416479) (lf 891816087292264508) (lf 954848892909928580)) (node (lf 93091568025198314593337364) (lf 954855485616848936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 945859282216828988) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440393833) (lf 7305712375291212873748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914654638221) (lf 13422362659) (lf 120959835799626) (lf 103914654638221)) (node (lf 68723570860061) (lf 9150539918246993887276) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 936825693675814920) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007735) (lf 846770192460890148) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 846767996390572070) (lf 13221666949)) (node (lf 57727112241161) (lf 8265096187314162008080) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181262859) (lf 16643981424) (lf 7181262859) (lf 7181262859)) (node (lf 66528037642313) (lf 114356189265928) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956875) (lf 3408215) (lf 1098976173398753330) (lf 9731956875)) (node (lf 11409866894) (lf 9297915703657241051164) (lf 11409866894) (lf 11409866894)) (node (lf 123159329702032) (lf 747678908379611156) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662515) (lf 8117414146134136815628) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 819744752043212816) (lf 129754989428796) (lf 31337759301653)) (node (lf 1107986675685277862) (lf 8265042157312772997160) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553853078) (lf 1062972120760156228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255266907) (lf 7674692292762348781588) (lf 8255266907) (lf 8255266907))) (node (node (lf 778273) (lf 954873077803057187) (lf 1098992666073170000) (lf 778273)) (node (lf 516151) (lf 917556) (lf 516151) (lf 516151)) (node (lf 12987084341976450695248) (lf 81370839941128) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105473) (lf 11945787428) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 8117477213021594533930) (lf 22541666230281)) (node (lf 1507497) (lf 10469212184) (lf 1507497) (lf 1507497)) (node (lf 6241738765) (lf 1008926169741606990) (lf 6241738765) (lf 6241738765)) (node (lf 15906726091) (lf 6936642381429482881036) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237388) (lf 3162467) (lf 9002893914660080746552) (lf 114358941237388)) (node (lf 63225878454323) (lf 116558702215196) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361377491) (lf 111057050353700) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 114358605185036) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85232590957988797898440714) (lf 10939662360) (lf 8117504248913009967172) (lf 85232590957988797898440714)) (node (lf 12416630952) (lf 981879282806980652) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956933029675162) (lf 1062960569982378058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 8117477200926966628372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1318945) (lf 702640710196887568) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 876647) (lf 134148203511816) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 891816085010481188) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 945866977925742628) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 900799095143563280) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035937878814244998) (lf 123158724870216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 12348489736) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3342663) (lf 7453331380370105925682) (lf 11476885643)) (node (lf 24741897609229) (lf 7516618776) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 1826879) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817700) (lf 1098955282677268492) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46730922074131) (lf 3309941) (lf 1062950674377801784) (lf 46730922074131)) (node (lf 64324987412517) (lf 1116978477548830748) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 93465468461098) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 936830091722522644) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 13087146036) (lf 115462009143366) (lf 85837127663781805736280076)) (node (lf 138001260109979) (lf 8043681230626878980140) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 15839518828) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 1098959680724336660) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3227941) (lf 120953259130916) (lf 872488965)) (node (lf 15503515783) (lf 119856431841296) (lf 15503515783) (lf 15503515783)) (node (lf 114362699792580) (lf 138552693194836) (lf 114362699792580) (lf 114362699792580)) (node (lf 6912794663) (lf 909835981346619400) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 3244369) (lf 114361155321906) (lf 95118293082253)) (node (lf 130304812884139) (lf 1117009263874179096) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223377) (lf 122604942032908) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991999184976) (lf 6936804511016068513804) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 116558702747780) (lf 3539325) (lf 8117477222917199183932) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 7379535391378320605224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653250196) (lf 891820484734795844) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710125199416) (lf 801722104512135188) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572181645) (lf 1597518) (lf 8707854105766852788298) (lf 121506572181645)) (node (lf 68723570745373) (lf 9298140892434703007788) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520860) (lf 1062926485121237000) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 936842186350477348) (lf 974943) (lf 974943)))) (node (node (node (lf 4764803079) (lf 3244337) (lf 11140923430) (lf 4764803079)) (node (lf 31338833158153) (lf 9298122862643030704144) (lf 31338833158153) (lf 31338833158153)) (node (lf 128657491845314) (lf 109958679609416) (lf 128657491845314) (lf 128657491845314)) (node (lf 108807456308923179341512744) (lf 14764703752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171591) (lf 3359067) (lf 8117414170323392626744) (lf 1171591)) (node (lf 130853293572238) (lf 8264916049926136627228) (lf 130853293572238) (lf 130853293572238)) (node (lf 63227757764691) (lf 909808494965243924) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315699) (lf 7674728317161321299980) (lf 16846315699) (lf 16846315699))) (node (node (lf 31338296188937) (lf 10939924496) (lf 9003002003250161090620) (lf 31338296188937)) (node (lf 1515577) (lf 92366493564968) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 14966898758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8707709960891962720276) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 10939662414) (lf 129756465823826) (lf 778263)) (node (lf 614467) (lf 1135017065582231604) (lf 614467) (lf 614467)) (node (lf 12987084341976450596896) (lf 93461307228168) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034801) (lf 1098976173398310948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 8117504234619358806058) (lf 79791760605864921497911300)) (node (lf 10994736873683535806474) (lf 85769423388696) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5436383245) (lf 136347495825486) (lf 5436383245) (lf 5436383245)) (node (lf 16846250187) (lf 8117234002149041668108) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812111379) (lf 3309923) (lf 7674755362948341383224) (lf 1812111379)) (node (lf 133603213631667) (lf 10469900316) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 778276) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641320661) (lf 115458116829196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698127515) (lf 954852741669879836) (lf 115461874925636) (lf 14698127515)) (node (lf 136351858475176) (lf 100067101294636) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 14966980688) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 114359142055956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797329) (lf 9150287701274697891856) (lf 2214797329) (lf 2214797329)) (node (lf 8412670170696942895236) (lf 12214730806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 936839987327189000) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 990895278289027108) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1098989367538040868) (lf 1335429)) (node (lf 1368103) (lf 1008885487811067920) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 14227767374) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 891816085010481160) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3260747) (lf 846774593460338738) (lf 1155085)) (node (lf 59926403964941) (lf 639000) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965263) (lf 107758515421192) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930598572) (lf 7231889365801174908940) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 29138736029701) (lf 3408249) (lf 107764756545596) (lf 29138736029701)) (node (lf 64325524332597) (lf 7379472340983537303592) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785941) (lf 14966734898) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 81370840072212) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 954863187500105782) (lf 134153707094086) (lf 103914386186389)) (node (lf 1126003273486385306) (lf 9298059827641410191404) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 846767993437601828) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 134148204068900) (lf 1409392645)) (node (lf 2751782949) (lf 138548129792016) (lf 2751782949) (lf 2751782949)) (node (lf 13960290502) (lf 138552827412566) (lf 13960290502) (lf 13960290502)) (node (lf 16577781927) (lf 1062958370958917640) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3195219) (lf 9002947954557074407474) (lf 774698310208405636)) (node (lf 129754989961386) (lf 92369446043676) (lf 129754989961386) (lf 129754989961386)) (node (lf 62127843385361) (lf 909804095509356556) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679219) (lf 101164465455116) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 3473791) (lf 8117504244514963456060) (lf 5838921751)) (node (lf 101717107957927) (lf 116559507521576) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 936856481008582724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 7231952420594004721684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117288054694580748428) (lf 15033720928) (lf 945870277937086544) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 12482723892) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 801722100888010760) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 1062942977795899428) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 101166478721066) (lf 13355835527)) (node (lf 7046897705) (lf 1008885488885170192) (lf 7046897705) (lf 7046897705)) (node (lf 5436432453) (lf 1008916275210747976) (lf 5436432453) (lf 5436432453)) (node (lf 1925227) (lf 120953259130888) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 3318163) (lf 7305793459875714990136) (lf 1140957193)) (node (lf 7583637521) (lf 85767141883932) (lf 7583637521) (lf 7583637521)) (node (lf 102158438020455122562727954) (lf 14966489108) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 8707745985290935238668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428896601853558792) (lf 107212048023568) (lf 108864805060676) (lf 10330428896601853558792)) (node (lf 31339772715033) (lf 1008898683024703528) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139091) (lf 936859779543466058) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 107762072190996) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 136352529055856) (lf 134155183489116) (lf 1319055)) (node (lf 1663171) (lf 981901273039798324) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 107756703219720) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17249050849) (lf 909828284765110308) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 129753781469226) (lf 2885787659)) (node (lf 15772000427) (lf 11274616856) (lf 15772000427) (lf 15772000427)) (node (lf 7315628101) (lf 1008922872280514644) (lf 7315628101) (lf 7315628101)) (node (lf 1941613) (lf 747674506507878412) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3309929) (lf 9002920936257845018680) (lf 10134659219)) (node (lf 1089973376620322978) (lf 7822320292945868685340) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 6980100132) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205973) (lf 134149814779916) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698111115) (lf 11275624488) (lf 134153572876356) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 109962706092076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 14966997074) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245805) (lf 9002947938064399990804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15100813469) (lf 8043537100045640073232) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 8265123229802647207990) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 11408850952) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 909834881834975268) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1062963868517138468) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 819734304535265296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 917582) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443613413) (lf 103361072824328) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020038157) (lf 3457357) (lf 107764085456946) (lf 3020038157)) (node (lf 4094009357) (lf 15033171992) (lf 4094009357) (lf 4094009357)) (node (lf 44535523123217) (lf 516104) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958123) (lf 765688909446594572) (lf 1958123) (lf 1958123))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 9002893916859104002108) (lf 83418980840616371454885892)) (node (lf 33538661720085) (lf 774711502401011752) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 1004410481660166204) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730843) (lf 13087752250) (lf 8117504252211544850506) (lf 121508719730843)) (node (lf 33539064504349) (lf 94565516820524) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 846753699786227720) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 91266444738596) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 101166210285606) (lf 4630683653)) (node (lf 2751782921) (lf 1008885487811280912) (lf 2751782921) (lf 2751782921)) (node (lf 7181295691) (lf 138553095848026) (lf 7181295691) (lf 7181295691)) (node (lf 66527500755017) (lf 1062960569982205960) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3342675) (lf 11946229810) (lf 1171471)) (node (lf 129754989961356) (lf 8043537106642709839900) (lf 129754989961356) (lf 129754989961356)) (node (lf 15034097864) (lf 9396019212) (lf 15034097864) (lf 15034097864)) (node (lf 7718199347) (lf 7231970430594467725324) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 107212047581200) (lf 115461338054716) (lf 14429642887)) (node (lf 100617327796375) (lf 11275206696) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 14966882372) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200461496) (lf 828743702276407316) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8117414157133615890572) (lf 917571) (lf 134154378182736) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 14227767348) (lf 138551150198940) (lf 138551150198940)) (node (lf 1843423) (lf 891794094777597960) (lf 1843423) (lf 1843423)) (node (lf 2056415) (lf 882803388063301668) (lf 2056415) (lf 2056415)))) (node (node (node (lf 891803995751956615) (lf 3359031) (lf 882798992432857130) (lf 891803995751956615)) (node (lf 12349415590) (lf 1134986279256981520) (lf 12349415590) (lf 12349415590)) (node (lf 6241738821) (lf 116555749425230) (lf 6241738821) (lf 6241738821)) (node (lf 8255266859) (lf 666609713080860684) (lf 8255266859) (lf 8255266859))) (node (node (lf 82209907356971112272592904) (lf 3473761) (lf 107764488110136) (lf 82209907356971112272592904)) (node (lf 1369155862324903952) (lf 100066027552796) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 118211795902611) (lf 93464864047140) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306044981) (lf 111060070252556) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3959660571) (lf 107212048302096) (lf 8117477227315245695044) (lf 3959660571)) (node (lf 66524279119913) (lf 11543150636) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 14966931530) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 7453376399873705295892) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 79168327057424) (lf 9003074078436385194076) (lf 1826971)) (node (lf 97926681115941660810297348) (lf 1008926169741606964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564843680) (lf 294920) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3187075) (lf 101162049536036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033385995) (lf 3260741) (lf 7231952437086679138354) (lf 5033385995)) (node (lf 15772115115) (lf 11543085080) (lf 15772115115) (lf 15772115115)) (node (lf 12249124504285802479684) (lf 1008923971792142422) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742765) (lf 846753699786424332) (lf 7315742765) (lf 7315742765))) (node (node (lf 12013723795) (lf 3285391) (lf 9002947957855609290808) (lf 12013723795)) (node (lf 33538930286643) (lf 954848890426392604) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 14966636582) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 9003074034455920082956) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 18143888187405) (lf 11543273516) (lf 7674755370644922777670) (lf 18143888187405)) (node (lf 103916399648939) (lf 119858310889516) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869853) (lf 1062964968028889170) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180221) (lf 120956211920916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 319523) (lf 774698304234946576) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 12483166266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925315) (lf 936846584397053960) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 990899676335603748) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 13288128548) (lf 155655)) (node (lf 1466531) (lf 774698308261478416) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 116561655005256) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876069) (lf 891813885987192840) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3227975) (lf 8707691962986127622194) (lf 13624254603)) (node (lf 3020251149) (lf 109955995041816) (lf 3020251149) (lf 3020251149)) (node (lf 44535523139655) (lf 1117012562409291866) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630630956) (lf 990868890009763852) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 129754720993336) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 9298140883638609985564) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 936842187357421610) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 882786895388770324) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 1597492) (lf 114362497499206) (lf 85835946946058649289785356)) (node (lf 138001394393243) (lf 900814488709169196) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389402717) (lf 852063) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 8707854076080038838292) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3522847) (lf 852004) (lf 1597587)) (node (lf 127005875314855) (lf 9664315408) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 13153894408) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3490127) (lf 111062620389426) (lf 95118293049483)) (node (lf 59926403915789) (lf 119852807864344) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 134155384815624) (lf 7583965257) (lf 7583965257)) (node (lf 7584194641) (lf 7674647252368028483596) (lf 7584194641) (lf 7584194641))) (node (node (lf 116558702747794) (lf 3441021) (lf 8707755018878469062716) (lf 116558702747794)) (node (lf 93091568007182266614972436) (lf 92366493351976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 990909030104334484) (lf 12617244732) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528306077753) (lf 7453286327881157722132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682637) (lf 13422362691) (lf 13556842570) (lf 121506840682637)) (node (lf 33538661785629) (lf 9298113870836938735660) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135030266232520916) (lf 9395339272) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007727) (lf 882798990016725028) (lf 1007727) (lf 1007727)))) (node (node (node (lf 107762072780933) (lf 3309867) (lf 8707709970787567370278) (lf 107762072780933)) (node (lf 3825541157) (lf 954842293356625936) (lf 3825541157) (lf 3825541157)) (node (lf 58829174300683) (lf 16912449648) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642281) (lf 1062963868517138440) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956871) (lf 3424599) (lf 9003074055346641010738) (lf 9731956871)) (node (lf 15973302438) (lf 774704901304713244) (lf 15973302438) (lf 15973302438)) (node (lf 123159329702032) (lf 828743701672427540) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 8707709956493916209164) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 878301992559493136) (lf 134153036005436) (lf 31337759301641)) (node (lf 1107986675685277846) (lf 900812291967615016) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798001593970114710) (lf 1004413780866187334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 103364025614356) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 116559171977294) (lf 9003074071839315427408) (lf 221207)) (node (lf 1597507) (lf 16643981364) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 1062930883167813640) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067577) (lf 990889780730806308) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 909820590197129258) (lf 40133852274697)) (node (lf 1400875) (lf 900805692213133336) (lf 1400875) (lf 1400875)) (node (lf 7315480589) (lf 123152819290190) (lf 7315480589) (lf 7315480589)) (node (lf 15906726059) (lf 7305577262904345001996) (lf 15906726059) (lf 15906726059))) (node (node (lf 936836693155233932) (lf 3195235) (lf 108863999754296) (lf 936836693155233932)) (node (lf 92487031301390908245950482) (lf 117658213859356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 122609103093796) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 8117504218126684389388) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537361555) (lf 13087146008) (lf 936856481612562500) (lf 10537361555)) (node (lf 136351858475176) (lf 1008900880973856812) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 1062972121162809418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 909808495569223700) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214830105) (lf 85771570872336) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276696404162) (lf 12214452278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 942115) (lf 801731996492808200) (lf 942115) (lf 942115)) (node (lf 3260675) (lf 909830483788398628) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 13556596772) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 79170072117264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 13422690376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 101162049536008) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624369291) (lf 3424585) (lf 7674692309255023198258) (lf 13624369291)) (node (lf 59926403964965) (lf 12214255640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 76972189384712) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 91268860657676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801122323) (lf 3342709) (lf 9003074058645175894072) (lf 46732801122323)) (node (lf 64324987412501) (lf 774711498374479912) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 882803389875388466) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130803) (lf 945837291111481364) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 120959567364166) (lf 85837127663780156267462668)) (node (lf 846779546229620890) (lf 8265042159511796252716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820701) (lf 16375513183) (lf 6241820701) (lf 6241820701)) (node (lf 139104664527037) (lf 9003074038853966594068) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3260709) (lf 1062970465587003428) (lf 1409359877)) (node (lf 127005875298439) (lf 123154966773776) (lf 127005875298439) (lf 127005875298439)) (node (lf 114362699792580) (lf 123159664394326) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911047) (lf 936857579513495560) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3293521) (lf 8117504239017405317170) (lf 95118293049477)) (node (lf 130303739125901) (lf 1008926169741606936) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965201) (lf 765688908842614796) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 7231952416195958210572) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 3359103) (lf 8707773033276978577468) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 837761894902612008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1004411581708681284) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 8707664924895688933396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719730837) (lf 14228676692) (lf 1062960569982451786) (lf 121508719730837)) (node (lf 11658900734476825231388) (lf 1008900882047959084) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1135028616763703452) (lf 81366276538376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 11408850980) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3309873) (lf 97867943788586) (lf 4764852231)) (node (lf 57728185999397) (lf 8265123208911926280208) (lf 57728185999397) (lf 57728185999397)) (node (lf 119860392116362) (lf 954873079682203720) (lf 119860392116362) (lf 119860392116362)) (node (lf 108807751456828358694338600) (lf 851976) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3391835) (lf 846777891995222072) (lf 1187857)) (node (lf 3020234769) (lf 819740897712701468) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020456222141603906) (lf 936830092729516052) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 84626873552489231146975240) (lf 9664225296) (lf 1062952873401057340) (lf 84626873552489231146975240)) (node (lf 31339772813353) (lf 1134999473396236328) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 1004423676470984774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 9002857866071852417044) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 13087146062) (lf 134154512400466) (lf 86441664369572614215221262)) (node (lf 680003) (lf 119852807864372) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 97859890610184) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 846777889042399268) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 936842187961401386) (lf 79791760605869319544422404)) (node (lf 90068884532266470469812234) (lf 1116978477548142616) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315628113) (lf 138546787516494) (lf 7315628113) (lf 7315628113)) (node (lf 16846250155) (lf 666609717644263436) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 3342691) (lf 111063023042616) (lf 3422724115)) (node (lf 133602945163411) (lf 136349911810076) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043744303020015894674) (lf 1826852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 120955675049996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550627475) (lf 963859940924637212) (lf 120959433146436) (lf 12550627475)) (node (lf 16644513960) (lf 819749695416352812) (lf 16644513960) (lf 16644513960)) (node (lf 6510321755) (lf 990906273606893648) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672121417788) (lf 8117504222524730900500) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830169) (lf 9297861653864642740240) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276495052932) (lf 136351656640566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 91266444738568) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 103361072824356) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 13959299108) (lf 1597573)) (node (lf 56627600613383) (lf 79172353818640) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729259987013) (lf 14362001486) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 936852081955274760) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140957195) (lf 3342667) (lf 8707709977384637136946) (lf 1140957195)) (node (lf 4094009381) (lf 14227767320) (lf 4094009381) (lf 4094009381)) (node (lf 5436465169) (lf 108858027065352) (lf 5436465169) (lf 5436465169)) (node (lf 138554371768492) (lf 7453250294686092181516) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 46732801155093) (lf 3424633) (lf 8117450201319434911804) (lf 46732801155093)) (node (lf 31339638464533) (lf 774711500119310376) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 1004413779926663224) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 1062930883167944724) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 100066497790006) (lf 8707854103567829532742) (lf 121506572230805)) (node (lf 1126002723126591642) (lf 954857684640317484) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890977949) (lf 666609712007053320) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131196) (lf 909818389160312868) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 1099008059235991588) (lf 2483134469)) (node (lf 31338833174565) (lf 900799097828081680) (lf 31338833174565) (lf 31338833174565)) (node (lf 13960290500) (lf 123159932829786) (lf 13960290500) (lf 13960290500)) (node (lf 15503777959) (lf 13556596744) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 3227987) (lf 115460666966066) (lf 774704907479523466)) (node (lf 129753983303820) (lf 7379454319987958022172) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192721) (lf 909804096918732812) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 8117396131735627300876) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 3506559) (lf 936852083566051388) (lf 12282159251)) (node (lf 135802102669491) (lf 117659019165736) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 945863680263340100) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 7674674278363839266836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 120960238452816) (lf 8117414157133615939732)) (node (lf 139100905906333) (lf 900822184887795764) (lf 139100905906333) (lf 139100905906333)) (node (lf 778331) (lf 828743699054886920) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 1098971775351734308) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 103365502009386) (lf 11208417415)) (node (lf 7046766601) (lf 9150593946049359642640) (lf 7046766601) (lf 7046766601)) (node (lf 6241787979) (lf 1117002666804641864) (lf 6241787979) (lf 6241787979)) (node (lf 7315742795) (lf 1062970465587003400) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 3375457) (lf 7453367412465659838520) (lf 44531361882121)) (node (lf 167128720539664) (lf 1008892084880834588) (lf 167128720539664) (lf 167128720539664)) (node (lf 102158438020456222074355730) (lf 990873288258060308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159669) (lf 108861046964236) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10330428900450345598984) (lf 954852740864573456) (lf 891820485338775620) (lf 10330428900450345598984)) (node (lf 66524279136297) (lf 1134999473396514856) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 945866978798223434) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 8117450179329202356244) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 702640708586242064) (lf 15838576744) (lf 1826977)) (node (lf 1728707) (lf 1008922871206674484) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 108856349065224) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249018081) (lf 936849882931986468) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 1062942977796407338) (lf 5033271307)) (node (lf 102815948431499) (lf 900812289282998296) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241689613) (lf 9298167936022699835476) (lf 6241689613) (lf 6241689613)) (node (lf 7584194667) (lf 765688905285795852) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403094675) (lf 3342697) (lf 114361557975096) (lf 10403094675)) (node (lf 1089971177395601554) (lf 1008892084881047580) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 1004410480183771174) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 8707854071681992327180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698373275) (lf 13087604776) (lf 8707854102468317904964) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 11543363628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 115458653700116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990151) (lf 109963645616186) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 990885382684229640) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 936856480001851428) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1098992666072973348) (lf 1204363)) (node (lf 12282306727) (lf 9297978747454954586128) (lf 12282306727) (lf 12282306727)) (node (lf 57729259986953) (lf 16643981390) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1062952873400696840) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020136461) (lf 3359055) (lf 9002893911361545863218) (lf 3020136461)) (node (lf 7315365933) (lf 917528) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192783) (lf 778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 8707628891700623392780) (lf 1958119) (lf 1958119))) (node (node (lf 117108525670547) (lf 3219847) (lf 7674737350748855124028) (lf 117108525670547)) (node (lf 64325524299813) (lf 9150359772062875484200) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330671253) (lf 909830485197799484) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 102265520767034) (lf 936859780147445834) (lf 88521223348365)) (node (lf 68723570860085) (lf 1116987273641574444) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218709) (lf 882782497342062600) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872510601273245884) (lf 1062940778772611108) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 828753597881057318) (lf 4630814725)) (node (lf 7046766631) (lf 79172354031632) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 15033303136) (lf 5302214667) (lf 5302214667)) (node (lf 66527500754985) (lf 1098989367538040840) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301739535) (lf 3424597) (lf 129754318340146) (lf 5301739535)) (node (lf 11476983951) (lf 8264898035527627112476) (lf 11476983951) (lf 11476983951)) (node (lf 123159329702032) (lf 14966423564) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577896691) (lf 7453331359479384997900) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429905047) (lf 774698305241579536) (lf 9002956967253887303740) (lf 14429905047)) (node (lf 135801968418983) (lf 136350717116456) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 990899676537126980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 8707691946493453205524) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 1597552) (lf 8707854109065387671632) (lf 270363)) (node (lf 1135011022429847708) (lf 14362001460) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827035) (lf 909808493555515400) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 891810587452260388) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271623) (lf 3408183) (lf 891806191687614506) (lf 13745036271623)) (node (lf 1384614) (lf 756690501989793816) (lf 1384614) (lf 1384614)) (node (lf 7315480645) (lf 981902372551442510) (lf 7315480645) (lf 7315480645)) (node (lf 7181262891) (lf 6272559594774731063308) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697059469) (lf 3490145) (lf 8117450199120411656248) (lf 114908697059469)) (node (lf 1466419) (lf 102265050841116) (lf 1466419) (lf 1466419)) (node (lf 133605361361107) (lf 103360468844580) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 8117477196528920117260) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 1116999919636250640) (lf 909834883848290372) (lf 6107144219)) (node (lf 66524279119897) (lf 94563234906156) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 990902975072010314) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 108861583835156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237135) (lf 9663873040) (lf 1237135) (lf 1237135)) (node (lf 125908377215173) (lf 1135026961187029044) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 120952453365768) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1062950674377408548) (lf 3195139) (lf 3195139)))) (node (node (node (lf 5033517067) (lf 3293509) (lf 7674674294856513683506) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 94563234840600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249052440094292082700) (lf 9298167937122211463254) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389533805) (lf 882782497342259212) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 3375473) (lf 115461069619256) (lf 14161207443)) (node (lf 31339638579237) (lf 9150539909450900865052) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1004423674323501094) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004498644) (lf 765693303332306964) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537050976269) (lf 13087637548) (lf 7748542346939895201862) (lf 33537050976269)) (node (lf 103916399648923) (lf 123156845821996) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 1099000918718709842) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067049149) (lf 9932963860) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 352291) (lf 94567664025616) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 11945787400) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 107759119400996) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p34765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238446f52578082480c01452538e8e058c1bb524f8b7a16842ec524b8b7e1d643e15249808a0faa922c6f30f314876367810505ed06f635f86050e221bfa0ddc1bb03a206f282ac60f04212c663168051080123ee11c8883a3de2106036883590561fd648f87f4824b049488247e583f61f7618f82a50425083e0208122824b181c92b91091c1a494c92790ef079a3f641288125207a18a410790dd084a487436ac7dd106a1cf2107c61f220e1b5430f91071c1a049481e804b0c523f6412881fb24a6492410788290fba20d410d46d59c1a049481e804b0c523f6412881fb24ae494c92790ef2212181c2f985ef23de20a43ee883511ca087493a832b0d6a49cc93041259c1a3f641289253249e43bc30381250c3e441c32b829b23de20b43f288fb0daa1a9434346d58daa38347ec825124a6181c092861f220e0a6c8f788290fba210492790ef0cae07ec92b91090ec6432c2338eb5055649bc82a47ed82f216ba3f0c4bb0bb91b567068fd904a2494c30381250c3e441c14d91ef105a1f9447d88290fba239492790ef0cae07ec92b8739221209943528b1f0d0e1b6436a8b1924ea0f7c31e8b14890f05e42a4875d0b5d04967068fd904a207ec92992572212181c2f985ef21ba04941088323063e0c3479d90cb210203e417c837d20aa491475a80410356048a092ce0d21ba109492b9253249e43bc1e691090c0e20c43f6887f07ba118422e84f70a16121c75a91031e76016c02081ad24d20492243ce0d21ba10947ec825103f6494c92790ef079a495c884860721ce189c026921d0fba121c067806d0fea1fdc3f087ed105621e447a8882a43b07ec414887711e2220e10883dd0dbe193a243ce0d21ce013421990dd084a493c87783cd11064874243924a8e7b07f431482450096086a39cc73d0f661ce2929c0311fb1494646189311011493e92785f10bda1142927ce0d24ae4424303801f010e3ad4016924f21ba0f24212925307ba49649289102a4a738340438eb5005a024482a92530c0e21fc3f688311fb249f612891eea49f38340438eb5005a024482a925303fe007c00c92572212181c2f885eb0c3e3f6488382510cb247bc41487dd11ca11cc87b847b2206493c87f83cf0d6617a431390e708561032927c5f10bde1444927527ba44a21da92cc47708ba4962928c5f10bde13dc27f9250a4f31e4c349527784960a0c8f75275879a195c2f452738d661ad487f8105210149c63b085090dd149be03f826ca4db07ec01b82a7042549a607588310fda21fc41487dd11660f2492b91090c0e03e407d908121fe1ad427f84d307ba14bc934526b83f60c7c1458212a4d317c42f58413082e103c87352678706078a43dc87b24bf244447d420f83fa495c88486070be617b430f8fd9220e08ec107821105020a3c152830d24be4152932c31f24c71d8c374526185ee420292dc6a50c99495e30e910724b6495a92fc27f21960df4840525b8c42437430e925b220d497612591eea4b7117c23c9259a1de021c75a52578c4243742f885ed08be114487752558e3e04fc1a35253851a3f62928d0ff249f154c279524d81aa3832925c4c121ed492614782a720aa021475a524788ce3ad2922c03903fe0a3430d820ea48718042f783eea483140c078811ca47f18641918212a47b1c7c09f8542a477047491cc82f100723f4401523790521f74420826c9043073c4678925104148d602183eaa46704cc383923182ae1cac917c80f11c2246a916c3c502621c24199872b10ba24c4489412d8e9a1592093c12d0026049a6cccd9905360a646d64d999b320a846f145dd8b7a1772914c3d5245148ae9018122a45319c40488450a44f1d5c1c852238bca1932901c0f701ea078a002c629000a193c8f3d22310691e7e0c9819f014e078c07a91e68f3b1e743d8879ea3cf080c05980290326067c8f3483f840e480a3f8c7f1107d222e46a888a9123247444852258fba220a002c005000218a410d5223923a23c2910c819113b241444e521b87a2486a7d5c6590cae3eaa90fc91d10811fa63f488b8a43b189c1ff48f38fc223ca429c7e910a522163f08884a437188429183ee906f20dc48f8842a433247441a48459222211290bc8dd0ffb24143fe4697827204f401446938d2e17b43495215827604dc01452138e9a05b42b2521180b608c2907c86712622482906c0f905ed482e3da870384e60b2237ec7030bde1bf2904d20906be0d4c547520997de0d44550520785360a641418e9ea40b40a41508e84a21b1aac353910ca40703e436282f6a403074c0ec81b8a3ff47fc86f846121e147fe232847721ad47f68fe90f308f2435a8fec46708c2438a8fdc479222147e60ea81db037147de8fb8ec708ee452a8fbc47908ea3b128fac417084a38c28f9c33506d147be0fd820ea3db42248f791ec9d473a8c73e830d1d9147be8f78ff305fe42628f8c7b104ee0e52844d089062a0bf41888fcca3df0c0c18c8fbaa3db47b4844d08906120c7c7dc50899fc20c1484451ed9f9e41ec18690d2a3d71a9c355914e98ab47ac8f68c55095a28da8f6c4a50952124451e51eb894e12ac24a8c4aa3d31edc02991e780ae078a8f2c04307dd478e020812aa3c347848f1802d006239728f1d1e11b5e00dc6cb51e1805e00d401d8d98a3bf477c779847723a5477e23c84751ddd) (ReplayFast.packedGroup 6 0x172a1fdc3cb07f510061e5840086670f14199421d83fa087210cc1fd0431086e0fe821a865f0f14197432d878a0cb21bac3c306e908460fd8210841b07ec106426983fe09a2109c1fb04250ba610082e889a70f3c26943fd87960ff21ffc3cb07fd100e1e58402899f0f3c26744d7879e135a268c3cf09a1153e2db854e891716ec245481f90ea207a437c87510dd219643a8864839f23840e748c191c2230240dc8e11035229e47088a690e7238446947ff91c21ffa407c8e1101d0036439800c906721cc41947f990e61fe23f5c8d50fd522be46a88ae9177235445d4903920a240a452c905114922fe48c88be90b3246442c48c79232231a447c919111d242e4928922919f2494467489b924a226a434c92510d1215e492885691d324c447447ef92621fba466c9311199230e49888c2913f24c444f48679262219a42ec93110b923f647e890a90e323f4438416592220592456c9111159224e4888892909b244442647fb92221fea455c91f1155209e48e88268fb724743ed48b3923a22ca3d7c9350f5d23be49c87ae91db24dc3d748eb92661eba474c92f0f5d17a647585e891cf23a42f448e591ce17a2413c8e50bd1209647785e8904723b42f441cf904a073a40fc827039d204641181ce8fdf207c0e7416590220592006c7ef00191fae3f5800c8fcf1f9c00647e38fc600323efc7df00191f6e3ed800c8fbb07ec30887dca61f011428f83ee86f70f0c1bd437787860dda1bcc3c306f115462db85508a6716e429945358b7214d2244c5bb091112362dd848c89ab0f3c26a530d8b6a17222e2c5b50b89171e2da85c6a5ff0f4497f52fd8b7e4bf2096c5bf025947961e891e4a5bb0f5c96e52918c6e4a42950c1f125414aae32f92aa845b0334116528d87aa4a3294bc6cf252d49ce1ea9272a4db1854936524f83ea493a929c3c324a54a0e1ea928296330f2c58c52438086490a924c3d1249148d61e89234a4d316fc93452138b3a484a985c3d523c90fb61e883ec87d70f441f545618b7e15821f4c3d107d10fbe1e883ee87cf0f441f3444f87aa113a226c3d508994836103920c89db0f5c2764231840608c213fc20504fd0bce10382f285ef081c17b44f587ae13d2277c3d709dd103e1e9840e8a8f17042a345458b8215122a1c5c10a85482e065920a85f7081c17d42f5840e0bd217cc20705f110461e98410881b0f4c206440987a61022205c3d3081511461ea845088a70f5422944f387ae13ca29fc5c10a7d15062e085408bb316f42ec45698b7e15a22b2c5bf0ac9158e2df85628acf16fc2b345d78b7a175a2eac5bd0ba9176e2de85daa5ef0f4c97b52d787ae4b5a91ec5c124794876103921ca437011490d530982a64c1e46d880d92322032318c2310c620b22982c0fb02554c0e01e83dc91972384465486192322182980c80512194bfe30f83eea5fb05d409652fb80b610ca97cc7c30586078a97bc05b0c6e104297ac0cd019600a21eec3c907b94bce2cf85d8a3e305cc8f852f1859e0b4451852efa5de140c27f8f54a5df3ddc285916c89e30f5c27852ed83d6238c0c5881d90ea20722a6c1630e8e132c2a64ff98e9e0e42787cf0f1ff23c1c27e8ffc8b9b16d42e652eba2e23dfc28391d0a5d3236c48bc919122d4b9e2da81eb0b0a17221abc35714ea0d64594435786c20d5c54752e58f661ee43ca44f18d9e13c296fd2df15414b8e0b480a703654b862e0871b080a151289fcf4f227e140488e44f1820a13c2424c87310914b7e59f835517dd4b7607d84f2a5b7408427c8ffaa5b30bec014827b02e60e5296bc5bf0b8213b296ac6350c621f0a969c27107210b9e10082e6a5a31404713502387ae03ec2784f138e9e0e4a787d0231e1e13e478950238a0e140481152cf87ae13c2966c627009a193c03792cb91ea1fde46a87f6a59317a410e87f111dd4b1e3a78394a58b05ac0dc40e783e602b407352c38c1a193a960c1ff00ea09a295fc2c7257b1a7c34e860484df07fc03a826ea57310442195155a57245c420f9154a573109420c9190a56f4adc95c8ed108be3bda95cd2b72572117476a52bb884a18341ee52b988c64ade7718edf08ea3b2a95ac47108da116c8ae52b381b2036c6cd5209a4124acc5d98359178d4ace9048a84a5631ee43d8873a9d23095c11e8e90a55f37c411f8e58a55b1b043628396a2ef11942309176a55707fc03f826e90ff235443f52a981e200ec1918503247e4a9e91c811a900b235440248b98c3207ec45c88b311fa2474417890904220d8437352a58c3a1e3c37d480790e6201a908c63724214a8e08c818a845b1eec11682cca54316d43e884b70b951e7e05680a70f3e014c01447e58c2200c43f252378c2a19640ff8075246e49b294fd21f10514a7694287d30f854a6e0fb80baa5330b34045845090a324744285297820a13d2198c3c506614a563fa8878a5270f4c02a8410a5230cd4908528fa2c611e4772528d810e113a945c5c10d2e00a40b381e2a51316d42e58189250f236440ac92510294a163a587490c0902ee06480e8816f02dc00880baa507021c22852118406484293ad28322d249d48ac5283a506118422f8eeaa507468423c8ed8a5031d342ce879aa4ff057c2a7527588ce117c7665273810e114a934c75109be1592930c59d076e1e7292cc6650d21039606480e491bf)) (q (ReplayFast.packedGroup 6 0xbeaa38c6650d19497e92f8686a8df1b1417a546d803e04a23fdc7fb105951ae0d691e2a8d31b0c3c68700a8cf1e4c1de54658c421ccaa31c41f0c4e013420052398076046c91c8210a587105c31392c2a8c3146ca2fc0fb0251517610986e728b723f441754598d864b72a2bc3c30e8623a2a2acbb9073e2fda9aad35523dd514e1028203058d151e2748546a6e31b349b854518e120b841a9832ea89f1d0c3b7544d9e6e43f41918fd68e0700a497a8702a897188491a54498dde1bdc95e544785920b2c13a82230c0951163d98544a887199c346544183b215a2a1fc4c3086d4f360f880bf279a1732a1ec1770eb21592a1dc7d30de61cdaa1cc7d70e6d50de0f7806709664de2a1ac0c5018e00a2a19c5a128631f5c95d542f87664b1aa16c7d7098217728f4c7b523d20b2aa15c1f109661732a14c70d026a0ccaa13c1330e0e14caa12cff10492387aa11c591125950869fc80b8a83f20cc412541d9cb209248195289a5121dca496c3a51259506ea0d825704923f72a0dce0f049637423d5c8db11ba245c481872b0f561ab2471c5cd282e219643288e2a4af02141029256a833021405c540786b2501aa0bc35902621c241994e8985420a6c744541585420a6c73d54139d720a647ef4efba0660a6477d5205a40a504614d82991de5503e09f8546a81b1d0494c540b83de055aa04c7070e512dc6098813316e1501e09893fea80b059c0d94103a56e24bc8ae8479235903fe08180ff03c5500e8d48ef308c245ca583c5870b1215bc5834ab18d0a1a0c558540189b214fa8efd1df22dd2c062c385890b022c029ffc7cf26bb07bc9ae53fd801e006405c53fb83ea16842eb53f982d6078a9fbc16b07294e060339380a7eb087c16653b5826a4ed29f9c1a124054fc69e391eca6fb0ed49be4c898e8e4caa52dc4ab092631b252bcc8914ae12ac52d53ef82d63c4a644c4ad095e32229f6c6c50dfd4fae0af857925454e1e0b59386a7d304d438681cf10c60cc29f3c0cd04520b2a9f2c4d90a8503460ae83c303d24f940c380d101aa2044406814ea7cb205c409880d0fde034c0a753cfa79e05c417953e38c3a1bea10ec04b04394f861568692a7bf0b140ef834aa79f48749e782f4a7bb19bc13f53db838e0de29ecc11103ce062a9ebc1eb09564d9a9eac7410edd4f4e0ab880f10c54f46434880aa65f4cbc0c853cf8d9a15929e6c48b2797229446e53c985c2494a9e1c58303de4f0a9dfc135277d4f1e07c82f2a78b04fc2a253c3a61a4f06944876ca77f16e41e1870d05c20cc4477c86511dd4a663e59298a77b0b2c110822906d54eee97a82caa7730f5c1ea8562a76f1b1495253b58e1a0cc29d3c4b3274d22a600d8122903f207c45453b38f661ed49d553b1903a063240dc81b10d924b60ae8743125a06329d7cee7053240629d6c04101614ea610f82c7058a1efc9d453ab843e0b2c9d4c1df06914e9e1a8935ea74b085413153a380864bfa9d0d1471e8e142c88a539f83b603a23f0c1f70faa1f82983c1eb02264c1c973539d82da165c0dc539b81f204a29ccc1f70faa17729cbc5ed0bf61bfa6f6ce451bb608ec6f65395919e23629c9d35507b94e460ea85dca71f1eec99b538d9186235c2e6538b84520bac01453178faa4c5a9c4c1f3015a038a9c3c271258d4e16054928aa707099c9b0c15d26c105a60b3816900514d861d29360a70304c40ab537f919e22829bec16b258d4dee0b3811f036d4de62e69307a60e05629bbc7b30f721e6a9bac7d50e9e1e6a9b9c7170f854dc636487c2a6df23cc415536582d64d929b6c74d0b2a1e6a925c71f24954dae10f82c6a6d30abc05b53678b161f2c2e5536584e24cdc9b1c7bb07294d863a183789d330a6474c535f83e2019c9aec5cd260e055a9adc04307d14d6610a825ea6af0b14165869d04fd4d564198880a6a716542ec53518e8e10ec2a7534f84ea19ca9a6c0ab01c94d2e90a8348a6931d642b45347856203929a2c0ab014a00a29a1c3f30e1a04d429a53158d364c529a0c5ef05ed4cfe02080b2a6771d4c99d533d818e03a299dc16f05e20e5a99cc0c9266f09c41645335a43a0e5a999c1272663044c7c0531d8cfe1f242c8815f0e8210ec3b7931d0a9d4cbe40b880d02a524b63b7881d903a24b2996c2a71d314cae0b1854ea5334a642e553298c3e0f9a993c1f50bb94c960b68566a6471a6c24553218c6e103a98fc7410a9d4c76439892aa63705dc3ac8566a633032416453178b464aea98ac0bf09154c4e0ae818ca6231d342b352f38d360fcc24652df83ee176296cc4bb259b07dc2ee52bb83ea176295cc7fd103121f63f4887ca553231c29952998ede4a2648588d8a4ff212441252778266054a938c7eb104549be0e788eca4d71d0448852658f96162c986486f90de238a922c1050d9e0be291fc00f003604aa91bc20725b11e7e020879ea45b0f5495c4631840618c28bbc41f259922e618c88b8a0ab07ac944493987aa4a6247dc03111f517263e785c8926f184493849358c324992499c359245924c62de92f28a9b16dc2a6492f88ce45da492c0332575248e1ab92de923f07ec954491d854e48da48cc65f24dd24462db927e920b00ec91f48e18c3249aa46ac1fb20a9234e3e9924490eb183c93b420b83f6082a135c1ff04d509b60ff826c88970f3422545cb8b6a) (q (ReplayFast.packedGroup 6 0x114a16ec6190646140c16e43e5a6de47ba1f1c043008a188430f83e307ca003400885e90a061d7c77a47dd876e0af23afc0110bd21d7c28191da8ebf00442f485030bda114423391aa8bd339ac2f485ed08a23d8a31fc16d0ad117a62338f80801b17bc2f686070bd600ac0098011001e0f3c2649507001a17a431f8e711cba39cc0fd86b30fba20a4417921f11fa24d4732829b08a239a432b88270c4e399c207852f0ebe39843f38e5f255648f41b882fa8fcf17bc009837d247a0bea3eec2510bde181c3ee949523de3994730828f0cf6397a31fc63f1f011d7e12886b301e6525ca4a467b86fa0be231fc5ef0bda181c2f5863f1e2219ec23384511ed519ee12882a723de20ac479882903f60f3c359845108ce19ec2648f5d081e1c9691e82f68c7f17b4303863f10521c9412894d88e4b119c2288f0a8c7f17b431f467b8c4e107c41386770c9918fe79588b329da119c2a484531ec517a62f785ed079e371c6d78dc91b2e1acc2f4926d105220bc90f88b311fa24d46dc863f1b6a53b42a4845308ce36fa31fc2f906e20df4a888db28bd307ec2f78607061a0c7c18c8db51b7236dc17b82f9066a0dc41be8db11b6618a432c927f2a2100362f686070bd600ac0098011001e38fc0068ddd0d6603c41e781fb06461c946d6863f09a613542978549081e114c6d08da30c4e195c2a585e91b5223f440186e924821d743f6463f864607ec45e87e9116620cc48488d5120a1ba4373863f0cf617a2392ce5106460b7635980f124da20a4418882f1166201447e84d524821ba449b854902f21d742d78e4c801b1acc07885ef0bda181c73a800d05ba0c8c1288211105220c441788b3100a23f426a92410dd215240bc81810eba114c2d791d308ce469216ec6b301e217b430385eb079e40a43928201061e0b7440288bb2482262402680990fd51c962f6846708a23f0233cc627083e01341ff42dd85ba2004459950e85bb243435986e70e4a1c9c81486e90ebe271407883cf2482046c0bd81432a1a1fa47e2885504020b9c17482dd0c7e19e42f442dd907a0b741bcc6290096086a16ec84f0666217c43483790cb20a5403a85e90fce18ec02f82dc801b181c2f59485001a08cc12c82450fe23f7c9648f9e8fe317b49a0824504b21fc24e2c32124c605fc486880524811fc623384511faa0cd47cb400d8bd6181ca4286b301e217bc2f683cf001a0c8418d82f705f21fc444688bd11ee134c26a852f0a92103c2298f910c4e107c02683ff0c9a271421d88250cee404a7c8d00908ce40123f8c371065621243f8821d1f220cd47ef8fcf2a220df47d14f9186e23e7ca888f9506fa3e42a88c659052a09ba4c4c4d30a5e103c803400d8c0e521407885ed079e543c45e88072482046c5e5806113120264006550f8d6603c4a86c4d50a92114c8148467201d521607883cf03f60c8c1289484aa0b107c8c94e758d6603c41e795051cea3a141288211105220c441788b3100a23f426a92410dd215240bc875d0afe5432964c33504610876314821c9ceb0c8c190831b05ee0be47458e7d1cf60cac19a837d1cea39dc0fe8629048a012c32c92c8aa0b541418783231cf1541612b86b31de63a147549505042253b4418882f0a92201447e92410dd224dc0bc875d2a1b16bc7774e3f9c7e3bd2a84c627083e193a71fce3f23b55216a4282109c7f17b4008950908ce114471f5509a0560a9c233802b04a2181c8f788310fee20a42f59509083e46aca7f9194aa1303c412881fb0056003c1e79509009a10348ca5509aa121f6aa85c33505ed542604b806ca90b20c4402811b17960184a4255079efe4764078860700561acc8eb90271de207ec15383232a0a241426a8831105e152440288fd24821ba449b81790eba16bc8e855058646540e0fd88bd116620cc48489050d0a1ba2953d2a724d9540604780910729503e38f940ea9ff17b42f5840d00321142a7ec03f0425367e01b80311b3d53ee10d82d91073213441c54f9808204aca7bc01f017153d611a91eea9e7154c96e54f1803e02d2a76c0f329d953be3c883bca9db1af426a54eb8f1a53a630e8700a8d31874a3454e78bda17ec37c54e58a961352a71c7f11101538690c821aa9bf006405a54dd8026007c05954db8f261a52931c5030d66498aa6cc2a723dd535631394d4a9af01b4965864ca9ab106ca69c6ab0c995346478864ca99f189c32654cd8d864b3aa65c6c30c0953260d580b8a98f2f941ac8c10a52b00cc1ee929500d953164458822a987197c93f92aaa98302643ed54bf86b22db2a5ec5f50d2952ee2fa868ca973229446454b78c3a1be4a5ac5fb0d1952ce0999409245f48bc0a954b18cca4a0aa57c61d0f1a1be2a56c04d00dd52ae3938bc6a953187434654a78bf61beaa52c6c301f6146c96754a3801e006c09454a18cf2209aa4fd39304215276026814b00dd526e0d882b4a933189c20f882b11e6496aa4bd48309a55256018830d11a9524e32c8826a923004c1f7548f8bea1142a46c7e91111522e30c830d042120d641a91eea9130ddc95547df910a1f7aa43c0cf0981521641488310fb6201404c811ca90722ec41854818fd620c2a3fc66524e551f600c80b2a8f74e4c10943fb8c4e0feaa3cc55324e551d63109474a8ef203c0a946e5905e23f437254758a3a4792a39c1050d9e) (ReplayFast.packedGroup 6 0x49f22d5c1af0b7a16fc29085aa9f47199c13f4d478d8a1484a754d2f9a7a11846ae45a78b7a16fc28e85a703b933e62e086290c4e33e497b8d46903f207c245485ba8ee216a67bc5c10c52189c67b92f71a5d12fe25f8d6c9f2f0a646774cfd8b8233f497b8d4c9a9f011497f4cff8b8218a43138cff25ee353a7c8c8551ae93dae3078f5d806e084a73acd8308ca3572739c6c51cd303e417c4d179a420c1467c8d171a220cd441f4e658c3a397e3c7884e9caf186ca7e467b8d8a19ea71fc5bf2519214648b88ea83bb51d42de81d703ba16fc90d88508b4f1e442d34e2d80a218b41ff49378d6624dc9204df7a5d21caa6f9d3092619375e3de87b70b7a16fc2d385a903621e5a6e3c4ef25ae36f62f794909b73145c42a4db38bd652f26d8c78d0b7a16fc29085a69b47187c9874d978b7a16fc2d34c9d8b7e17a604885e88b571e442d54a4b8d8a0be2061c5bf089e113400885ed07dd030606080c30fb528ee1be83ba8dcf17042df86e6938b0df41dc4937a6021ba2490c5bd0b82248452584931475248625685bd0b82125c630472d8e5a4ba42e24071906a01c248fc4130b8236246508425083e34f46a6840b0812003c2f583ea91870cd41b247e78b8216fc3f348558d864b5a428c1b30b511f9e07d84ee8dcf0f5c94b462b8b7e1726332844c85d31f2c3b942e78eb205dc1ca42dd856202da137c6bb0e860ba20bec20304b905ee02d932081e716d42c186d90b924ba4394409984ae496a027cddd0132394c35982dd09ee00ac0fd861901e6215419187ed04de0b7c0be804f051a24144148831105e487c459880511fa135492086e90dce05ec0c087c70e821dbc495892110e6219ca44854e82fb0c8c35984f7002249b441488b309aa152422984671c6d013e01580f31ca6186416e84f710aa1fb419181fb0d660f3c1738905123e20a4418882f1166201447e84d509a6490437486e70b6e04cc0be817b03021f1c3a087070ede249c49588c710e614d42a780770fd6013c64e81ce85cf09bc01580f31ca6186416e84f710aa1fb404c8011050237d413f837d1c3109be0798e530c320b7442a832301321acc1f1801104de0a04153828d09ee37fc6fa827f06e20ba442889090dd21d7434a8e5084df00ac30c84f7064607ec3598905123e20a4418882f24322144459880511fa135426992410dd21b9c2db813302fa1d043e387071bfe0ba417383c306b248cc0ab880910ba230c47494290a6a18ac11d821780a2086a079c04501e50266022809901e703c46e1409985ba394c07985fb0caa1acc1f084f7008a00ac009800f079e02646d78dbf03f6186403b893710521f9c6d6831f06320be417b8db91b6e0dc41be83351b6636c4146826f23de530c42382170fd524de2fa8655079e22cc41387db09a614bc1fc89368fcf49b41098dc7051a199c6d940999bba394c30c82dd01320c3c10086550d6613dc01583cf0532241448f8829106220bc42888b3104e201447e82e709a6490437486e706b2365c0be87c70c4e48ca04cc7e71bba186404c89c501e6195435984f700560f3c45e882509a6365c31383f91b4624141468e590cce37e26d1c8290fb601dc71d4d9787c2003c2fa852f081e38c23f3cddd0132271441987e6938b07ec0ff8de30cce373204cc09903f6377204cc6110caa1acc1e789c50132209a4e2cd97005618444e285fb002620a46d08dcd1b9e19ec6e94da1854e241204cc02b01e617d435983e109ee003c1e788b309a614bc20780991b421f6a04cc0771bb20c8c04c89889b430fe42338e2c9b2f195414a8da1052a01d40ff802b0c2217ec32a86b307c213dc009800f105224146cb8dce9b4301d448ed21f04d903ce2fd86550d660f8427b80450056004c00786650ce203cc48e8daf1bc637340788611052a07fc03a8d979b46365a48ec00f002600ac02284f707c2368433886651b7a03c46e3891d1b6503ce0228ddd1b7a03cc0788db49b7b13dc30c800f002600ac02283e11b421acc33286711b7a07ec32a83cf1052209c45985f509a614bc2078dd7123a37d26ebcdfb1c6a01d41fc87da9b7b49b4109828d1bf5368e2fa8655079e211c42288bb0fd6239c269852f07f2368a6d0cda11b5b36b4186830f1b5d36b66da83231b9d368633886650bf617d435983cf05f20bdc1b88da11b5e378c6e680f1063607fc03a95111ba2211c19a88bb0fd6372c26980510a5e368e2078dd69b4319c4332865503f60c8c30c83191b8e36cc6db9511066a21146d888e70c5237126cbc26f06e20be23f6c2a30fd9262691d926c926f103c6de493586fa0cd417942dd85ba2152486d48d099d21560228dc2890f1e4c42742dd85ba121c7294803864205fc9204487890e3772400c74d0ac1121e28186b301e20f8c01581fb064618642438855248220044018805116620bc48684d5120a1ba4140828d0eba1a5433386651bee152c6f94855890e0604726484f8cce0ab434a448783f600ac24387e68fe3199c34844878c320c8c28186b301e2121a3f6c31d02fe48ec109475f8cca114216ec02b0022394c6ee86190646140c35980f105ba1d7c72b87ed090f20a4418882f1166201447e84d52482121c37447ed83f61f9e14c89048ebf0c8c0fd85030d6603c40c092411002200c459882f09aa24142a4854b051a38f46fd85e98ce2)))) (q (q (ReplayFast.packedGroup 6 0x338a9c3c03729b1100630684009b4307ec6d04803806a200a8f4c0cd23d14d961d89364a6a3058c9a852f389364bca96bc29525ad4d9e28994689c5f04ec71750058062401210ec2450439367e01f8d9e8a8f1c5c2a3534187664e1a990c1f5273924960f5936692331f5449843c9879224920ffc1ff123124160fd8904a607146ca2c52138b7e484a980c3c102d60e5a2f3c5030bcd4bfea0d824704aa378296bc0750cb209b2955c55308a5101e30186010d2e00a42038544a52f480c095527f8e3e4f12198c709066149f61d8923b84e20b9a8c4c08501020b228bbc5cb279612328abc7d10cfe4a249eb5153803e004c07081a7016543160b68564a14b07d42eb4f9183b2074c0da4f618cd2114a73ac62f0819397e3df85c1027a1514719c05503c538be112834884a7094ca0d4e259c4a036c06c8da69c4b390406a8ee49c43388479583051e21388618e83071f8936560f980c703c535fe1698b74882b388420a8d95083e35fa20ace21082a389420d8e289c4338846ca8e2f1afd388620a8e209c5f365421391529aff35fc8b34d95884636526ebc6290435371e6e3830b064642d26e3cf75061a3ca26dccdb9061a0c2c7b04db99e4a0c8c8524db19b6243141918f2c9b630c341858f8c9b2b109420c91889aff109c20e9156882b105472284171c5d105621084151c6535e69b882f895ff2bfc23a845f22592bfe88b8463222129be537811715fd35862c28f7c9ab335646b08bbd02222a5a6b0c11902262a126acca6515a2045c5724579899615e47bc4d399a7215cc576849f15c534e660c849f187134ce17083249a4319c4048859d08a534767b7901906464702688c0bf09461a6c2464d05810a09fa646c7b50f761e52460c7d30e6522ee2b792a090a3057c3fc482383d6062a3fcc1eb03191ade3e794088d4317042df8d830a22371a2f3c03b064624da2a5c7cf03de4e34a134401882e4c0a061c0c3080232fc2d38d8308ca3574315847b1b19100606180430c420fbc200860f19dd10060618cfd1c7e35746dc8d750bce0f2c64e84010d72196c41181fb19dd1006061852319aa33f4a3a8d831c7e35746dc8d750a963284017804d2896104c2f388f5106203c427b8c8d0da632742d986b709aa22f445a82570ff22214327864d293a100438387cd0e521a8442846b79b7235d435c86b70bc6148c66a8c8d0da632742d9944b0826328401782570c9e19343e686a111d6245c39488c119dd179e0618db91aea148c66a80f109ee51d46c18e3f1aba33f445d8d050bce34446c6944b08261fdc71f8d5d00860f2c650804d005e095c3f5806d00e601fc0678d0b1a2f0abc05a4d119c7e118c6ae4d0581e25392681d28d1ab9030e0618cfd1cea08640ee8d3d197e363471f845f1ab933fe36184f4818734f40618cfd1cea183401e83dd10f223cc67f8c9d0c9a092c6774cff9a7a33fc6c186a51b1a11743158d5c99ff1f040f086a51b1a18743c6868d19f3199c1644ca78b7a130a64dc6c52a15291e36286fa91ef00ec91d821091830c5c108485598ba31d42508a468a1b17bc00983ec899b4e8c6eb444783f6241494f8918821f09c4a1740c38186043c69e850b1b21043e08784f71f21043e06185011a79030e67e810f09ee17bc96b862119f2187c6eb80c2821f13dc67e85c10b7e21548f280c3292213ba061c0c31936140c2d38ca6818704248f084f701860f64677804d083e15ac1e58c9d03f6183c1288cff295a45dc3f987f90fea489447b882b0cf210043268ce30e0e1f341918317021e1ca43ed891b118214342668827088e357267fc2510c1e07ec08b810d042220a43ed8d5d00ee32fa67cccf91b2a140c6bc4cf98a1213f46bf4cf38cf2222c418485589ee33cc42a8d830a123642679cd8309fa35d2673c62123c9338e1288210995b00ec08d48818436213e90c87f28fcf17ec2f78694887b00fca4f421999aa07742df8219195a51fc90d8db119ce338c22e8cf28433335410c8db11b05086621e8d890c1e33540ee85bf24fe32fca3f87e719fe33e4699803f09f20f7443b888110f2486441988f31a06213c68b8d2104760c14688883f06560862427c5bf28fe18743c78875109e3412681ccf90c1e093c17f83110c9e34446908723276d1f9e2df947f0ad61f9c6ac8d3899ff49fc22e8d3c99ef1fe4446443d99aa362421e8cff0e46183c30e921b19ee092c32788f71066083414b82831a3a397c6814cff887a1c8c66a81dd1b1216fc65f947f049600fc3078211105623cc3278cf91b62117467f4d599af211746ac443da4fa36243078cd50fce18740ee85bf24fe32fca3f8d3d079200fc1088829106221fc1ee84f71b621bfc357843d08ba13e46ac443d8c1e07ec67f8d61087a209a3f3c51b0fcd49fe90d8cd4a4fb092c6c4526d866a0bd2220c61f246910f62df8441087a2f3a8d5c60f0496534a73ac4171a79365e0ee8cbe9acf07fc30494929a8b0bdc1cb4d2f8a262152371c7610dc53276314862719f923ee00f812a8f7b007c09147b7809623ea0eec1dd193a1f040f082c883bb39d466a926d1a5e49f46b391ab0f7a1edc6cb879703ba35128d5c5bd0b7e46aa93ec4671ab934be28f8d2ea4db368c697525d9066490292dc0f90245490601b860f05324972919c223059546ae0d785a89a8b11846a250058c1e) (ReplayFast.packedGroup 6 0x70c34b8158837f19fc8a24191a07e4d5a0c7c18f037e0642adcc03b23dd56de06485f103e6028c05481c106c956ce33f86ac83831f0490a93f903c64d5c0b3822900510566ad9848c82ab05640e08154ab6b071c0c555b387e21512ad8c1050a4d56be3dd87c10f6a1efcaa192f8ab5b162c49292870321539616794e5170156ae97b9293058956a620680cd0589569e5e98a1709422f82ad2c2d31451568e62295a185a628ca886d2090249375e90c8dd6a1f7443487d86a521f1567e02d8e74ab3b2ccc24f8b3aab37094c59e5599965229d41a88b20ab2f2d342498b54ab2b2cf41b08a9ea07f015c118423f847a383c11f8de8847b095c11e903eab2740cc6f18425200137d68aa8df4ab232cfc1688c44ab1b5634ac848399bae20e416d500b80a2375a7dfc30f1dfd3c268058f09061e3efaac7d2bb0985558e60782d31449511e8008e8b08c2404a150c2a11cfd29de5918a7702222ada5a9ca7916ae511c5aa8b532a4b07bc9ce42cf859e4bc416989f2aa0f377480b84231ff53ece60782d116610a16ab18fb305094abe61f849318393ece7d9825e9d2354943114dcd82ee0e5a142d5552ac60a142f68b3d1b9a0b0491492af05421a147488c471a0a02141da80b90086188c3c8902e98b31a1462c502faa0e404c800845d205d4abe95790329b9b373412b958f2065557e60e8499187d550e02b955e9f670b047d7d02905123eba748ce911b313ea66e6954305123ecc20f8fa8ab233ed41438e8aab1f0a247d9553b819654ea8f3c6290e7a479c3264dcd9bc60a246e6558d85420a2473b558b9b5a379252ad589147f28fc2498a54ab1330742508c3eab0f40741448faca3eb47d42488a3ea3eb127460e485b8f761ed4a9547e3822e3e0a0e7d573022e216a0b2cc3f183a31140f880bf09421f3c24693cb0b99045672791f51c4d03b636d87c7017e16ec0f687291236244c40788a7039e515c474815302ae122c076807d0e82044408a805f02ca1f8aac2c37f05f1465e1f99196aaf707bcabd558382624e9aabdc70902621f3cabd42cf859e4bc44fc55818d06027c21d8ee294274c74509557b8b9a236c4068861122e55eaa42c02f2909222e3e0841125260064445557b8662054c18787289ee355ec7b84881910201b2abfd1551c9d55f68dc86a5237555ee35586a71f153dc67b986a51ee155e6064957783e655d625e80e8aae7045c36f8328aae307dc25e556f8c963f7297fc7b50f7e1cea129c25325fd55b63e386db0e5149be384813124dd3e6e813823f1f3555ae1be834aaad31f3cab3c1ef0b99559610f8368aac755545c0556186b62c4a933c0db092a280a423c7f7108d2c6648c812681630104058488b80b24d5c93382c4906f39d42048019019a397c9ab83830589086e41b821a907b20f44458b18aabf0ce41184b958cfe2e52aa8d55f0d4e5542aafd0330d564072aaec6230de20da2aadc7b50f7e1ccc1b4555980b61032aabc083033202e2a92c0432a49555681486a5204d550e81995431bc5554e6bf8a00aaa31a9480d554f9bba3fec20c9006aa9b013494a554b96ee2dd41f98b7aaa930d54589554789764a6aaa2c02f1ba9550e20f9008aa830d84589553f80e611425b5c67f16d554f60d78126aa7702141625539822254de98485ccaa6b0fcc29a55338b9a045c9845531a43e07faa97c1df01c554b6965806caa57167c3ca5529a5064682a92c7bb0f6a087c160951f0f2a06c41dc95250171549e39391daaa4b007c0418d44aa3f0b043dd87c10f6a1efc1dd83c102d60694a8f92f8aa471684261552182ba4152058c1ab0246007c058532f83ce4cbaa8fcb1d072d54760d880b6aa372ddc5be95198af646b621d91acaa2f1ed43df8732a55f095c9574285850a409aa8ac21f0691544e5ae835f14f92b2e08b8acaaa1f0324071550d8e121caaa83d5071ffa118c7fa550788be11d48085421801e0164a1042cf859e2cf2a7ec68105a22d02a76c4a1173953964ff82d516254ba697485cca9b32e0433f8b84a9a7032416254d191ba240c35654c3988a2f141af8a9ea97b311c62286db1789527e36d91daa93b2d745b9839f17090a16142902929220a7c1448fa529330b0412f54979d7e117c75e5495816a02e4a49c0c903e603a2a48c6a5170151dea3b8ff508ce39faa3bc47908be3a02a06c4611d8d4fa604280b4a7af06b4a7c4f9f83a2076c0714b1d81fa0bda142c2850d4a2c7411f8b81053e0a247ca82c11f492c762f687bb0f6a516458e879727ae0a7c14486211fc63e9422f8d0528ee3f9a142d3e91fe2181c3dd87b516260a147da82c11f3e18a4a0687970c4240046f184250e7a522490c82d329a152260198425290b012c427c73d109e01b2a06d40d1fe151de3dd950108a151a60f981b2a8b32c74a23c68516ad50365a083a916414fa612b8de2a7af4f5c14f829d1d154f5e73e82a11fe14f360f980e285f717bc2f583352592006c17d479f84061e7a49bc503126d262601b8988a54f00dc9534703a8a61c0a9e2d2bd288d4f0e2dc93e8a6f307bc9bc53bd819a4ef29c5c2072715101e38b84068dc7184437152638642498a3f6c0370fd903ce3e380f28133182404c53b78c2652629cec57128193bee25093cc9d133a2477d538d8f964f0a9c0c1ed27014d7e259935e90a315cc4284ce38c1e)) (q (ReplayFast.packedGroup 6 0x1fdc197906f1d3a37e4215803701aa01b4026905e86e747bc9c380311b550cbe96b81ff04da54fc770405f846609a412f82c1043e2db410a8265069a017c4ff83df16f218841ec8b77092a181c34c80bf2a2e2e0c3e6870906e620a490f832f20e90dce10691ef0dbe00dc77e432f878a16ec0ff848b11462284452886111361ebc197848106e64b0202fcb770466097c1608495043e2db410a826503f6181c6cf862323de20a441889ff0d32017c6df80d51d3d017e4be8b77017e487c1e2834d0b76181c0ff848b1146227c452886111fe017c5c187cd0e121ab43d7832f0c76197435d882680bf2ddc05f81ff0916228c406897d078a0d342dd86f516ba29f45bc8117026207b402f814e84d309a4aa982330c0e097c16086590d4a1304774906f270e4a7c96b465984be088473a84c11c8e470c20f918a893b2ddc5bd83f31a2109a65018b8709462802005c26900160a14141829b052e05643da825f0582416c05b951d034a563c83885db14a909a6005828502b20b4c513828305360a5c2f687bb04be0b0482d80b7250654740cc90690876159c516400b82b21274142800b1701034e92f882c8017097c11985ed058221d406986a5001602dc261928320ce117c82e862107be545c83c8b79262e2e0c36c8b848017034c352823304be0b0443a821f04ca17b432c9283091e2db4303869914fa002c71d81ff243e20a48f7803f06d209a4714400b82620f140fd803123de20a4418921f03fe09b46b1800b00be27fa069c23304be0b0443a87bb0f6a034c05b84c3257654740cd85a320b60e54a4e40d38466097c1608875043e09942f69283091e2db4303869914fa1fac01880d323de46bca9888288fd7181c71e81ff243e20a48f7803f06d238ac134c6212a2d034e09883c503f600c480288291062487c0ff8d6513fe25f402fc1ff03da017c0698b77103e01ec3f5816104d121d67b3904110ea41c2820c6ab24ce39627b3c5ed0c0e1a9c6f8c6a51c8a41bc01891ef1052487c0ff9283233d21d62f68e47238600c443a8829243e07fca94449d850a056424e8f6705060a6c260956323ea37c27b3c49d2ac60a14141829b02b20b4c513849b098237c6a4c90709507485c06e42178c5a085a24ecdf1140e2e442608b9d150612740338e409be313046f881589bf70e641c94df1aaa637c45c186452372280e25a849b140537c6aa987b50f7e097c1108e7528ca10526e4c85d06652376080958482b305649028b8102b253941428b13048e092c12488dd1b91240e8eb8ef108f245c246ecb77092a03242f687bb0f6a1a64071954703ca07cc5bf8a7d15921f442c493070b962de446e89030d5a19fc5c286f70f2a16642268b7d087638da6e4d4e502b236b60648b5381c655c4072488187b645ca41bc3f30c8a46620acc28502b220dc1688dc890a3057c9d893d4906f53940ac8285052e0a6c1418851228a17b4941888103ee17acaa38b3116a6534c41b80850172010c72891730832464a5a9c5eb042a0b04aac8dbf1117418420f907691032ccc0fb80c90be217ac3dd87c10f6a028c05481c1032206640d88b4103c6176c2b3903f0d2e12ec59c888b166e2cc42bd919690a3056414294e511022d4c4288dad1b9308245e24dbf9bf60b046f84dad850a53940ac888116a62cf4428c29b052e02542f687bb05a2567459d8ab50fa207ac94185890b96236440a889b10a206342428b3902b60f642b386230da61e448ab8b4096a70a0c14d829720b60b040429047046a2cf406786992b3a2cec55a87d103d6387c5a9856b0b9602e446e80431206446ca4486ac96a71eec3da879b2296162c5a04901ab3a565a440d4e502b20324142828305360a5c2f885ed0bd61eec3e081f3014602a40e09283110256dc0c881990362078c2b3903f12022d4c123823520812d4e5a68b5509262d4a480c2d116762ccc53a8b411672127ca924881815207cc06480cf0be217bc2f687bb0f82416c1608d05208e4fe40b58235072603f491b804900b2449cabc8e1f0c5a104c01888808e5b36b46e4830b1c0105661428b13048e0564a0d4191819217c42f587c103e6028c0548199076a078c0e08190877f1ed42ec4159970205641428b13049208d412594e50bda2ddc39695b715920efc9418b5d120216542cf8b7d16f24f5c21d81191b7d24063dd87b50f2a1bdc5bc858f1ca90efe564839916ee07dc2f58b85077e19fc98e8b7d02ee56bc6f8472d96262ddc0ac8285049617b43dd87b50e5a2e143cb879b25062d7437b85950b462de49eb8b7d1592046421d8f668e5b53941428b13049605640fb8249046a091c3968ac916ee17b448083a516e64a0c33f8df11c7a0b0421d82e716f9240633f94248e5b1f245bb80c90be217b43e08699014602a40e0928316da19fc24a86ad12022184a148b7b0d2e078c0cd816d2a3505661428b130496091ca728159170202542f687bb16fe1f445bb849f0e5a0e64adb8ac903d64a0c2c485cb11b220540c787f910a2056c5be85670b322d7408c8b788e5b2ddc24f87d10f761ed43cb879b0da61bc42b5872d170505661428b1329ca2e0411a824b048e17c45bf8b8502b22b2434c8b77093e1f4449288dd120656ca0accb77093e1f4406486990f7e07cc05180a903822db433f85870d5a2404483886111be229ca1485cb16f6) (q (ReplayFast.packedGroup 6 0x49427d7d0751f5d499e3a0815f0eda207640e818aa4bf1b845e35251a0e20a0c80e43758e860dd23b5c6db0ed53ea67d4907585060a6c83a52378e4e46e2917c249204d228e3e386d9114546be04f83ad022646ba903d2072b19485e2ce93249c6b019c71a51fda45e1ca28fac09f022246be3428591031e20743b9506f822241ba82ec35f0f9e41728cbc7cf0b99455e98485c6a2ab04fc1a5507982220eac492858b11b62364406881502a2071c411507784923c52837c3ab2b5941a66d88db9083e1cb2833c1350a652bf62c5892507564a2256cd06715fa2b62833c11102262f6257ec11715f92b2e8338acb158d419e088811316c1055e098880d122e055c12b950ca0c35214a9b505d874e417282fc4c31b8d41760f785cd11b22054088953726f2071c06a8186a0834bb42e54f67843e0972704c1ef03da27da41ec257049220f26d8cdb1107b382441e90349b8f371c80f8f0d061e3f0a67bc04d28c633dc036472d8e5a562a3b5c76b0f4a1ca241ec30f06463f220acc4b102b1085e41e82169e1304c43e6940728161aac407c80f12365432477c3c50e1a23bca144e9d822229ba748c1d10ac9396e2ba843b22b9391614b829d1d0923261f982851c6a23240e188a5091938d6099828524a2055a714c7b525b137e62cf852c9b934c5c3494a03827213ca45fcf551ebe105c7bf47f987e249fa287c64523710a160998e5a83233ffc1248e288017002c74881911bf22cf45c095912b2a0dbca0d41e59c8a095c1258dda832337e4a7287f929a60324005861d0bda17ac3e087b50f7e0794168819103ee551ca878b312a7634146e482850e665642142c61f050906460f282d11bf253943fc94d30016187433a87b50f7e567459d869324521ccc59f87d11666534c06485f30be217b43dd87c10d3229d40f78a031c8e236c46c880d10c222fc40a889b0a1e2ad40f9950f2a763414054819127f205ac0e08f13025e2ca449182df0661143e0f7809f0b12120c74e843b16562ce40bb85670ad216642648b350226415428781c70e4e054a0f2c00b0c3a1ed43df87331bf253943fc94d30192002c30f85ed0bd61f040f281f72a8e543ca9d8d051e123726a10840c83cb37e45c187cd1626191c5bb94e50016187433a869903ca2dfa3fcc00b0c3a1ed43df87331bf253946e49547001638d416895912b3a2cec34987f914e93a760f583a126251fe63e68b330582085406485f30be21eec72c81ef1652391c46c881511361fe455a81f32a1e02a405181c08ff319d404f8589090610e421d8b391d3a056c0bb87f907422caa74ec5670f2616641ca8b351656044ca904e359bf253946e495470016187433a869916262e0c5bb8b7f0c8e1f340f2c49f0d5a241c46f869316ee127c2f987bb0f6a1a645018e3503ca07ac2b5950f159206443cc4e45a03609247224dc98582002c30e87b50f7e567c3998df929ca002c30f87b51d3a07dc3498f091f660b44ac886451262372459a4f0996262dd4324957e9d3b37e4a72800b0cea1a64abc8f091f660b44ac8959d16762ad43228e9c9e132c4c5ba8b7716fe2b24324849b1d3b07ac5014e918c3a545a72dc3f30e0e14d272cc1ef11c5391e3e885cc9c7704c40a94e358fa21712704cdb11e2936e66dc8f089b930f6c82e82831ffd20266e488089bf3002c12f821f0c3a1ed43df87331b370da41324ba796fe29f40f78a7d16fe2db45bb8b830fa2127c4714115a2aa0452142c6452afd05663228a0280172e9c2f98159050a002c141829b052e17bc12f8d9b05821bc49038e9120b537c69018140974f2e9c2f9815904be17ccab281589b7f126c60d4dab8712078a6cdc28305360a5c160821f240e547c82d4ba78be609940ac4b878962281624f8c0494071f44a6885cc8017002c5c048a38b1a1dca240c587174d01c612f956504c9002e2f981590902002c14288a30c0e08cc067841300e2260672786a51ca101c601880709147228c50289811405281635386ab1cb1280e2f9800b0902551c5bf49818be6056412f8265043e0d343e8935d11ff04c45b648a38be60a140058159019e08cc303803123de20b442682d6911704040f1487582621f449ae4845893e501a421d1fd1d723abc22f8eb0890312045c0465daaca097a240c481091e17cc00580c90cba2d4a3f5c45f1b364a0c70444818be6002c0ac828501ca4a6c24086d78d76126c2588b9a8d772e3c24f8b86880718b4201467782ee05bc279465d850a0564240800a8cb33944a8291d68903097c0678233090203842f692830bd6556410a86070f6a0b0432c86a50cba00c48f78829243e41cc0ff91a68cbb37e471d81ff243e20a48f7802b007e00ec7148dc507d212f428f85d88cb317b494181fb0c0e19744c086591b7e38d472c8e3d0cbe189c0ff8843243e2114479882911ce47bc01f8e2b0c42193c10686d71cb519762f692830c0e394401891ef1052487c32e81ff111519768d7841f2309196601891ef105220c490f87f700da013483081ff23091206067825f046617b43038221058239d46f891c31c8e462c02fc031200a107c026884080170a140059411050a0564005805f17010dce09f8348865f12c45024269a9c220a202fd205046617b43038b7704d2104c132825f043e0b0424a805f0d4a19fc33b8b852aba0dcc4148831243e) (ReplayFast.packedGroup 6 0x80c103834aa84b1a7434f87bf07ae232495e820306950ba60f787cb0b064c3446c890b11b621641d481170dc20ba414d83289be71f2c6f9542186c61cdaa08c0f928d550363c68694a7af0b9c2d453a582222f1a9aecb5f08762d92984cb7708762df28fec1310e1247f2979c1d30a853c263e581111e114a8e0ef80e88ff31f3c3fc5297894255ea83cc0d520f141863228a7ea017044c1ed8f54972707dc5c9804116a53e6e0ae839d254537ce0f781170b0637ca407c7bb0f6a1694377879481e707bc0794153901e054a40ec15f103a4f527c6cf8f0d4a3e32784c58b174d38d6330868e9baf080c1038344974b1eec3da8ba4975b491491e4ba783ce4c3446d88d9101a2054ada8152831707bc088818b038e455a5d2c797107b1984348483b8dbe3d02246c1ed1c690cce376951685af1f1c36c8728842f246c48988a710ba123410b833282af055c5c0426f827e0b5ca07415782ae09bc27b869d0d3e002c41e860110752e86897940d22352e7e00b802301712e4e3e0929684df09bc53e4b6f87562b224becf810d4a3dfa137c15716f2002c34f869d107a1ed43df873316ba1bac36281170d1e2e142c6867f23a63e0485f953d2aaa0c148a24157801609bc0ab954703ee1a743da897d0d222e0c5ba864516dd2dc626f90c496df17648eb859f0b2619fc2268bad174210ec8d3497d84de055caa3897d17262e94005869d0d220f9c1ed8a7f162f1a948b9497d801609bc0ab954707ce25f43228b7914ff0f6c8b8497d84de055caa38b7490b7512442d415782ae29f24bcd10721ba11e475a46d7887646a20abc15717062dec383813313fe07b43e6826f0d3a002c3da951316ba12745bc924f15921a4408894b30da61b6c42d8b84893b045c36f91fc82af055c5bb84a313fd055e13781570d3a1a7c00586990f7e2ddc41e837b17062db43848131078a2c6c4ff897d12f20da45ae80ed170a4c5c56480b701363ad21bdc21f027e48f416bc6cf069509be5bf8a7d001609bc20986d7093a032416b815706f629fcabb8ac894ff1f445ae897b826207bc1a8953886f707bc72393790f7e25fc95e88d7113e219c46d88c716ee2db410f836314fe534c1a4834516f6099c09782df05da4bcca9a8b7303921e941bd42d794fa12745c1826f0826033c36b8157046607bc8cb88db122e29c458d82d6893b1f4413781570f7e27fca1588d7113e12744bd8a7d14fe2db409893a716b929fe10f836306e525ee1378413098a1b5c2878b8284df09bc5bf4971843e0d2ca6982ed1a0924fe88386a5220909be1378a7c90a70d445ae483d92f625fc30244db89b6150c29f813d081920ee00587b50f7e2de439986ed12f64af2137c26f16ee127c41d81ef0fa2002c3da87bf16da4bfc098834d0e6654dc5ae811716f21bb44bd897f257920ee0ab8641843e12261b1825c84df09bc24f8b7684df2e0c41e81ef1c8e236c48b897116e22c6c0ab82330d3229fc0f78e4711b6245c43088c711ae1f4458d95370b6a2db424483c51cb21c24abd950d0662152ca048b0f0a6a23a4320900b01de1acc41d88fd10a609bc374483d82ae25c449f8b1b162e1aac24f8b9f274a20f258dd4bf17052c5e5c181ef1c8e236c48b869902ae08cc4b8852f091229fe06782d689132e0c5b6835909111caea9b804b11b600bc48b806d0e56375c3f9493f92e20da2358c1311e12196e72c8379a0c2543216bc7d105ae2db45d3884b1e12543490c8378891307bc3e885b517062ddc5b68709108a127c1e281311c8e3964a9b88db11ae07f410b804b005e245c44f88e91a221224036950d0e521ac432d893f0fe6190431d882692e3055c10f897094e3087c12f497184be055a464c20707ae1b3c302483d8f9a127c53f893316dd1fe69d28e58893720f439641579702002c34f8157082653949bc8b130c9225fc95e849b162e1024aa591908937055c5898b770936002ca72937912fe4af453e806b0c92104c34c87bf170655044648b7b14e22de44b887f906d92c5e3da87bf0e661cec361923d06c929c626d9105247a0db24b8c41307ce0f6c87047f9827e151434e869f0f7e567c20694d306960064176827e82af53940ab87b525b22dd20abc1571701191e190902a82af1fe4a72937900161ed43df8a7d0c8e2db4aa4897112fe2dfc5bb92bd0fa2127c0ab93d71705055e0f7919702ae236a4b8c7b50f7e2c6c58b8971093e29c43768b1f86ca1cda538ca71163d191e53e87f929ca4de400587b50f7e2c4c4bf8b7f16ee4af40f787d1093e4a7c5bd81331c8e236c48b864717061bb439b8b5d069a4d74a9b82491f3640ac19a9307861e3f12323d5410c8e4c1a3fcc7f917012c460f7811326124b9a3fcca7d16fe2ddc5bc81ef0fa2127c72388d7113e1fe45b6813116222d723fcc1ef0d322d7458881cb026612343fc8b7a96235584a994b0f8266152ca0485032a6d29c65389541162255ec587540b882210ca9ebc6ed0e654de6102820329a52b2e9bc8f9a950307bc8cb88db118e203438381330a6a4ffc0a983f7005e01b2530cacb14f62a0408c8a60a6f3092c11a904ca6271b0c37f49738f221bf24b8c97112e64af2983c7070e554bb634e92d780161a42960c605253f136c91e5075a0ea561a944c3f32331494623d8ece94071514501853e9577045c55d50758536))))) (q (q (q (ReplayFast.packedGroup 6 0x4c416b8913122a2174a2b890b06622fec45182df02d637ea137c15902ae0b4c06087b5145e493c0ab82d3146a09bc1d48a0a84df002c71a815705a628d434095a114524514451892710b21b6450586fd06be045c1bc832882b3055c16880c1001612649bc84df0a6a05644e08c1f18922bbc95e86810f92079c1d6809f0b224c744968c3b04de2ffa0acc7b525b24de40058e3502ae1a7c3df81591386308460992bd0c8a1a0c26d8c35091b102494441598f6a4b649bc800b1c6a055c34f87bf0d02123495e84db081205645738ae1106e2b8a246c3d113522e7c2464159875a1a043e683c1229e19140ac8bb88a6b38d43df8c4115d626dc59d8c430f9a0eb495e868115d6079c6218c4117860f041af81110db652cc8688c2f06f60da226fc4990192002c71a81570182137c29a8c4915de30acaa3868117264cc229ac00b02ae030424c84df019238d429a8af1185a551c0898b9312f914d60058e3502ae1a041e08d59024e1bf47a68f8d07521b645de44df98822bac6218c270f9a1b648d74499801638d40ab82d30f7e5684a729465297e28d44f387cd257a1a041d689e703ce28d450583c106be044436d90d129660da41bd8a2a891b1914481437982ae0a6c14c8f8f01623bf2193c64523ad09be2c984df2879062e42b8d3282cb044c59241598db647d2060c1591542056454f81590182055c1688a7514e20da49048a930c8a44120acc159188a03040ac8a5b03de170c0ab87d102ca56846088c1f0b9a236c4638a7117de4d0c619818b069a1efc0648263044239d42a281d32ae9062e52d81ef0fa229c45f781310192170ca9b9577274a2bba0b2d59102ad0566060816502b209bc119818b064e0de41fbc35917d90de606783f717e60d641bc4327891a303a0c5c26f02ca062c34e87bf064e0564005816526f226fc95e448d89323072137c15904dd0fde5f681ef232e236c48b87cf280e3964a86806110710de61bc8bf284df03040ab8fb32b2a0dbc59e8bc5041255ba0acc0c102ae2e1c0ac818b04de0d341ac8f670a1e2f92137c18b0016055c060816526f205640f78b87232e236c48b82d1019e1a743df826f064e143c1fb8be484df1f3c95e89a90c8a250ca869425132105660f782d10d322cc43418158831703042e184bc82cb03042e181570d321efc62a84c52ac624f428782cf0b862f141af957b17da28c460e821f091a059461883f104dd03060c58a9f03160304622437983de465c46d89170f9e04c44718379280d0ba6a0a94128183062c060872b0d3a1efc1748535091e0c9c6cd453594e20da43fc8bec85d3062c1b7959a8317062c550818b02ae5644538920905d2055c0c5800b0d3a0304ac88c1f14e22fbc24f80c90f760da429a8aef03e6038c941883d242e1a0c32d8c3a8a6b2f1c3e8897a85d3055c0c5800b0e56564460f8a71093e312471a8681189207bc0ab87bb06d248245e382e9075230ac9ce90d118760fd41e043578b1241520c5c18b06ae0da429a465b887643ca29ac15705a2099453a435783161f4406080c90e5607bc1ab848f0d56127c5f383592a1a03a448d81d103e6237c571930d25ce15ac69c926918290d5e0608413019e055c168818b1b360d5a1fbc1ef232e236c48b87d10d610fd62cd8b7086af07bc8cb88db122e1f445998b2906ae2114098865a8317055c168818b14e229d20c5ca7103150c9e06480e901ca074c4b8418b83de1f440ab82d10e56170c005836f2b3a2c848cb835f11b6236448b88151216062c55a83f707ea14d41da8b2b0dba0c9c59a46dd83de465c46b886711b6245c42c835f0dbe045cab987292a6e0a0c3d293da8a6b0b445a094fd0ed50fde0ab800b053e0a5c41e8fde87eb002c86786a5107a43420c5c1ef074e04440c595370b0a04cc59a929f166d03060608c4501822a7c1fa80c107ee170c0ab82cf17da29543fc43f581821cac54f8157059e087c5e2835f07e903060ab95a102ae0b4c4ef80c102ae0b4c1fb82cf144e286c24f87f88183055c16989df02ae0b4c168872b0d321efc167821f018211261af8a0a87ef0da40ab95a30f7e5394395821f04660d340ab869901822a7c1facbc5146207bc3e785c302ae002c34c87bf02ca56241f8919720ba236c576891704de30c45879409185252f4193c83d101d03063e786af08260b4c4ef894b144e282c4a781ef093e465c46d88d7118e216448b889f064e28ac38381330a962a0458780c0864f4a7c09f8a2906961b7c08b82df064a0a5c19340c18a6a50249ff953701e21fcc1fa83f70dba00bc45980c1104e1f6c26a844909151cae005942b127a4de495e8a7112aa1cac4b1835913211caea15893d12aa251c538800b26f24af4067823308261cac4cc8967139e124c3fc4955801624f49bc89c12579251e32e942a8e571f3c4d689631322127c0f791970e1204c4422872b1cb1250e3e789ad12c626c424f81ef232e1c1c6fb493d82ae002ca4294bf257a25544a1893d05a626641ac8966927b251c1ac893c9287250c0ab495593aa0b4c4af4943928626644ae8967139e4a5c4c6494385a6251c4aa893d2912250aa5fc9bb05a62532a44c49f2af552163df93df257a51964df82d312a125de4df82d112ed4f7e1028203040e4f7aa15c00b29ca4de495e83d307a210caa12c7bf027e5094a0783d3257a) (ReplayFast.packedGroup 6 0x132491e4b9390ce4e0a0e7c1cf26c12e1e0e985d896e3167c3cc4b33873a0e7c5784b298b2e4c92587c4cb1eed2c36132833904bd2c1624b8c66955b0c747ba4a998b3e1e6a545c1e713cd2a0e87b8a81a46e46f253fc6610d1929be0f8919694d73ccc83d830b1f9d296e1cf8bfc94ab1a2c3024a2b8f8200a250dca830b95275695c80dc939f5374107496792ce2a4a4dec10509e526e62ca87949333282c519835f13bd100e0288402906b1f2c8bb406f906a01ba4c6d1632376117c8cd497b81f614924b8c015004202ca4b3c35f1771257e76b841f1de11ac672086b121ed2576007947c92ab537417c494f8f1a4b7a445c39d17ed1f063e080fd1115252e91e8368928f42d4182901e92873fa4847830d22750cb6098832c927b1bfc3ca493182222e9a48dc62f0821245e89c86a5226d245619a825e9207486410e48eb8cfe4e7242dc85b0ad1239e33f929891c73c5c1878fca8d5f162435748df8d8a0bda451cbc517fa0e7457646438c8629ba440c30d1e5d216e2b384e10b6105663dd87bf09c6056242bc6270131212e016802f1cd52116aaa872992fa0c2c3944839809a20de0188882901f00c4420820a8f8f1f1c4078427083638c2407ce4f083a46423e3ce41230e107c8dc46a7aafa1aac35391d68f4b16242b78b048ed707ac0f78a648e7f553c6dc872d083245d4186909c8e57450c88a84251c311ca685e86a5217d1b767209163084a46e2358c14b1ed91abe3e88ba68cfb4b7c25e465b8c5e1022063c1d32a5d0176063813b00b9007600e8019001e089490a805c8c873a7408c8aac8c7b401c6ee841f204d14d60e992a289bf2a740f38aea864f1b1419344db840a0ada24ed19b22c611748db4499a55e12ac24a8c1a891b07acad64449872e0ef21fbc66908a10206041808103c50fd602a840c87e7064c05c437b94d60464545437983a24e7a194c66925050c9e464852a85b726dc24989ac85af0d7c5904285884a369a10bc4930b8d073e907944e838316148ab41598dde1b42060c159153e0564060869f02ae002c169896312c22a8454e89df2a8e4af45498645039e20f442d81c0839f2a5454986450f7e38d455186810382136c2468a9883832a4c54b83e714fd05660058159042e073c9bc81c1107a0a144df885a850b0a1400581cf042e070441e937902b21a741f382d7138231e462b92bd07b60b6c2d18c8d0d86484c6368c87089a396a16dcc5718f203245868b9320150b5e0ac82850016073c10b81c1107a055c1f393790192033c34e89bd137226fc6148c0f257a1abc53f864b0c7a190c16d884b104e19f416b8b9320162bb2142c1cf1c5207020e7c159188a085c0608c3f02ae52fca32800b0652055c00594bf28ca4af41bc869d146230a40f6883d013a0a146188133064e0a7c14d81cf17890c9e16b80b71de50b5e60e85a3191a1b0c9098c39089a0c9a142ca3102ae0274005883d297e519495e94e50f7e4c5c1bd8aed016e2fb4089858f1de604c414f932e842f002c0ab81591c6a070410b9379019e1a7c3da86990f7e31144de8c1d137226fc62385bb257a1f1c35792d9181e0b5c26d8c3108121a14383828507e6231c8cc8d5311d6192c31e86430e7e0b6c42688e685af1ed496c8c0f18520f9c3428880842f055c0ac800b038238d416b821686f30d7c5e242d7988e1ed49278aed016e0eb404f868507823b1a10bc159183a28c405f8c470016055ca5f9465257a4bc4a728c451c6a30a424b868505ae30c410b956307ce13041ed916885af28c40f687c7178a04cc383826f86be127210bc413183a1a643df852f06f60fdc5f687090262085c16b41c182b2030461f41598f6a056413781c103ee24c4005826f038220f40ab954707ce0de46158c1107b61a0c8b9437982b209bc0e09547262e055c005883d07ce03245c9837907ea1a0c0ab43f5a66241845704379980e19143418d591f150706137937902b2055c060800b136e306c95e92ed038251244078ba5191a2bac1cc856b0b32079c61b815f08761a0c24a809f031a488424141c1a5da09bc9bc8157018226dc6208c1b0192056434e87bb0d060de40f980e301464a0c0549217038230dc5f5843b06b20da48794379984e4ccc575426f82b2055c16980c100165194a5f8a2f04de0ca641e885a84df055c16995a1001652fca3292bd018228bc51381590d3a28a413789e70b464bb464686c3242628b42268683064f15d48d6426f82ae0b4c514800b297e519495e87cd144e539434e87bb0f6a1efc0f3811325da09bc3cb8c8d0b2a5474516844d2b0109be22486d30d8a47f4a598a1b1456087c8aa415982ae0304005815904de0ca419387b5249d0c9e0ac826f0016055c0608329064e3124616954707ce4184609432782b209bc005815701820ca471a86812a8e0f9c1938c2b11023042193c00b02b209bc0ab80c106521a04aa383e7064e30148308c14864f4de41f38327257a26a483089ae864f38d434e87bb064e301c36c858d06f2165c86286c323b90de622686d718150ca60f9937901921eec62089b71836310c3e692bd0d020ca424a83f5186e1d042bd843b01c6306c2dd89b703e64de40648699012a02a405181c117d60f1438488e91132120a194cc1b0b7631043e689b703e64de406487bb0d32309c07180a9014607045f5870906b2)) (q (ReplayFast.packedGroup 6 0x356c043927328f202cc2cd8d730b2e06b463a850319a5347e30f8d8a99c711cc65e4cbb99da32f42dd85b50d56490406c939c915b16ec2da86ab04960a5c25c88ad041932c614080b690f334ec43c84691b0123561918ce290f333b46c38d8f27de17bc2f68607007e188c43e846d08aa21e446a831f0646501c654c2b11a3e51e469248d590f20a0422a8607007e21f42f785ed1fce142c65e9409282921e63498455007e181c2dd85b50f2632a406786ab049612e445888ab115e20cc43c88f511aa0f7436f86529953181c01f887d0bde32a465b8d57016e205c2ce85a509e532a6303803f10fa17bc2f69425197632c42a9831f25ba17a46548caf0516142c7f35425a8f249cc90980b6a80f32eca038ca8a82b3334a3c8cd0a80f501c65b54138a0a360296ec51525b9502627b85051b0235cca798d5aa80f1454a79487d89fe0f7443e93ff8b6e16e435984cea7df34ec2108d86a7d711ac6c553dda91a4f021fdc5bb0b720fea9edc87d278316dc2dc80f109a14e969129462a73f01341fe539d897222b6456882ca727006c11282f2a70f186ca7a4883806202e40598281019e220a9c1c82911e2401434194cea6c31f442e55343896e128c5e853318c3a52d49524fbd8e2a1f0a563c05b2661205e00994f08ffb005401080b483973ef4191830d1e45053e0f681110136063c40b8819101a1ff40a781cb01b927f656389fd013e2792563c09b013a2b1a755ce87061a3aaa999c9f100ce29ca506ca8700ca2832998c637081901a6035806913b94cbe1c293dc9f7b3c1c1878fbca65b4dc417a4f698c3251727accf871eb211747b440cd819a08c292fc6d924bd4c3615580b68d8f1b2c36387c2a5e30ac4a8e52e98c3e0faa973c75f24524ae606582c8a56f1444994481b85c2206a957c6c10d7e1f0a951c74f072d4a7e08f812125e917163e585830dc21d0c9e085c4a5331c44387860494ab1a2452a52978b3e1752944c7130e65280e3a687490f72230437986f11406101494252758de62302938c7d30f293efe72e830f1cf13e867df8fa0a4d31bac46052638e261512929c4eb0ad148e63328452a46f18cc3e1493d8bda17ec49e5221a8aa304a32dc17b0cb60b2a90bc7d70bb124f63a5893c99ff14b467f852680ab0154205520f8d8613b26bfd563140235fc5c851fd96f2569461451f5ab462e0a8eecbb90752304a1fac5f707e946be02283e8a35b19b422651998cc61a3a8cbc6f322af16943ce4bad975a49528aac7b10f721cca880c7b90eee2302061c0c31b1143e63eb85dc8473186c28080f12471082e0fd8239009652041054907809a1a9430482570c4e107ca6b46ad88761a6c3e4867f0af61d04356890710e6229c2a790db8392122a85ad1d9083e465283cc61f0d1941c655a8b41074a2caa830c7d10f96311a82ec50b108d179e30c85e6a0ab18449314f8b8c363e2a759c1ad1d65396e3ea8e5a951707b45454ce38062338a80ec615270d1336a3a84cc9f971f5c96c4f998e9a485a1b9c71f06e5151e09c85469d270ed49f7481f8b76207a154d275055211ac23984591d950a961ea82a507ed39de8b78eef08c246926b0c1f70bb50a561478d6085270a547e58eeb051a4072147c293051d0aa6154845b08da4582154ced508aa3b8a152c02125790a4e1548293054a39da147cf991cfa0a3c7494f99854e3e62825d163208b11dc772500b984e2b942b98c249e6b07642b24ed988ba3b6274acf3505160a8c74a4def9bde39f27f3c03f28f53f2e14a90709f4f1f44a6885ca852b0a54147932c852b3a0c14a8fac9f3b183c20f804d042107060f5811303813e6614a82a91f493e3623984591db93ce687b8e0d084e441279acfa7052239fa6f7cfe308c23f9a6f4d2fd0ebd378630f883c9b97014493848479cae186c01f93928487211c03642418c2e40d211ecf351e8213fc79c4237847a08dc6f08dcb0486374211bc241049e08dc6f742419bd2383a11ec23d04b209041268f9c9f17184c30690329ef3183c30a861b22f137a611d8de89dfb3bf4285850122013bf6872850321b537ee11c8dfa8dd31ad43744eb3808214549824e9d802653da72cc6b30dd137ae72c8e1d1ba608ec6f54e599cb23fbc1228f949cb308e41289044968f020c05c4b43968e12545a14ded9cb237b2705d0d91c16109487c4e5b8b3e176a72cce59048a09447cc4e59a03608e48254e299c52387470984211c2d38a67148427084a444a714d119084644da6fdc04b042137de304861322e136fe30a8609204d2106788814b1fb108460188841042128ae1038a2a937b1b3c4de4dbb807636ea6cdcf9f0ad11dae903815689bf1dac26f4d619d8e416c1468ff089df03fc2774a059ef213fc7ab44b1896230345028c0e8963557c2588dbe9aa7044c6b04d39a28e1c9c8a14d339a6611a422b91109a6744b422a9116990f04142954c7984e205ac1d8839498db09c41d982b498cf03249c4492581f61b42437c92510de4d8262bd3e50b59216e0b8885a988716b42964c418f1a1762619c61d148d206e1ce925310364faa5ffc3b725011f3e2b888348d6f1f3c97486b697e719a422643318662071c1bb492f8b321e52081d2b7020624bc23d847722c12fbe2cb92ba97cf356479d4ba79d66035470540ed86be1c1c09980ec974b07bc83c906e973f) (q (ReplayFast.packedGroup 6 0x144485d403581e20f3c01a81fb064636844c494c110514a9e19192a6801b003400983ef0bda007ca6b409788e642b2006c473215a025ca70800d1bfe10ac85e80351f8a42dca7a90a0801b042433a809507ce4d241f4800d216d5386a70846708f653c2a7bc47b2175025ea70846708f653c46ff803508e63f1485690b703f60a9c1e780f10a0643049a490bd0856401404b90a0a9eb07ec1539005079e03c404bc04d00be20a404b87daa9e3429c84c90baa9c317ec2f783ef0022535e23394d188a2429aa64c6c32133154c2794f21861a0c7c1918f209e633cc4185831d21313cc67a783051e6152fe10f82ca9727164449694bf0cea204c5c982b4a97f05741d2818c90a315fc428547b8bda51ea02fc25100bd52dea5b8b40a97b474435291d2a96f0b5451a54b58a46049aa57cad116662b7aa46c665295141ee170907aa6e7030c95745c18b824dcaa44c58f1f3523462f7868c8b97187434841c388761d1c0b193510b9623440e188a50915521609f871f24aa0d2ca40c21f06dd51f628e94658c420fba29ec53d082151760f981b691d712ac47554158ade10ec2e5539586de0d222e5c5cb272a153a9f7c67509054bce02592c58c1a4a562129294a52f17ac2fb870086630e7c1984efd8e2a1cea11ecefd04793a7e307820c9be337c40f14e8b9d160a2c74f528f9a56136a84fc1cb213e0c2c7ad47fb8c36183c87042419ff6183412040a1806e084c3fd80a09f1b183430b91d89b974a3c239846b1d9d35966b28f8d2336119c7724d65a3763bcc22d91a89a5717fc2f9868c99c717f42f8868c998348f49084cb38e2a0d1a593cf8122e614048e641fd83fa372a53cc0d5120d24762558b9a92270104a64486789564d8226ac0f10a061acc26a426d8c3e51c2134c0430165086e13485e10bbe086c1364269a3de09a441485e5123921763078251200a4dbca84426984d247ba1a9ca7915820444593433186a60b8438487430662244cab6433190ba219c1984c7582da07d42cb81b698333a4c0b592c5036e01049cd4c178e2614fa462c8cf118926ae37a86ed0c09174e34f87c28b6707cc05681b88973519425c848f135631d42d994830c42175c2ea81d10fae51f436185170df116ce2dd85b9182e12e44d5862128ca31d42c983ef0022123c2d985dd19821ecc3d885fb0d86114469545b3935612e4310946518ea164c1f7801500224d24a3a83d10b6607440e985d325c2338c456875f0ad21b0ca5786050e2619843e149ab8b7616dc4d58c1898eb16ec2db8c1893574bcc247946527de12e44d585f71982074c2dd8c7525c2301263ac5bb0b72305a4d5c5bb0b7226ac60b84b90d7e5194247929709721afc36186c10bf6123ca32948318ea150c0ec8569250652dc65949ab8b7626ac24785b90b7612e4a32948107ae33040e89483115a18146b2859328ba5052a41c7d50b2a17526b2c48f0b7216ec25c9465290216cc37c87d70baa154c6b286610f861c4c60b548199820744918947d0b261be463a8c16a8fb15943d885d4a46316540964cc18bba175c87c87830b261be2659ccb31982350a0bac175246151ee2fd8700996711cc6594ce399c6362aa32c5bb0b6a306aa2ec8ad25ba159a659c46b19654ec69d8876ca89f07dc2eb47ad82222f5a325c64b0f5951060bb88fb09e25102a24c17728831d641c954259afa14046a14cc188da3302a0ad415284950ae4fb84af16a9509669f846b1b255056234846f1a854fae31083ed002a18129a4c62107cd4b761ea861d25b94bce69d84b90c3a4faa6b2d2f31aca11546a152f388b211ac69852978b264f940e985d6a46305c40145055a73a36023dec0110f7934aea20854298eb43e438992f292131f5494b44b98972361a47dc177269122be26c8599100122b63a887550c091eb603587ac915701141f647ad86c21eb243ec61710f91eb63d681c5039a1e8c9184879802223ea36cc6d918d512e6456846b1a7622bc6958c75115a1a8c43c8d8f0b7616d422c8d731ab64c3c669850327fe22d445988ab121212e482a8473019e349c65e81b1280f010c04380b29a5722b423588791a7611bc2398d81197a14448f24ca987f6325a456c8ad1b1632a469593a3197934ae6c78879280e4c3c28884f719a635cc9ff88bd1a56327aa04c7d70ba9501e6c08cbd08ae52c46ad4ca9915a21e4654930f08e23602654c8ad1b1e11c4a0384f7193e36046768cd30a2223546548d72a80f22b46c5887907de116c008875f1ab54e762848cd2a5bb19943024fe7a7fe22f4695cced1a4b20cc46a4ca9a9064ffa456cc751a76362c6c7860b25ba11546ad846d08d232f40438d251a56142c30584551ab6021c69286651b0251e4654941519d601040d6831f0166033c4564d2b85620a049ce8cf11fce34aa9cec665050251e46548ceb1fcf0c7c7f34d258c1616ec2da84ff10fa4ffc015803f007a22d46788cc3115606b43558d2501654b7643c845524831a443328d5aa35716ec2db807f0cbe112a692c0cf0971347e2fa869090f321e463a8d8699771f542ea4c75884e327a457c46f1b0121e643c8d8f115e361a47cc7d7251122be30385ed197622bc68f48b187f6352a457c6a3008633b4125829b18ea22c445588af106623e447a820d0ca646ac36d85e50d0d31d62dd85b5097211bc22c80cf1b02) (ReplayFast.packedGroup 6 0x1a0c771843b1366286c6cd429d936e009c4b4858903d631b44ce89ad0926171c46c881511ae23349a889b312c616644d78f9b130d009e36b8c670dae0a744e1802712fe26b406485f1004617f44df868f0d0221ac10f94d3213a4d5c3df89c106fa0d141b180c0853b17c42fe86910dae26b4013897f0192008c4df868307460ed44bb821f26ad009e013897f135a17c42fe89bf053a1a4434183a387aa3e644d9897f087644bc1ea829720250a764df8027132217c42fe89c30d1e21ac36b89ad12fe1a0411987c90d360f142dd80cf07a20f4c1ea83d710da0a741d1899d11f626cc3a086010ad610ec24a86ad230a45842418417113238f447480330e1a33da436c6d7135a008c2fe83d507ae44bc6a2827f26321eec31f886c9a8b26b41ea83d7277127064bf80230bfa0f541eb8d451fe244bc14189c120b535161ea83d7052e0e8caba901293834ee413f486d887626ca435c97712fd009e01185fd07aa0f5c013827f11f60ed44d986d7138625fc4d681f3019217c42fe89bf0d1e1a0430081b101c518061ea9518804f1b5c4bf8601004e4c643dd886d10d605ac6a2486d8be217f40d894db240d21ae36b899d07aa0f5c98c87bb0c7e26cc06482c5042a1ed41cc8991135a261c1dd93c910d621b4430887328a2270479886f3135e15d49a84f318be217f434887949e433c8479849b183aa26c29bfc33b04614c8e3df82c6a42740c418590c29df3117c8ce4eab9d563be250dc0230bfa1eec3a789b184fe0b224b1c3d507ae20024a8d32326fe2442496c27105651b5e4df895105a625fc4d6869b094602fc1e883d307aa1b5c4db84c303e21f444b189b11386338c33f8587106a0aa48b48095125a286a4d8c9ad07ae484c9a089b3133a15bc0e149638fa225440f8869b094602fc01183d1002e0f4c4b480b30b12026c50d91771d9a24b620c843113511b5e4a889ad137e008c00b83d507ae55e436b931712d202cc49689b30e9a16542b0492d92a2026c34d84a3017e0f4c1ea83d70876057c65a881f12c604bc099854113611b5e4d689bf1386338c3e4867f0dae2544011801707aa0f5c4b480b30b22026c4968ee32aeb26749dcc43b2ae91b5e4df867f135a0f549dc86d713654ee62cb93b8aaf307b44b1557591f626caab9c1d903a606daab8d1c922de13fc8ea53b982da4ee27e2c31f1f8951de5259245020204b2a23d477288d55be87e901f062244eaab6c74d24ea13ca8a8cf4d1fe20c8c8a84b159f662c52ab1cfcd063e3cc27e6cfcd1e320c247804fcd860e0c847e655619cea0b2aa7bc27129ed557e3c3877b0f85315e62b85b0aabb187456c41cf874a073aaacc6c709e5554e8b191bd0a163db257cc56f0b12160457c554b8fae1cea792cf251d0200e47fa4f25806e00fc76545558aaa1d6a0e5c1cb1e49532e0fb90f896af52dc5ab440587a61014a65904ea097198433187c2a08b411482584711d9d52ee2f594baa6ab186c9aa5549a9ca030484e4dab9b562f12aa0ca7505aa277aa9fc61d2a731b0c38055359f063c441868f2a9b57282c16a8b2099f30c64188914695b34af467c8604867b0cf46d54a6d95b229b408c8a8ca0d746f47b6919b202e111c835543b8e2a50eaa99c7152a631f4c39d552f848e2c4aa94c6610cce4c62a93c8c106dd54967f582991d8554868a1824b1fd5547e2578495147942960d690a4a9db281ca768baeaa370fdca8d54a78bda529aa8ec1052479546e91482c6a64f1f5c993550d84ea0ad25f6cbed153e0d445e2550589ba53f2a7fc6a7167953f609c904ea9ef0ef415e50018e761f4c3804fff8d8613ca7c5d22905913de67bc8f8b200218247ff54f58dd61bc43025355807e4d541ee54f3a04e1c9c81554f1aa4e475a622c7b30a8528ce59f8c4505aa28caa70c2d51669535e91482a8a3d70eac6004917a3d6245aa68c7bb058d53267c0850b23b54b6e788902501f64b6aa60c6330e261042a50c5b10b5a154c295485b90b616b2a47c5212a793f2678a83071f91359e2fd8d66a5830f4c20292c0818b031422844e987a6101409c854309d218129c1d189017141162349044a1770af404282b481133e8c04482ca887b186c21e50b98f1a51c2854c78d2951095680b86ab204d091e12a8247204d429e3eb87130e75428e3e98797213f1ee4460509d81920b2a1f1c3e907c60f9a827c7130a851ab624a86aca007199c1578d049e4f122ca5c85329e4b427c8014e598eae0e5a6b3c275257d330666092f6921b2434a314a798a2653224c4c02d14f11566045844e812f15648d6400d88f2427423d800d012e3cac8d7851f2175025e23390a7001a3cac23d90bb24364c3c28f86070bda17bca7990bd0826025c1e584670c4e42dc8608fc51bfe5344359825101224e0c6b3904e812f0034233847b012e262401a8f2511fa428a4c4d0a91e4e23f628f91ae806b53fc1f5800f0022523c206400d801a00d404bd4c1012d00d62338989002200341f590a729fe4282006cfc529ae0034a7b8511079613dc0fd83231b4220a441788b311fa528485c80f10d6600d472c83f909a552861e58627216e396630886b329423962a6bc00d29ee14748604989801a11ec4c48097216e37fca6b804d001a13dc23d90bb1f8a147401a90c0a9af4284a6b85ed0bea10ac1f5800f0819530621590a09313)))) (q (q (ReplayFast.packedGroup 6 0x4a0c47d4a558f9219fc9ea47358f7e1ed439a4a2b8b2617640e993e48ca70edc0dd4651808a03ec28c81288bbf194c2ef865090db18bc91b407580ea21b2271c4e30d8a041a00bc01715b1280e00b955c93a7005ca7a49d1802e29524e6c0172775272600b8d669357005c4d549c7802e4faa456c017115905d600b8174937f005c94f49bb802e4e120b4c01702d126d600b8a029347005c94c49a1802e4d2a4cfc0171455007600b801c8e07005c381499b802e50d24cbc0172789265600b92569327005c95e498f802e4e2a4c5c0172689261e00b92be8f3f005c3cf4985802e4a724c1c017251506f600b81bc9257005c9424769802e485234bc0170d2d00a600b80288c0b005c30246d78af61a6c33f87c90e821b5c4958768850f0a1c1418e98850f3eb41438e8292eb48a42278bf3257125c67df8e8c8ed70b0415b876a92df0a6414d8ed492db1ad44df496b825a0ef2193c5ef064d1a062bd868092cb0e64ab1492f8e9a24ba4b0c03f270d085e0f78216853b00fc14e453d8c6614f24adc17124a52566387926892af02144c34035885600d24a9c4b9199d254625c8d34929b12e46b84949897235ba4a2c4b91a0d250625c8ce891df12e46aa48c5897235a23fec4b91ad51ae600b800525e91a661e2926e8c9f07ac82043278bee0c9a300c57f24cd085e2c082168bf30eac784454d83ce41ba26dc7cb15f9132e2dc88ee87cb107c67b4235878a4f0a105c2511f3905f63ea936c80cb00c410540518972348a002c203040a534c002805109850016265800526f208d2002c00526f22532002c06512ea514c3df93df131e0194265820728a61eec1028203058a076c1cb89bb13361f440be834d130a0b8481c8fc305a62584abd8131274e42c430786290c9e00141f244cb80a226d2154d2a3077101969bc82a900ca08d611a895b09422732032c20728a61eec1028203058a076c1cb87bf27be4de403282d5129225144a082e10c023f0a032c20712b6268c4cb896500ca262a154d37900a2274c16a895880cb0b840328dfc846b0144154823512b10aa602884b70946272a152cfc31fae0c047864235893e254a10dc4f50a5104d63a1857b08764caa03ac8c50a9901461028203058a514c0ea87b526f21ff44b885d900a2167c03a4051a6f2080c10294530f6a0b140ea87fd0bb225c4028859500eb34ac6f34051802a17cc1f7937904060814a2987b5058a075430182a50ffa17644b880250b5e13cc03a920709b60aa4028898280eb17cc2ff82050d221e4c15940518b6e00542f983ef26f2080c10294530f6a1eec16281db03aa180c1528207072e1ff42ec856b12e21efc9ef81df017a1a642fc848f0a864a4c4a886b90996014421d899312a6267c4b583c5026a07a40ae88210a99014610182051e4a3b6c831900d209245fc1438075046a014410d46b992e225b44ab8995138e026c0f481350d7125464d0896f13a227243a3843b12a11ff63da92bb040a168c69587fd1bcf481c94781568ffb0814a4d87fc9b3745347f6830d212535163a68798936705dc4d94ce383ee246265ac69d05991e860fa85a103691dce38a83648ee31dcc3d0877095ff1bcc84f4a1b835a021c99f49d597ae12dc50849c38e2218e24e0c1d503b606d40db80af077518b690d810283fb18b40fe49bf861a3da24dbc3a5179126ce10382050eb20e5a4d7c5690ac61d342d849ad9852538451449a9aa822a7a4cec0170dda1bd49e24991883e4352432c8652851261e155932e92ff381c20b8e0e92ef106421290e890db1c3443649698f761e623f7c7150691061e3f78813030d03ce38480f292c747fc75b493b8f721e62079c35901e523a675e845d1d7d21ce57f912f223611748a5486d8996419a0e1c56f0926070a435c1ef2a6d219e77f8f1b061a3c72424c35b06c22f1a412c0c9297d1d160ea93368daf229c43984950876436c98f46b982be10ec65a881e8d5b11848984681887649aa300c249046a379a2fec30b1e8d135e2dc85b709ad17c60c781e913a915ce0fd86150cae507c10943d7863e0c747c143c7a8060f1c8ad84671d9d0f4e73b83d322b6119476743d5a1020c3488443c788be0f1a1e9c45d08ee3b721e8c2491c310f1e23c8edc874714ac3c8852685b7389c71b845f1ca10a7630d91ee84d71ee43d88736837f4bbc8ba8f830a02473a013c73500471ee43cb4017930e009c00b83d707aa008c47d89b312d2270c1d589ad263a26fa011c027002e25a44e183ab077a005c4e18ce3037e26fa00bc9bf002e26cc4b183d507ae16644d7856b11f626740138969004626dc0f5886711b22054a448986802f26fc4d6843b00460b6c00b826b0f26009c4b489b70ae607ac33a85f10bfa1a6c3e888670d22070c46c899d113609c42418095056509ae013896902be008c4db857303d6005c33a89ad127617c42fe83c707a20f4c1ea83d705b610ec8ae91a3230626fc348869b0fa20a047d381c3282a1834313899d0d721d14138882520ca212413540238dae1f540fb85d9135a1b5c01189b308761f541d14017804e25a44d686d7002e1f5401189b3087615f414e83a38b3e26bc96c83d107aa26a41ed915a853b0f441e983d51ac245748c184bb1c7210644d440238b2a258a00bc02712d226b436b80c90046005c1ea83d7053a25fc05c809f137e) (ReplayFast.packedGroup 6 0xde407482651e2607cc10c8e9d2a1539162208e291f6519de75d80c91c7a199c1408677140b4b5c16546779c7a104c75d80c90cce0a5c1408dfb20063914aa3822104ca3bfc34980e10d22169c10c861d0c3e445421ec233087a0e240f080fd2a1510f67898e931e4205dc21e84f70cee16a4502913e9dff088c0648005043232fc21b42f185e21812722ce3d1bf6400c75d80c90cce0a5c1408e450d26038434883d10bd6187419eceff03b240fc19e8f129dff021414085bd03c202e41c480411e422c82722c0850192199c07481f307a2391434880b90c3e010488c91131e861aac1a94d799af244ea771d13508ba44a276dc9a3079d3b563e987369d7f1e043cf4ebb850237ec71e90030d26539410c80b7102e3a4c132950b04bd28162858a049d4354a43484e999d3220f48c44e99808602d2741c04327d139ee3cf86049cef0eb46094e3d852e38f2722c3d9086d38fe18d8ff29c7b0a0c82b496792ce304271cc081016938ce14086929c0f0a7c8144dfb9c8a54924f4c0f9005127860af87412761277631085172a71275e4f089e913ba04644eb49e98226045c4f249e193c2284408889e89be3077c0834d9792561e526cac1750ac9158645685609b2303f40a04d8d862e0c6c80f47658ece1d948e34d8982ae0b2a6c1c0fd03c135e61918f449aeb0c8c8a34d5da37a3db48d98ee52376357480b4d718cbe0bda6b6c66d08a5358645685669abb03c49534d4daa6a34f61918d2f86164302694cd29062e0bfc7944d299e6e0c2c83f4d159eda405c18590ac9a17145c9a44d078d424ff2681c44101c933f609b810699df4c041c84ce983e616f266acf211a0e3c1213dc35120f505ce13d817326c60b2265fc61f002d32e63ea9352994f015c02981e099430414367950a993b1094128843c98b30e240f0491d892a24725cac52128d5290e2a18139025128165028a431ef614147a94a4389f213ec7ad4a05940a3e224c2c985172a2e424cac32320b926163418c5892431144227866d0ac9169e07085a69083146ca9f46338c661032032c8411bb90166032805890db0194436491f80ca4cb2472c0652095238e032955890d70194aaf433d80ca0cf2413c0651be1174e03285d289df019427747c380ca35e2040c06501011b1e03286c68f3f019495746e780ca3ef2350c0651b29197e03293708b7f01949f945bd80ca4fe22d3c065132903fe03280fe899b019497c44bf80ca4b52222c0650f3d0f3e032898484230194915420180ca480a0f1c0650f85078603281e283af268c39b40c380ca064c915406583c2075c10880e9088a084425f8d3d1ada3284677803103f6030c1008d831242169c3508d911aea18641e786b30b7a32fc0218e3f099a357428f845919aa363407892f119d234a4685865f00fe2384145882900ca209c3ed83f919f916f62df847308b636342e48d5c897f35b448f8ca119de030c1ec861b085e0fc467e8dfb01ae12fc65f42118422329a2d5c82b11e6533a108c445194233bc06180cf042235841058d888423033c48f8ca119de030c30d8dfb19fa01341084445923e328467784451b1108461248210897f16fc22a8d02888b030c2de8d7104a2183c10880cf097d08ee2fb86fe83bb147ca9e40c3888a34540618cd501f207741008d83035e083c6cb40c3818636441918cee818733bc6c4823b018634f42128ca08187030c69e423b83ba08046c18791088a147431087010d8a3452061c0c31b1208ec43585ab0402360c6978d750a021b9c9aa486b91c607722d5c1dd0402360c2d58cd483bb21ac1008d8303ba148469488e519dd077622282011b0633bc52181dd19aa3454a088cbe94870c7469448e5863a3352435cd911a520c7c677403980720f72222c445060a33ba222c44510d5238e1008d830f2216f42df81b10b5921ae694886b19a922a600788a890d708046c185ab19de0c346c8484f96620d6c54947f58ae22af23f9c0371ed11ba630c830d0dd112fe62a84be8dcf3e5c65f462b9486160c529454f826621aa222c30b19dd08662fd85ef0d2108062a78d5d08ba34f42a78d5d08ae08046b685bd097a10ac6a6420199420fc4315854f1aba119422b8d89083e08040618219088a32e421a8440888b00bc122841f009a16f426180cf109d08061f8862b0c3e36241008cd5249210d42de84c3019e33bc02f82810fe2238a100cd89083e0134315854f1aba119422b856b005e04241e68c9d0b7a35b465f8d9109864e8c30580cf0a521b9c12b8d1500da080435a80ef0fe61fd447284450fb518ae2a78d5d08c636322a7c62b0a9d379e30f86909ae3012c0268cfc9ac335342158d3c91c7342c1418cee9133003ca6f454f8b7e4a346c6847b197d11fe0af843b08fe226444f88cd09161e9c2a748218b2a3582340c15f0b6e02fc41086808e1b1c34833488191c60c8c4404d6f8a32353a08dc11b027215026b5c5870af62f726b4ce7b1d760c347504d6786463c7a35bc4b70d6d355618c8bc680b301647194d3582ee1d64a1e84f10725348e0b481b49a2f05ac1da945c9a0f3fcc1878fba99ef02bc053869699d3021468b47178496183c018804d01b654b4a6a411b8a7e49fc38b82f6800f187c92c40018002001c08d4ccfa98a0ffa57ece5122e6108c8dd4387870e0ef21f9c74d0f2d020e04183f295b3)) (q (ReplayFast.packedGroup 6 0xa863eb85da85130c2c843428384be0a1c14485bd0826088413280b505020a0c0389205058203240028043010a255c0148607054207cc0d581b107d203fc29445bd88262b1c7d442a180865062141c2890826097c110826501920a1c00280b505020a0c6fa811502f60a848c4895700e2181c38988c1078207cc4dd42a19d123664212896f0542564a2d3d4c922e50a661f28db88513097c11080c9050e001405a828105121eec00580c105821dac4c98299008625641dd83c119de07cc2d3429984be0a1c144876b05020304002800b13260b043dd8221019202d414c80e112b20eec1e08cef0152169e051899e853341d494d843709610a2614392050532010c05a931912ae4624132825f0442087c119828106d2181c144954726b650cc05c4289800a46240218029016a4c644ab80c905020a2407085a70172555c07f81b103c2431429480fd26b610ac2de428985020a22303c72f0e62078a2dec0b50502010c05c81b10e46033c002852907de181c2f68d050b7a21943968db91b620134a8488f50fee01b4017953490cb2f1405a839917822f0c5428bc903de23aa144c04305110a6605a931904be087c132828705020a641b48957000a1f5c0f192df0e5e06c431183b904fa268a14cc25f0442087c1328287016a4c644ab9189069a0854064800505020da44d78ec1091e03844328713053121965498c0d03de280c5f2886518113b063538c0e935f0324002843708660384a6092f70533078c4dd87d307810a1e12f822104460a6420980b5050201c4760861f088226bc4c78287107a1f5c16481d524f21762760c0b51bea3b04719428388262b1c1414ee39bba409c2128ffa9d831df43c48ec09beb104c1608e750507553c1418df49d83104c0f1871302f60452044c089058d3a663338604850f315426282869cef1e4c1e04e479ff63c44283902485330a0414c8e47131e35fa723c2990c3e097c1108223016a0a044c780710d261e243c9878f135e545c00283cf059253040ea85d91c0f130c21a49af800a199c16089ae942b12ac50a4b118c3e1fc214cc28105322c446bf423582be08d2588c25f0442087c1328369016a0a0421994c10d261e3c460453b8fae530439942dd87060ee2046c383011a3e8a14cc2dd04ca097c10f8223000a02d414080c92a524f3493c853b06d20f044e995170531280e6078e4718190a665dc80b501924f3414083b926320df450182991dea0c347544a03a04a3a1423b8ffa8a7702d4140952904be088410f82650d221a4c005877d0f12078c703843285bb0a0416e861f131e3a6216ec28125da0a0416e8d7f2a52032412f82210446001405a91892632280c4ab900307062c44349927901c2169c3c485bd04323a740f081e30a5a301c0df853b259d2c4605a828105ba35fc002952904be088c0648a03231209941a6821f2536524c6078c0d15c22f9454987d102622c4460383c10f2614b4020949485bb02d41408e771d820b72767c77d0f12078a760c2811d4139de12f8221043e099405a8281001639dc16ed2f1086e1a4c3c4958f05b939de219931912ae4f843c481e31c0f53041b4469597ca0d445494297852e386220ec6950e92181220dc41d1c3a106c70b441d9c0e449420e91369c0f106c7034e15a98e2a4a20dc41b084e3852703c41f223d0a1677882851d9d34e669c90ca9a6734cc7604b47968e3e7a6fdd229078d34ce06c80d51c2d281631a937e935f3b6c347486ba5ee10ca21ec9af0b510a5e0a58f4684ab34cc21e911281d31f4c3cb40b59e4a02d4140829701d2130412a453d83b607540db42979bf6095405a8441052e0a0497684c1019e0324a94931910d614f43488f051ba63f8c7f786070c3a095c7f9850b252a01345638fe48a7b37ec14092ed2312095434980b508820a5c002931901c2400c2de853d158e553a29ec0b51e350a7e73b8ae084ab37ec05a8441052e541c12a8c0e85134624a4a41a7834e066c0f040b5852e3fac70380b5050203a412f94e481d30324a948a04816b37ec14b8281016a033c064853d0086263c7038dd31fe20a247d28085017207cc074886b08560a7c7f78fe51d7700bc4834e07852e381a4c7d5291bcd14f629e8ee290d7038475d453d852e381c14b8feb1bf602d4064828125da0b2480186932312001421b80e10a7a16f606480a902d63a4c2de898f194e1a5c6c8453d9bf602d421b94b109760384064828125da0b2480195290d2218743499189052e02e49fe804108664bdc29e81e102ee0e247e68bbb178210ec807453d8a7a14e4435852b037e2b648059024816b02d4792c2971c0e3faa14fc2971e2e0a7c78240b5850237ec7928dfb000a0a0421b8043016a462400580c10667264c19983ee93ab27545ec4f319b1a3c32792c693016e3c7698b84c29e372b841d38bb89e131c544604a038c3a280c75f868e9dc70a5c7f54ebb8082169c0418ca6867b52041b4429785360a5c19e91449c8b1874a064e3da52610ca33bd0d306463cca21ecd331dc50f4607c8d70867b38f433382811d76032450286771bf6110471e90031d76032433382970502391434980e10d220f442f5861d067a088413285a7222a0a5c21e8eff9c3210948a1443d8e9e0a0410c8297087a1f543cc859f2742301a722c6771bf638f48018ebb01920a5c1408e451c66) (q (ReplayFast.packedGroup 6 0x9e600282790729415e70284791c21412e23390f0a0932bac5e1839d17f541162c7859118ed41060b7898aa07344ac8a2845f222938867108f471fd60c2c848502da2863fac70c820b22410fce8228eef236e11b48b742f18f3a0fcc2d4427984f20bc41c949b7936e2ed2599cb3323d540368068e1aa04b1a5c2a1500fa3a240948c7805f1c9940368a48fed10ba448a7f9c24920593b46159922907a533be76892b519dd3f96a898b828b8317040f14fd39f322eaa5b7cb6f17091f063e082f29f9b268c93a4fbf8d86041a7dec9a311813ed64d18dcd0eea078a1c0c38105e9023e047844e9f67028c05480289f6312045d14e1d84ae092c6ee4e038b0e2e12674c3c119d20eea12cc7bb0f35093e701824f1fde093470e424f849e09646e94e03a19e3f3c1288e0285530aa41e04f69801e10422b9c3cd0ae512062c084809da3459495a8ed09dc31c649ca4ecb9fda386c128914885233a1c1488fb09d370a8c1458e9a9d8b0764049876896a30ea45684abf8ade162455e43a187422b421b0c58706c11dce27881be87230e540b78d71072111c682c8ec5051a3fb222ac4551dc111a63b9873288af11c422b84691d952a86296852b033a155c2d6484996a215f455f43618b222afa1aec84906c20d74550436186c22f1a09cc1391ed10d861b08a8489d713ac0964e0f800a274c3cb4e0b9c16383c213842321c1383e70284211c1d3a2e10080ff0a550a5614a8e8b05220a8c7da41fd879607f27d6c66f03c53ea6a4b846723f53e9e72891d72052082c8c943a9874e0ea45784fa58e26050273bc1b11ced3e764cd93cc9eeb2c341b44f318e3e0da26c6cf311b1a0c647ba4f9b8e320d1a7cbc37d05ea17ec6824f7b8e320d2a7b4c4dd0a81151e3b4836489d3101c274854686d71da41b5418fa50e063a39fcdb903961cb439f954c9ea70df490e89210ce53cfe3cf86c70a553c964728690810701040414239829608e276fc45d23513aae160825a9d07547492a4dcd93461cca677c4551dbd2d1e93c92de9377028c4dd4b1f8eb2373257ec61d294e1a3a4d7c6c7259d255e6098bb90db63042350cedb06d10f960f981b487071dfc3a691ad02050d06a6088c085db248408142cfa47a1042141c77f135d030607080df03c102d625d944e80571c640f1400b859e00ac1418005016a0a04a7293190f76002c060899312b20eec1768cee85a30b1c16480531a990b3e14182cf00560a0c00280b50502032498c94d30c621efc3da800b0182003c02b899305a20ee4350819927990b46168816b168d0b469568b1e85333f847dc830f1e050a2692784c2811b5304219402b85060a04a7280c900564f3404282810506539401580a9000a07cc06480b5033207843b4829905120a64140828329ca00ac0548085000a07cc06480b5033207843b48957194e35343e9808c85130a0414194e501920b2c1b292fe811b0214140828329ca00ac054800503e6032405a819903c21a5c3b481ab011a329c6c882d106ca094cacc82890d065162144cfdf05123cfa14cc281050653940159493010a02a400281f3019202d40cc81e10d2e1da40d589572a9248446538d4d207e36442f585f50bee09fc1da87d90df60b4425d90691f6500ae015808d240900ae7558281000a02d404289571d3a02e49fe802b008601041f282991c66002c57e42999d560a0474e93fd010a02e4015804300820f9405a89570506539406480c12a920a6407082d107720df41c181e10682078c3c28a4890cb39448b9842523ad0a661408283010a02e402182992a9210c621b8ac687cb02d44ab808505020a0ca7280c91d0603841f287d31a9a0b2c1b2843087cb0a0414194e50192033c04680b52a920db449192110462353412988650bea1e1413f837d0706078416881410e5a36c429783e49d5702d414083c09d070a0414194e501920a6490884372ac138ce3e986e688631a7c7414299882a10c47d9408d816a0a0414194e5019202341dc900327990236140828329ca03243f8800b059602d4719877d0f12078c067861f0bd60b4410c878f0f2602341be83b505321c8c38a836524223534129804927fa22a46d881cb23c21cb439f8db900da4b2c961429985060dbc12982810506539406482cb03c6033c1688299068207840fb8b3b1e4a038455a809f0b123aaa792cb3b05a20a047928f5309323b049d74f539d3a083a792cdc709562cf214cd2111a9a1c849fe88a90a5e36c48f082990e590b4659082d117893c6e15f834a9d83162455a4d4d897e08c208dd21d02351d4e33187530c0917062e0871b0c092926a9a8d4d260e40aa4afcdb1039610846e3462b8a163bd22b8c95f1b4d15b6315856d0ae22922744c1ef13bd3a0e00280c10d3a274c39a4df5a6760e5c3ab86049b333ae475884631d6d32c608b86e11f052bf64ac8992940703fc96749af8f16078a4cfc50b0a1245ba4b7c86d08191c6638e87190c090a1e25582868b7b001434f869d1356545a199c7d3000a1cbc2e989d2853719b40f14287895a28fa141c287240a097c1418287050201c465883331afe16f474182811afe02d40d89431098e0a6a199c0b5050601c465881b12862130c141807112de010c0028281292a4624005833292df02d465881b1286250fa14dd50705362bf247ad44b0e712196875829b1fa5) (ReplayFast.packedGroup 6 0x34cc06c80db1b3949368389134a3ef004c4d74991a49a3ad24bfc2631f9d0a7e14f8b7492ef26444bb897e9b13002c6c4510b80163f9236ec7110db91a5634a8bb885370a6c93950e180ce29d2315c62b1cd53eb60d6933e9d8b35e45dc4d059f5a34124c8d0e11322381275cc1df1d893ade0ea89bf0369373e6e78eb708ee11e48854eb79d7211d475b50f38e9e0ee286fcac9013627fa82cd1f71d7a446c23d911698b3364462c4de5a1be379423a9058a1c7047c0c980590051437e871910b08ba43ca3fac58b0fe9435e0be8cfe9d5f1bbc37b86048a7314ac29c92849c0302bc05389a09bcb437c23190d69b9f438c86f847b1d5d1b1e36384ec85ff0bfc18c83031b9d0bfe70082ff1bc941f683e8fd1061a4392343cb1f0b59184e309868707b90d3e1a7959881a7034c8f7528b8f1a1a4a83fc61f24913d1626c853724ad389e30f8f4486ab0d5483f4cf999f23b625d3d2b3174d1c6638c83488dbb1c4c20744238dba108c72784211c4d108e213842322e1469622f91a4a50f377420f9006a50b14ac296853718ad45ae02183eca24b004c1f551218e320d12864cca71f6542fe6608434a16f08048f1508f863e4322828c3111e8d40fe17f831921810d5687e830d1fad0d3e1a78a8506aa2eca7e7c00b1626002ca97941a9f4318847a2c51d07cd18d691e92110a7e150431a903e99f333e47f58315205519de33b8fce9db33f64865831f22112dae6c182f896d32dac5b44ecd8e723f026bccc1307562b82677c0ef01e242da635c30b2115219e4338fa106160c8c828475b8e621e7c3ad43a595ca30b41d28bf8960b40a47c0830b217d2ab6847830b1e89290618f8aac947335e47f444a1895e2c1222bc45719de3b64766449f8942127c52c84a318d5127e24f84b7148121566138a3910a940868108f110a0640aa14ac4ab092a2f42147c28f052933568b5830d21351d6e3ad86069473127c51c462fa24a18bc7da49658d124482236c96519a911562368454a4df3a047f7526b8fa21f2463b522f8f021dd401550d3a9521f644724ed988ee3b626fac1d921a506760d4819d03c1322e296922f0a5531be0ba8568973b055c84e416f82de37d252ec1a503320782250ca5d19161284637449389262e72934cf250d251d9e3b39030a4cf16f484e5085861a421277ec7d71df947fe1b783650fae44be38a873294fb002c53e50159bf60ada7dbc00b16f13e867d08fb6976f2f345db886f15a53ac633589aa92c747fc4b1912f08ba3ac27e0c2d70249270e11589c29e1753dc15b430f9e1640541878fc0a4cb002c1259354a4b32394334525785361132929c2010251426695585fb213148de46f8d838202360a917c55709e9132e3e4869b099548ae14d8452951f165ca184601951618021a7c35b069e2a3a90ac6c50e012a965528bcb02222bd27b0ca790aa6144c00f947b08a519a637994a8853719a414d42ef85de0d2a6b6cd6d1ec21b9a0aac11102a9481ea5394a89d9b3b34232915897a72f4c2578495141d2f4e50b849717a512b6a1584ad095627e250ad5a7268628528cfc309063e3f0a774d1671dd2467a5f0cbe109262f4a427c84f1771480ea3d94a8899b174caa184cc85af0d7453a82d7167d47ee7198364a3d71de48aa51e78dce35328e3d5290d1946b63798738a34725644c98fb4875b0eb45e451858de20f3a643c0f9190d460e83482f88cd719bc3358606947312dc51c4601822218028bfc5a50a49458638a88e4a1b71cc486d515d8d261f4c7928732a27f3b948cd8465236d44c6a7684ab2a3d179e2f38f6ca25f47fc7574b4d8d16075a1b0c361168112462538491169944a63eb87329dd31184774512592b22742890c68b1f691d561fb8451089e1d5430351138fae130a878c15726313fd613a8ff4a1d7078415f87eea1d345c47bf850b23b1425616a8a2ea02313e48e74fb58fa63ed27fec993059519263248645167d3c9630e87811e49347e2f58d1e9feb08ac30248d18bf62342796c7bf06953a1e31b95aa8ee713dc3b94e819d020c741828f2c9d0342541858f4a9cff3a047438ffd08ca39fa743c45d08c23a1a740ce811fea11dc80850db8e5e23944d550d383a606ca65fc005197d2676002899c96df1d248694017800a005a5b5c68316d5115e247845687530ea45b74f9785563e5a52ac57b14a91c5e2138716939b514c4e649c98bda2722193c5fb064d265e0028996930f00144c342d980160b621c0c6cd070107ae0f5926482e7032c0b948218faa20824b0c4a32629256e00589608ea31d444ad50d58aa614442f68453003e17bc2794405880a498a3d5c7cd0f55434e3dc956c98330ed460c50cf801653ea536c4f714d917161cf85c4a16309148f341578016055a822d0450b1a2c2a84fcb01208a2bea7a0c31d063e3d026e5cdcb22e63bcc23691ba84f305bc13c5093a2de45d42848f549b1b3634a264fbf8d8a3efa843c15d27b13f1e18f83091f8d41ee54e8bc306b62cea6ebc3471bae1da283ad22f1c9d3e6e7cd8203068533be22b919d1dce11848b2445788ae33ba837ca9302222b82834c2b706fa0af2833d229056d41961ae884f1645418e2d885ad0aae14aa82ec31f060a43024d0cdd7134135862b485111ac10e8e1d99245074521ee1af8c2a8d0f21ec343505b98ce0ef282cc45f21e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c1108281055e09c415f891f2442125427b85930bd21b3a24ac495024e457c07a8140892b4e842368bca874b3c449aa8f5485f72cc424a8a24845700cc01e8dae807308ac15683a50d4218bc01c8271244254845984039845634cc35083a50c5e09c415682af0502199ca5482051f2a13dc06382fb1596499c838803906d90bee21992290cce1a34a5484f705f64bec66092f7140a26dc26c8c571d962c1c3568bc28c5f1a2c33382051f9a0dba1d2c22b04e234cc63386a1055e039424782ad04ce0e948da886f244254821d2c22b04e234cc6338667055a0a0431794a90b620e92317c22b08661a8433382050d1618ba350c22b1a661a847688e7d176d3e567cf8f9d28d12ede15780e5091e319c0648c0d055a09c412f821f04ce0da45db899d1f8e4f1c1844e7d9a6608ac15780e50d423b4427b825f0466031c156828118ce09c41398221043e0da44db84331f2a39f4a608c5722223b2a1d2c127136e4e841d252af897a0392768c22b055a0abc69986a118ce16c47684ebd840a088c1608eda8d4308ac12f82c10d16097c3338205043e088c3504d33a87e34cc75e51b5938608ac33382050d16468a699c9c3045609c4a1f82af055a097c11182c1236a48842638d33144946d633382050d163b6a367c6ad0d9d45fe2368daaa017029c55fc0af005108ae115825f159645fc598422b84562afc80580ad05620014481943f255e131c8da52af888a06b407d811f1692301a805c22b157e402c056943ea36b46d45dc4abf84560ac488c92af04be2afc8bfd17f086d4abe11582b1000a446448188d1255e3b1495992b492072344a5d890324054ad65dc93a108da301c643950aa567083c09389cf01f654a498c94b129521eec42d8524a55f001421b843325f6130c07080df13164bdc07f94fd12954a761079259939e03d407b80c0a2334964805d11920154966344868b000a10cc88c825f0c5f18bc1b7517fa9a6130a805c25f15962cc257ccaf9253a402a88cc6890d1600148d1833ca1a70cd4236508d977a2fe41ce8ae4a1170cec1b44e8d81aa3a3224ac2d5181d0fd6563898707ea0b12143c28709291b464e8892b0da1410e2d286529c7b1cbc39892589ba729fc98c4c4383b62a860ea81b285df4c8c177422b9c7a374c1158c431386480ca8b82c903aa319c1408aa09f2b52ec786d40b097938f611582b318861b2c0d0953d2a1e130c3af84569887374c4e182b304560ef49019517267207e42d88d9f25ce115a4e1c33d1187097c1b7422b9ba608ac46189c30cba0acc69582812976436c29695170352543c550cd9f25ce10dc62a906a9387230c11582b31ba634ac4e18363077a52ec86d8aa11e19270e461822b04be0acc6e98369066a0cec1de8b1f21a6310a461c8c31f2a08ac46182b31ba634ac1de836304be16f411182c921b6076c8aa839711a24832461c65d045708ac7f7836e8457230c023836506de270c63385bd04563a8c1648ebd2a0a38f24e1c36f06ca0cd41598dd31a56270a461c2b31ba634ac1b788c31fdf16f41634f9d823e04847ce48c391863e5608f81211d45230e46189c3877a16f416489c303b63b22786c52b22aa4cd2764d155072d24961638987058a1efc3dd86b901f2249275ecb31098a31540f24ea38b7a1ae4164408b81161d7a709c6cb02521da407c834a85df261c16281df05de1ae26f7d2451ce645fc92d4deb8d121a2c8d1836e9ba70acc3c4877d0f1e1a243458dd31bd6097c1018dcd06d137ae1b3951705a1374e1598a710f1e1df43c4836f2a2e1b9a6cfd50f0985240e86d93e280730cac73e89031fde3e547f18dd3043a538c01c49039b3e3e344814b33860e3c324dbc9b7166652ba4e1d0db06ca18dc4e14abf96623b146f546cf9bde367c36749b7936e52ba51fc83f243a149a51ec3ab168125b690892c125ed1b3e6f78847223a25b484546ad9bde3a8c95784610d5a0c3484644a18d9e149224ac4a1147a125451f4903a3de4d5441491192086240c70949698f6a25a2374d45b0dd1212655f88489cfb39f49aa8ebc92771ecc49d467d8cfa13026f4cde90b91251e25f89d08d5b1ab47644943928e250a8dacc551471457e0d1819703c13d6e18e831f1eb51b2e008946c8aab1dec36585549da7459c8da84ff2389116e8af845b1da54abe7f1908b061a4472956d3c7241a1b349fb438d83c20e345b5517b8ed20d2a7c6cf8d0c32183c8bd511188ca11dc3af9110874b0e9484f8ecaa54f15d403a4ecb9d964a7e7f69355222d2d265a4957097ab15bc5ea501188ca11dc8884b49a02214145a45011a02245d271cc7b31c714a762ba858f1605467e6b58be297bb16042ba8bdc9f8b3f144de516d964a2f6416a8a109f8b0b9c9224d9b9f8a366a861c8e5215142463d885d89e2b3c54190903480733e3401c50318dde1dd443689d0a03f1cbc92c4fc78a5648742364947a33e251a7e2cfc720620c148614309a03e42441848fc4a1234304182902aa03f451c848830d1fd538e63dc87bf0b812d9e6c182f6969313ec8b64a4190da181251cca4114712d16a8b8d7108d92cb6236921d037d2906520901f06423c32336c66d25052ade0cf8e3894f72f1c5b38b590ff229ea437cb45165a2d244378ab68d7b22b42b441fd8d7a07f294ccab5013627ca94ad4dd23c54a1649587969a67) (ReplayFast.packedGroup 6 0x3f6401b86e929151b5e18b831106323d3a350d209002e207233bc9ef0fda214400b825322fe005c16b88d10cee0acc33382710d1a0be430f8c870d4119de00b88d129ba0be491d8dab0dae28f433b4343868a0d0c50fc7b3170d27be00b826484f30bdc13c82f490a31fb44e788d110760acc1388e689077005c8f682b3178e375469c47ed8fda214441d49958bee265a433d10921960c8479d4851802e3b6241dcdab0fda005c3458005103a246470481d50d3e48ca40ec12717cd1fb600b87c1a4123d9c16b4741844e0d22350c1271b5626a44d68a33022e20ea340cf3721fa3f5c4ca90d88c8f360c179407580ea0f5c3238f108bcf21849da44cb9cd63bd42818eec88ff164440e424384863db21c8d29325ee0b32187cf111efe370c42e8f5e848746cc07890171dca1fb48dc42358c3e492482141ff9e923fb4191914c82eb198c9138391066e23920acd3f727ad02f680b91bd0bce46ca03acf471aea3faa00bcecb138600e40ba82ad002e3b4430f8a7f0d41005e4e180390c3e3b4476587d700ea17640ea94bb11a2005a03ac9c31d961f5c01c8ed120f24584331861f14fe09b42098175055a0ac43918159000a0f6433a834d13920b2416888e5042a088405e81db03aa08cc38994c121f2123c2b58281046a0ec4a918597123e01d48f088671b621cb46dc885d009a25c418780d5048607fa03ac075177908d61cc83bd1cb20b7c90e85690d0208d43e089ef0e82132c0f4809b08fe21443e48c1c89972bb45718ae709962b724f7ca9b15d2026c088814f1cde397442e8e668f83279c5188a2d263a289a11acaa3151608d46108af1187a026c23f423593de287c529823514991a063e08bc915a22ecc5dd8bc1150a07a41e286809e53484c7c44ecb850e3b4401c815902ea130c13682ad050241aa3ccc6890c3e00147de41758072187c3cc868d0cce29fc0ba81590566010c6f8d189059214f4059479982ea270c3e991550f312596111825e82eb3b2c01c89c302b2187c7688a7f0d1a2344331866702ea1f5c8b0836512ca4e8c021851121f20e440e88df082eb00e430f8ed10d1a199c33188d1297609b44e1815905664e8c021851102ea4fdc0cd8df10072187c346866711a205640028dab019a434c4c34df186c60bd44cb8df11d4505d6002895d02ea16b2768c0390c3e270c00286891f793b2e01c89c312ca4e8c157804309861684a6e8ea292cb00e44e180050c3e545c4b2868d0cce0aca066c68d297623444e480cd002d39f600f810709c2114a721d1f1005138263ea892b16e1377ea5b8c469b3f467480c906d2382111c7b74075976a2f045d98075177d2b0e7be91d50a0647220acc039158605646cf836f06ca1c5493a811f008a187c34686671d45367e6ef815900722b0c28c804523fe0d94091925b03f21c5407a834b008a187c1f589cf1b3e42fa6efc15906dd2b0e6a78038949f42d47294a458442293a509c2210e0515b62b68a4482b32b0c1568039008a187c1f7800502b21a3446889c92aca0d8c6ef920d1425377e08f8ea29427048c1de80f71cb105663448789076e3f34509812324b605644c94ac38072187c561868d000a01141f7866713920acc4e78d6f823e1112561c0050072011430f83ef0d123f346d189691ade0da47048ac301f22732561c93b000a0d2c6ef81d903a6077c56181b9042138261b491f3044e1b4649d86d09bbf25a46ef4deba36e46f427d91b29bbf24ec31c86d09bab09c44db42419f1a09022f8c09b0be136b67a183232239335688a93551fd5310666a8ff682eb05d435e4ac584e62962561c005139e029c4f146e58d6a0c34372820c8fdb183c3f64a138d121a2c3be8a1293f71e04818403980722b0a4fbc7d525bd102620989f4807327ec20482b10072104c6d64409938627ec01c841313ee038462094bb158a375420481149bab1f5c38985d921861cca620c9fb13ee038400289c30d161a2456287d318823732562c039082612f24fbc9f7056600144e1868b0cce468a4fbc9fb1f3e00e463389f7267209c49b1436784be0d9a27ac52512f613d24fdc9fb1587108c01c465b9586001448191fe80ab015432d4ac3800a37aa4fdc039082613024fbc9b70e5527d61fa8ac70bd656a24f1c19f21c520762be8c848feb27644fd89f713e2278c4fa8e0902221fd43e583ab10392ab66f98a9292f725ec2964a19855e534a509c02b06d110be21784e92b552796556831d060a3ca224dcacb066a126a36bcac115862b1455c8abd0db61b5a3e0c9e51432285c5098a0e8587247c16187c09a6706040c28f4a94b31ae41624a4f85821c0a522ca4514b215dc5274c5784ae092c6ef486fa22e1184896453ba4520aca24acee701aa390a01cd1191a56240c24a82b100722edc01c853b04be47fa29dc0390a7647fa3a2c2570496375229dc53b043e130401c8745264e0da23a2c4950982446401c8369077a545c3a290f88a7700e4110821f06d214ec219468182621a0224acc5710de097c24a8c57a2322f366958902976f07dca874495892a21be8ff8038892b446469589030072087c1b49119092a1f5c39182810e66545c95d85d90e2621ac76281d502f64cdc806891f06122f342c88ad2892b00e410f836922321f5c39187332a2e1c4c43584950d9f4c64350c2c90c5f13040ea90f8892b)) (q (ReplayFast.packedGroup 6 0x1a1c234861d0c621bcca1f891906d21a443f881d516b632d25b8c15703c52d6e19d8f2488d31a1c2348b5b0866230438992f704bd2d6e32e8468969b07c474441ff83fe2ef2240c4810b1a2ec255ecb4d18ee15ec6384ab7816e010455b4a639242158a234c36f08d2298c4ac87750e5e1cc430e8005086629064728a4094c718c43f384690c3a1c041b784690c6200146d990da88d30dbc34387d308d127be10c86fe92071e4c11e46878d2618c606681d7047e18c20ebc1d704ca001448180168ceb026c531445588aa3ba2318c26503ad15be34383bc8ac315bc8cf442f990e403a199c5b50b7216ec63041d78c6227bc06681d7076e10bc12982b1055a001446894bb0e72480c96e8435086e27741f08cc113e62d6c1a78ba683af10bc06682530562001431883330f1e1a24345878903ae0b5c5d389f2866703344f78631085e094c1588675000a2344a5d8739086e187496e89dd16e21584a0483328c6310bc06682b1055a001455e878f0d121e4c1d9868b0f12075c16b91031d6a130c23285d921de074c0ea8de908a20b1492280190c612af64f7842f0e72187466749ef885e033412982d7056226444f947f58856403a318cf9b0c6115d62d88e7d10b512567f98e54885f033411f80390c3e29fc346866306de181c00b433388fe12543fa423f8f1e005a066c00518e6187406686890eea1e041998575047e27bc37f8ebf085e3aac683442f800a0ccc639861d019a1a243ba87810aea08fc3e089ef0dfe17dc75f81bd04b60b04159881d262e029c05784c3085d28f698b812693df1a246a28eae847f0014639861d019a1a243ba8781047e15d64e989a30ba508fe066833318e61a2430e8005157a08fc91786ff0d8a448492a82c125ee341c219423f98e6033455e83330f1a187400289230dfe17dc36186c51bd2158411f921b2746094c0dd89ad1b5635844f78a3c847f31cc066878d000a18743ba8781157a0ccc49186ff0bee1b0c6f485610d8a2f7c6a6823f135a36ac6b08575167135868668fdb060a420a5efc6ff0d8a1b0c491800f003604a44d68dab13523c3c5358305022e3c7a55ec0cd18e618740028b590dde27ec21a8a530986075448c4333819a31cc3ba8689066619743ba868906660dba51ec575157903360668bdf04c90336639920318e61874066851d07c2148c46894bb14fe28f46f882b2819b35840028c730c3a1a3406691610fae50fa6b0d20718e53516111825c9a0f4e8c15940dd83da0372667c005019a3bf42614bdf979a31ca585c731042a0b049b94b078c6e10ca581c9b7228115be6b5856f17bd11fe23f8b07161615ec581453ba50614ea580d09f16024112643ce4d01aa3bba3b7c4850ede24a644e8928990b161c2c88ad6932b2a0c3748bc6892b265424a4c7398e608f263ac24b04ae36ba639c0170e712f5e6398bd70b1a2f8a639c5810b0e2f6a5f3c1ad25292f768579135060a406222dd147227a140c7a34243848644ca22ac45508b52f564d1873a96131e945844b718a3a2d963c6920296c70bac7214b6190f24c14096923896b73ae43f74b598dde1dd43c08946969b15bc2c38c7295e316042ba858d19092b9e3448787169922666838898959f4fc4329447f8b1211fa566c7d516e1294e0028ffc82df00940b744eb82e213aa2aac6630aa9272600289c8949b15ac08149e9840e27a251ec2051d310dfe1bf8f5289d317bc27449e18796333a456c8ad1ac10e0e3be83828aff15fc4f040c383a2030a33bc7d31c1d11c6329925b23d90a4633b829108e127be4f781850306398a519c20b1c3528c6165808903b63c4a1cdc3a707362b7a516d51503be4fd2513c121023e00a24f7cf33219a0604756499581b603646d449258afa2b32145c2a31d2a0a2c22e8e9690a3055c163423d847a5394428823d0d012146132825f23e60c22080c2f705ea040496343a1976a0e845ae483b8faa16546a2475380162d8236bc00b09591b465ee8bd517ad1a060058b5c8cef3a6c23844ad96b62d8c5b08b65254e2d62223c21f1b1111169f382290f7e26821dfd16720363b4c9aa423d802e08f41328daa847b08f425688d10cee47b473480f9241a09c415993f7088a1ee4700423d895a2344a5d86770ca61f0422381f5047a0abc0578bc90d020efc6f846818b422ef492f9108847b31d40fa86530376310ca0285a1197e13cc11e8bbc888f194c1408413142a111c333907909861a02329c8670dae194c71f8f048ca70c541898f188b473d047f083211e0512b600b8677262e168c33b93410d1600142568dab1ece4f1c32982af035a01044928445044603ec36846538cee4d042d180050d1612b46d58f67278e1f0414084130566194c9878d4f0a3247e44ca86d08ca73f6475a910921ba211c28284612206348487744ad8b4619dc9a093f11ece094c25684c30dd1168e33b87530b4625a432982af015e37c23a9c7c119f2285426190f68dd31ba4ab7831506323fa2374d56f211e3f5a33bc677002e33e46d546a18ea60e5233bc0171ece19dc00b86a10dd21fb626182871b191ba64e7892d27e11a8633b8a15178e482400b86a1088e0abc1388f3b21963ad4542904902fe1fe4567444785020acca5884c321da3cdc7eb9053088e43f2350d2090d4213dc1198017139e0acc13893c710761d748848eb52102) (q (ReplayFast.packedGroup 6 0x106c21b929b0fa60de412f82231b5e086417b846d1e260e84206441b9d3a097c00280431336010c11193830f2e086465f42959b5a3f8a042c65d06c602147cb8ba6810b041c07483b9011a02140218437084629245dc4085aaae02e404292a281d3041c12f8203052a19748aa87d312b2251c0744295855614e2083c41b052a041c046825f194247cca8b83a90d2615d448b8423086e14ac0df8c4e8837097c08391f3011a545c14a9339263226dc157891700ea2f1214ac3c1020e097c8f983bd2a2e4ce2083c107052a02342368a7106d2545c20d857580864e0a083c295011a4d34052825f06f214d4538846d06d2532c8aa8adb072626dc8a081070837108c21b8bb8820f16c420d8511020e10d220dc393136e2b6c1f58bb90bda106c8a085751ad50a561e0808d06f20aac1de8b1f072e1ec4966856f08fe292414a91b6894f386c1de4107820e35aa252c6bb17211036067840d096232121c4c61f00710d0625284a7175d07fe28883ee811b02341b1865c811b097c1c4808d068207fc1b484bd22ba1c4c435438983fe263c046c08d03fe00e41c487990cb90e2612f803920f2234433382b301be0384056844108560e2491389b719d112b652484ac8e1f033c807408d84be08840ff870f2a52379c53883410d2612f41b48157011a3b3a387c1ff0cef0ab429cca712ab64c621c4c33516cd0d060ff83410712347c10c869303ee03245388cbf16ce0da423688f91232280c0df8752871312ec0fb80390882543a1a0c1ff06821a4c3c48b46868307dc158950e855312ec2064241a06640246f1804d258907fe15480e101be097c1018233019e07fc25d8ac7068219741b18389015250cc1f4824104423ecc07f8d83037e1cfc08a8bca87131f5c25d8ac727fa3a741c491552a2e2d1407493831aea010c08a43898782545c40793188683097c0ff84bb158e0aa406f80cf015a19743eb91552a2e1ccc25f870f132e4c6499c85ed055619dc58641ff85520d04584865d06c64554a8b80e9097a038406f825f04060e2402d842b25ee26ec1d48539274216c458081fe8713097c0679319071211b44a54b0986820aa407080df04be02b405580a50cba0d8c584805b0c6e35ac07f94fd08212c2615a825f07122c22586c9b719692c26140915501d211b456d80cf19d226dca248b0887130e24323811b194e3162407d155118249c438981b105ba3a740a080c0868312f415480e101be097c101880f161a016c31b841113760f041a0865c961b203c15480e101be10cc021955701822c341b491552a2e4c649c18e0f036249c40678a4912972da47d3480f8552038406f825f040602ac052880f00b618dc2088d6b0d2e03fc827894a901f0aa440782ab174d203e140841304be08cc8f980cf1492203c5e242a98552097c15e8f9f28d2197471f915501d20ea45638ce89c7f0af432e8f9f28d24554a8b80e907524c649148ce908562e82674c0cf196b01d4816480f9f4e2604aaa86a5101e0c3e02691908553097c15491f3061e03249e683b906fa2e9ea8b9318861f097c8f982b718ce41a41de926d0fa6526432f42a9818e3e7c12f8ba70cba0324a8793cd19d207dc1dc82a904fa3af43118cb5240a0c3a65ac3df09792e9e6338cb50cba2d4e15b825f019209d413883bd1d7a188c1ef8b52961316b480747a596121e945d34cb598ce0adc1408cb50cba09c41de830f861e10ac02a8e2b8e262302187c7231ab20c3a65ac623056e097c101865d044609d413882c11db60ef2492c58912492dce1ce8b7287370e6c65a83a09c3f3bbc8e991d11c9a26248c74e1d83e6543a70dcec906d1385e2198d1f08212f6e91d89b697b32f6433f8bda8f2f1ed43dd87969c1f0df43234dcd8c4637326bac0cf130a0a7c6ba8ff09bff1d3c6fec7d50f2d37c680087389bb7264c3034dd58c421cc43358e7a9b6721b420745e78bce2ee26d7c0050c464a125f0c61517c12b9e3c68ae69b531d3c0744d89a65200e26bace1f229e082c89348819102431c81b830b1f1d35861d4846d1ac135ae101805b005128ce891914914663fb26b0cff9074132167f491371c2e082c88f4b178c4222aa350c0050d4112062408fb0847717ac11d488b962e45c22f3c88b15c10e261c48646875b179c46d43a987520eb21d3c3a716e931ae6358fe296d3002c5b443a7874e2b8256dcc8515b535367248ddb061a37f26a2c4751dbd34a68bc84271c550eb61d68b5c854b34a41524ccf9d023f24937455b8ab6023a65acb73073a2b22643c039056d31de57f80e898e749d43d987b926ee14843cb4c57822a2dd25d0cfa917410e6e1cd83a092d750f44b5449598ae12525f1ce1d20e92f865ef90330c2240d25efc60f0c16182481b48839106409a56dcadb0b122f8a527ca4f17c22f7c8134be1a50e0c346ff841f21410a5614a8be098e346c4809830d215524964928baa98c347645efc30d21792cce23d8465235124764c580c6892724742498bae8cef455433b49e593ca3f0c5998fe8974f15f46404a2f974e07b45174ba7969a2a722e6c7cb0b991d167758f7302fe44e20c8c74503212d6e23a845f1ec91f9e3f394e896a3517c5a444dd803e1374812411ba4fe046a481c78d120527be184920d00e90eb61d68b5088d318c434384690c3a2d6c4f787750f0218c43978b7096b7) (ReplayFast.packedGroup 6 0x437488380a708ea117c88190ef0b3a113a0dec235076e089c90487d3037a009a1a4cbb519122f020dec227241208d41a786eb0de2265c06583b7000a264c8cb87d317fe113c13b81bd2a6109de3a5934e844f08d405e83b7000a09dc2d291570dee4ddc37982d71c5e0d24113892b0f360dcc05780a71ade375cad8802886e70edc11a85a526ee02f40029043240204841a38b631bdd0d267009201069109dea99863b05ae02f41f98277247a0f6c4b3886b04c50d768d291d284ef08d41db86b50c760edca2f83af06ba388492281051f8a13c413b83731ad649fa1d7c0bd25d61f74874435d978e02f411a945f07e618ec1ae83b70e4e20bc1d791471e8e451423c93970a0e117c761914128f244aa417ce4720561f762ce89bd24aa483a1d7c60d05021d740bc83ae8d6b02bc15e43f3817a08d48b98df7076e05e41f9463b952e21ec5de43f3a22a0d74140875d1ff60c441d7c20d105e21c41d74235846a02f401c868b262e18ec26383f3055e09941fa841505f50fce05e803904ca4c5c11a863b017a1ad426383f28d6b08d498b863b098e315405e8039000a2b9c87b842320c918ee11a9317015a4aba11acc670c6102f61db80bd046a18c4056863b1b463e7c2d9463b817a08d431880ad076e310c9c440bd876e1f7405e86210d6a18eca3a853d168a145cab993770a86096497b82ca8d6b02f43ee8621246a10d45a987dc8c77486c05ec3b7017a0af2276c36f1f8102f61db802311822d4c9309157168a17b4939879d248606b4056800505024c5c3ae817900ea02f467b8543137a0a1c72090ad237246f480b91bb233600c45e386b504a2195c069863b0ae502f603a84ed142a02f25a9c0ad1e3908d611a932880471ecc0114b478c620af230bd10921ba43fc30b8f3a846b110411a4b45815e0fba58ccfd508be3f7a30acf5b0529034e30a80d2949f0014009801b102e348a4f7cf5916b63d5c2318f50803b0da400e836e819b12ec066426b84d61e523b9c7bf12d23c9412c408fa51a023c0da419ba85a1312041c61f033624dc23480830c3a17bc3b994e51afe1a045388369241a293c02a871311820f044f747738d26187430f819b126e11a43408a4902ae131c3ea8df90ee647f2586c5450a821ecc3dc856711c52c261d08d389227163c2c48ba28337066c30e808506de0d9438a915c8337187439c8b0881071a4c0418b0d1f3e020c0cd8b0d03e618740dc8789126e17ce1b5912f13850dae04283648107066c586861d0be61a4c05480a3126e2c64041891312762304042836b01812c6658686930336345c80190f083372c3430e85eb1632066c0608937010a550c5ce4b19961a03249e68b0d9b92130a584c00b1fca04923b9c1bf0ee64874922924b137924de1328fce8c2f00f430b893696073cec7c18f7f0e7252aa580d21d287a4f3a56dc43507cd29e610191848fcf1e3c3f34a338dce3e92515c1ad216d2806389910103c5175e26085d6931f10ec4b0494b86c61c549d549478e2a50822e5c6650b9510be005842e901f06b494e4799a62e2c6233bc0390d25184e00a8025025115562ff802108a5103620691de8a7345a48ac846322c9129e23a8ef888ff11ac22f917c84b31ed412c440d881a49448b9440d88ee11d477943bf81fe29e21c9c59309b228ac2ec87b91d2109060f18337123d062601b91ee80df00c4037416f9722280425b8b8e81d30f145f240c38a5a155429540b983d2026c0c4408581d20394042865d018603a4a4980410f7a02e41578ba681d30214002816f1c3a197404287bd018603a4002816f06c6090410c920d04821a4c7cf8f131f4614e2120c03907120acc33387990d1905be06f80e1253a064c10090c904bd03a604280e91c3a0214061865d0cee347c1dc8363043248340b786930f124a244548e17081e002c62b416f9bce011430f866702de048a074c1ab2539030e07480c3292503a6061865d010a0e4c0728127048231cc1208041041e03dc92d843729960efc0748423136e245c60743bf824e25ec10742418f7a010405c8281041e03ec92d8127086e532c27b83630466033c15589f5082a10343ae87d3125e2ee422784b118820efc6a69265048200ccaa88fab0c2510363de80410172083c07b925b08190e4e06180e50cba030c04281272996147c8aa92710ca2011409180f70aca11fc92d87bd06c602e420683931605103615584a6818710340618e1c8e7f002ca4e46bb835e15d68aa927080db01b49659508818710340f980850082037c06180a304020014252c0290837329c12f440d810a197420d840d094a4a7435d812718ee45541d485750e7e1454063825f0ea7413c435473f810a197420d840d094a1aec0938c7722aa0ea42ba8525082613dc119800b04be4a7c43584d908fd15d600288a9024e033c32880450a3e10ac92d8d9508fe15d235dc12722aa31cc1d486bb0e5626148a246bb800a22a409380cf0ca2011428f83eb0246496c6ca85eb2a0a11fc20785759b3628ca252c0850cba106c206812711520f041dc87d30e9e4a243ca851f11821c44786441b810a4a7415e8085253a19740428b53024d103694e8bb682a704c40f387cd02a50d060fb8e5a820f0d0425240e99e2651242d6408d88c6456a042c08d01ca02140469492810b0234083865d06c6021407493fd1d3a)))) (q (q (ReplayFast.packedGroup 6 0x264c98c45778cce03342bb4b9183ce38ea5acc011003e284a517c011145d2d361d8850896870ec41c74b2587660a2a58ac6f10dd62e3a562c7790de21bac6ed428b819200141454abfa752087c755909c94e70f840234a5f83ea1684971937b157e06ea517c01f1589284e50989cc940f3634a3782a48b171c4c9f241eb8dd61bc45818364831f04442c583ab174a07ac06c818e93c741dc6e242038c3a080c3628c330c0a1dd43c084be933f2b1c08a492d80721ad2474c791078209c4a774873819a4da2437c3051eb9129e25391a108ba46fa435cbdd13ca21cc8178305213611d4859475b8eb61bf241cc17b2a0a35aa408c5051f051fde20c883889e3123c35584f08feb033487843a782ae4c646bf432f82de0cbc5034395874e2ee2188c04524b50a4618882fd06263c02145c27105920b1411087bb125a41041ca412b9cfe0a44145812b11d11c2e1d98dfe8c6b30b433f8c28871f09c41c781db10d51896a798fd88ae7088452c450984e20ad2248c4911685134e68282c126ad110e52f811914e510fe3fa8a8b14c90ffe1ce8a2082ff05fc56443f98eee1e0c25f41858a2e4c4a0bfc17f1e9a39c40c28f86830718d4743417f87f2060c0bf8ef687f33b1c0c0914a82932b0c28484fd239d050e849899f0a0e4752095d01110dd01b620f804d00d904367378f85001634cc56440ef8cbe1a4a03fc605125623943cd407da1aa14441f7801100264262004d1a708ce00247784079835a49645ca4009a34e117c8b891a708b200248dc4049a4b2478a004ca2f008600240958f7e8013409c517800b28ea47640fd91a7079a00ec48288291062489440287f70092472c288935b2486104c2158e4f2322013400480790fb601fc21f90731c5a0ff4826852f259e454c15f80fe80f3393c8c8803b021a2f8ca564009a04e464402691cb244a0c8c01d8d851b0e07ec8d383cd00121f6c07580ef259e42f493f82f6801301340048079087e01f465683fd07fe05240a1870b25522042024d027234e278c28184430d6603c4191803b03f60f3448285731052189445987db09a6012429783f9232210ac2074a2fa34e118c8e8412b8a3e06b492c812a8e4b53f439249e38646184435985032a061352274c5fb09d1197e3c6865e937708144c944a788d6129a26ec01309b922661018b5890f71f5444c47578f7e21ea372cb4d145d19861588e7686ff1d5c1bf4601875618020bac66102e91b3602089e28c27184c709460383e626ea274c60309d1186630c86e4871b1b341c64b03840a3fd20ebc6930976075a57cc4af092e3132529d06f1771277e3799270937307dc4b3c593242d244615e88d3819a0aca44cc74d13711e9e0fb8039010a1f5c71385d88917165c1d88d34817302fc0af843b0172204c44f88cd09161e9c48848738f3a486c43943418d264e8c1a084928feb079c0f489de8acf29c41b740cd8ace03340fb82af2a1d159e06686930b664e62066c7f511a61fc430f8423159e1a4c066837901ca14d450c8937200622643a7836f0ace1f4ca8b91e691a70abc07247f5819a199c2d987f50d1a0e2450c8ecc8feb16cc15680cd046a1fd44b484bd0cbe0b04a8b8967024e0dbc5658653164a29cc559811316051fd60668a190b661a2c33382051f6a1fd41b782528feb0dbc2d982ad019a33e459045b381061fc22b3cacb162914ee1c4868c819b18743f882af01ca03345db84bc885f032452940cd885e094c1328e65055e3e7c33380e5215216cc06694a90eea14ec2b388490502033c3fa83d2885f0abc7cf80e51cca18743338205007242a4a5480bd0eea234c1f383ef019a10ac008875f0ace2be421748d38eea234c5ac88c292b71e344ad4b8f8192265a319c5430c66150251bc7bd13d1215622080388d1f303425b8c0e8aef18c4347456d90aa127c2c185770ada31942518c80906f51e42a985fb0ab213cc8a980fe89e3039451b406f84a20134018806f23de20dc42e84f103da20a43e694b327492da6332855325562fcc00f84f311c617bc3c394708fbf01343ef946296c74634725841f23952d6e2338f6280a725740298057034d2c265848bc6924b24945644b0d8052016434b8e5f16192d4e0d6879c84ef1a7413b4b178a462c5a5a2d3171fa52b9e5e483b715a11fee0b592ad071d1ede3db8dd11fba3f449798f928f6f1fec9aa8e050f6e40ea567c61f010610da55dc7890be525b64b687890be625b41588936943302141324979810a0dba4b6c96d010a197c49d952692db24dc32f82af12d24c6238ccbd52411197e38c800512b625e4344868b0cbe10d4132896c8cbf1e4c002877b0f0e1c6425f897913a2256c13282530cbe203c3298b208cbf0acc12982c10cbe47b4590497992b624da38cc9670e32256c7e7471992ce256c3458793000a1a2411b8a19018e0acc38c8271159e2c824b3c08504b5256e3c385f282cb059455d8ab282cb04440b2487b8f660cdc6b8487189b2164ca1e486ba71e4b4a417c1ff0a2247da3eece390a7d1076331841c849b002c12488368473093418b82388dab033c140898b009220da35ac61d233238d43038afc8b57256c36a882889e3183c1289005083e16aa1f9c60f0b5656e21d7c60f04a2107c026806e86e7002c3558b90844f394c8ba842523b106f60de8235017a25e411a81bd017a) (ReplayFast.packedGroup 6 0x356a156c03719790a9e67988d4806f1ff44018479100600dc44a8d8108f6200a0e6c519235d00de69d850509aa200c1538d8f006e355c9ff88bd106611ec6af88fd199a368467240379a76141426a8803054e363c01a81cd006e192c1ac82ad08f636042dc85b50b3222da156cd730a8214fc15681d90f72159447e8cd286b300d420183588c9716e41f18d7b100e3262201d4010f660e4a1acc04f10f6200c04a85bb0b7248a46318685056e2e620e2c59703ea424486240378b7616dc2dc8c5f006a16ec2db81c5154e35cc35993ff117a20cc2a0853f03a61ecc38d85d911fa0ab46618ccb006e22e480e8403198e08ccaa18cc4855b4ffc45e88331b4233b20e6c88d111220cc3f493ff08f60ab46bb8da111fa33420e2d40f0b6e16d46298bf5182e320c557864b1a960714446888910661fa480e93ff19d507161ac81c5039a1e8c2dc84031266505ca3193d2916f31fc457c67f18f922b62dd85b50666136462d450588ce200a26ac2a71b1e13dc28284d5282641548d78d3e89ab200c15384d508f2225669d807d08ce356a26ac4d509ee0f8c6b944038b7616e42014807a8c63522282cd8f054e141427b939d235e34ea153c04f054e362a401c04f1b150a9e26a842b1a960a9c6c344d588f234ea1fec42b1a810ab66728cf100fa33aa153c989193d0626153900480a311e46c5404f80a232f40c487fd009e1994156404f809e208469d404f8ffa187c0278189248210ac2098d4b0b7616e426a83fb07fa013465244d58c3e221c44991ab0fe23422027c04f1a76014426a846119791b663c3869289ab1b646ad404f9b1e062402786d909aa33d4401800b1209200e41488910c3e1fc46b191ab1a19135630f924919b1013e83f8cd31b1e014436c861f0312013c26a8d5b08ca360226accb71956323c46a8829112246ac3f88cae809f014436c92e9256e32f430f8d8f0b6e013c6b984d5100622f46928ce4900716dc26a88bd116e201c4198893100623548d58cdf090e337236cc7fd0cca0624156c0830d21013e0278c988313014444a87fd0312199401a82ad25d200443af4545819a4c62156c61f0b7616d431884bb018e272c1998e390a8906260288cbd112a363c02887fd055a356c44a8d8f26524ba42328189009e32642888ca2855b187c2dd85b70b6a18c421584bb018e3e7c4e58c6506664b8435e88ad24c613944e88c5b0db231a20c4c46520fe4ca427b81891ae614446c0418980ee0a042dd85b727fe22f445b88071066224c8d5844b0bc20ab4661824903110ab61408803120a337c1568cdc912f03943184895807234646c38d8f00721c9c39c85bb183d21ce00289a2904311846ad44ffa4f60fea028c4ff05620a0443984b900a22e2c01c831f128a25044a886e91cae20a444891ab296223ba18fc631098101462dd85b5183613fc0288a19015a0ac443980950b7616dc0e287a30976110401c825316962ae4173883b165e2e4c5a74051929a13fc4a08d8f0562014418f8873128a02b414085b504963a7c4148891235623bca3f82e7209220844db44ffa9622e9c349866109fe002c5a2889529f22984664489599c616dc2dc85b5175222bc5d544ff912a2e9c27f80e11b1e1a4c44b89190979225e06f80e10b76225c0058b96912f038c2858cd2912b2e9c27f85bb0b6a12ec0058b9a89ff1a4c5d3866111de13fc4a84661a74625b422044ff9b1e198428284ff0a1625244628eb312a519864398945235622543f488971066363c9ff88c508ba25243308eb300a2254c01e88e112812e9e34994b1001602dc5a2c5b70b6a2d125d1c41707f521ce00582af0b6a2dfc1578dc910e52e763f493c0964b002c12491ee811b3514046917286bb0d748b74afb8d2649a476a4ac39fa211e47ef4aab85e636f417a44cd940a13324f3c009238526b6583940a8eb751ec3ad4985930a2c9a3d6c0170d2515fe0f4857e8d5f18c46c443ff93ce0ffc505463581ce26b2301c0390579159e8f284328a9b15ac4fb44db95561eb457d41ef8052139c6ca41cf8c064f320adc1572311054e0f1874d24ad043e3e4942281c7494c02080e281cf039c0878ae5024e35646148c2b0c762a5c0ad8c070c8a054c79e856717d1056e0ad800b16f218ec6148bbd152e073c592954717f2309c1ce86ae839f18ec59a836f1b6e0924781415b98562ef437e8c2d0db63e0a087c00b18ce2de2073cfb7039e039a035c06b06b60552073c0e7091e30a461387d1152e07bc0648bbd18ce2b940938d590b124d8446c881502b602547cf835717f24cdc087869d185a18d42d884db1f0e1b4c83c80390e690d5e1ce908682b715341ab8c2d02b62b0a073cc29184e1f440648bbd152e039c5728d5901ca0de404a84ab0a9a0d5c6168ac382ba043c5fc41cf8fae07dc2ec81f7019215ac56181cf2406545c06682c89587305498b8cb9024e3564612897508763d8a0e7cfcb180e1f5c6148c2d0c6a1f240e789f50cb1073e60a826704e248a45fc91a9039e10ec5728bef184918e69bb863900fd0e060ab82c885331e748798794830f0a640c38d2f1f05061e1868d66829305245618f8309f63dda0a5c3350701051e0a3814b030d2e369f284d91e692e2e31884409023141c40844eb803e4e5c37f84eb08a52e2618c8f828af32e245c5857917192e560808ff88ccf)) (q (ReplayFast.packedGroup 6 0x10ac91a4003800635cc3fe80330d8601e40e6828f009e15aca75818508be362a027c079080601441f88115009e489443b8d870c1a0f741568cd2851f01e4201805107e20454027922510ee13dc1ee860d1b0d0736019802103130104a3041858042360441b8d5a80f334ec028c0330c42000c01091e50a2e35ca001c0210066132400194750c42360490d923519a6104c27e8189193d000e69d80210066000c28084f90ffa334c01bc0791b01000e0018877244a00da001c5b70b72014426884cf0006178c1ee8419193d014645a8885006f2e8c6c34021804206140288d4b039a334c28080371b0d073601987fd039a0b8c14785d105ca35ca028c0330ffa0a3c0e682e3012e173c2e8855b00b225bc43682a901320142172c5530ab20efa171cd81004211dc65e42ad8a0e3602147c5b70b6a16ec6328cbd051e008423c82ad0ffa16ec2da84bd1552104c1718d8b05ca00ca171ccbd013e00842308185199a044c088884719c90a3e14785bb0b6a2bda156c28f030a008465e85bb0b6a2bdc55482ad08ee044c66b42ad830a00841ec85bb0b6a22b42938c5a80a300840288cbc851f061401083d9197a16ec2db85b518ca073423c82ad0aa6166c2ce8c5b051e509466d42ad8ffa16ec2da85b718ca05b40c283e509850a3665c86fc830b06140e6c021104232f20c2c1cd051a0612058c3930f6602c2153c53f143e1502146c1cd00660a9c28d828d00650a9e0198665054618740e682a70d86408c981855d0abe00142e083f7107a29fc008823516c10a9e01981cd05190a8e30e87810d190a3ea468032851b199430e8de90d1907360198021197a11e41728d8a830b008465e847908ee364a010cd3b004232f43fe80330c42104c1f3851d193e36046c38465083e356c01a8d4a81631ec45c640998f1a1a1a010cd3b0ffa00842dd85b5013202c42b581cd189615ac7c88033085606120e6c0991f2216ec2db85b903ea06d40b681cd08564aeca228c5e839b00cc31085b70b7231441f38d0b188a493a0c2c621066615049318184816300843fe8099006618846c0851d1f4251f42158011002a02c40e68439051a0a9c1478597089d0a3e01080330da61ea43d185b90b6a0a3c63f83990eda24a415142a78fba305ca7342a3897216e42da88af08f90a3e2dc85b51bea1504617428d80661d743c687911a424c5c05e828f0559073601985b70b7216d40e687911f324c5c6fa854118f5073601985bb0b6e16e40e686f929ce1b043ee863f18bd07362dd85b70b72305c62f803302da4a5c35e40b1806651f4009851d1ffe16744ee4099806632f404c842b016213dc28b81cd1922325c64c93dd009d07366698d4b031313544448b9d1ae502c665e809919a610ac65e81cd031233b46a58cbd09aa22344198d870162349a0c4cced0856062444685048313361c4198189200a0a046c587e7006507362158ca51926325c1fd925d111902c6151831d1ed502660198fa10132334c0c08d80813316ec5794021806602c401085bb1809008665e8099039a00cc1538d3f197a11ec6a1802108ca34c20e6ccbd00660a9c0e680331a62148414684671a850a365b28032839b32f40e68033054e32541fe92291a0233841469004839b00cc1538ce100660a9c4148891039a34c41ac88b3243e48a4680840105c654446a182e58c3a42e2171c03306e239cc687830505ca0b8c68d84d70f223d8469b440180660a9c4148891039a34c469f802108f6350a010c0330c3a1d7ca3885c900424bf43ba8781294a1b0c29b8a4086b316ec2db85b517a22f3c25d8a0f013a026c5af8ad50c62165c6a1847b1a7d0a9e2158b16813300cc04c921b1a5902c690d8950813302c46a0862707f6489447882a71a86026464a42a7816235041fd888d106600cc30e82a71a62199464a86910502401467042a7806618744438893111a20cc2dd85b700ee46ac22584651a02178432a8d3f090e351c7228ce11a36343c140886e839b00cc8d5846708ca34046a18d3f0c3a1e342bb40b1a43600ca027c3fb09aa329201bc41709fe1002019c037197a00cc3fe8d8f008602c402784f70399013e05887fd0066010c6c7804f039b0fa421585bb19a6361c64f8ced054e352a027c033009e07342888d871b1636042318d5b193e1ff401980351a96189c0278d8b0b7619e420f922511e202620e6cc9f1b0e02c46c78cd31fce35ca058c0b109ee073464f40b18ffa02c407080df040200cc02183e9000a0fbc0248a2b097617b405181930666114458641cd9b0e00cc0278d8f0b7616dc2dc8d8b0d4a0d646b986b3039a24346a543598a323172058cd870162327c6c786b3009e16ec2db85b90c1607346c58ced1a9607ec0268627083e24344f084fb0cae360450d8d5a839b00cc3fe804f085600d447e8d5b1b02118c6c540b18ffa00cc058922506b20734209842b0aca32a4652456580661ff4058922506b2073421584130a0b13544588d5089ab16ec2dc939e86b31ff4019804f0b7232646be8d7b28c63524215803511fa355c2318d76816320a40278d8f193e362c6c38ced0fca40146938281016100ce69d8359006636021acc04f08ea362a019c0331a750ab62db85b5175616745d84033855a363c64f803306b2135443e8d730aa64a3226ac4251b0d100e019803d19210d660278d8b08be) (q (ReplayFast.packedGroup 6 0x26ea112c1390de200743c887790f1e277c3628785107e2c74a3782f7243a2c0482783b306fa004c00d8db307da3ebc5648a61117e15e209cc6c50272089437f836922190896362813928de0df43c8878f040e1bdc51f81eb8cce00aa09cc1eb027205bc19f8337024a098416b41eb827205bc19f83370d8a07ac4bf83b3224a0be20f5c1390d8a1bfc0b7833f066e25fc0e0c3b31ce60e8a09cc1390d8a13b40464139922a0992096c7910f0a1b1417c9477038100ae362812d05ea04e40b7833f0c421e143bc8207005600744e483b8827318843628207132504b60f5801328ca08740b786c511ba1e440f58105025a0bac00f83b306fa18840e687850ef2007410386f302722424112837f1c71089639085f508a60a1c1498925237e46742338ee68273004c1f5842b02721c8425f836712fd08761d9815683d71b1417b837d0c4207ac362898683d70ecc19f81e782ae05ba0e6c01d039a0ecc05b41cd8d8a00744aa41c1803e114c6b685ed09d506de5bd8b7f170627fc35b8b8082cf12c424e4147a8ca004ca66405980b25302046c0051325007600e808d02ce539203cc167011a3f3c0b380790c3a1e04046836506de458434840038006051a0d3c0030d31068e001945681a3000c068419780061eba0c4c00311d905be3c2877903c5059e132807902ce097c03880050de21cbc11183ce82d3099412f86072115059e0ab808d837a023405e8039003a4c5c14384c3076e0ad4690898c811b059c19e80bd0072059c03c83b7056a1bc4335808c82cf02f401c83b704b202f403c801d000a4c5c9a082c7059614f44df92291ce6130c1438f99094e21ac3689164811b3af40f5408993d2375a03cc079011a06f40ab4079811a06f40b38169011a01e49d5821f25ca24ec1da808882cf05a4046816f02ce06163e9826a82cf05bc0b383b5011a06f403c801d262e48240c281ab278e0ba48988a7b09860d520c2d20902ce0ed404681bd02d200740c282f305ea007c52785fb1361061604681bd030e1a020b7c167076a02340de8789123e05bc904801d262e130c046801d262e4b9c1438f9921da0d54005935c82df023439c4167811a05a400e879d1276059c76a823c82cf02340de801d262e1314005868102ce1ba20b4c169030a05bc046801d262e0a1c3748680830b02340de416f803a4c5c0d783b7011a1fb43404169803a3c720b3c32f02de12cc25a8bae82034dac1b4408d93864c5c00e810100f208d40a1815706c61f4c046868102ce1fc430f8469098e28e46e383b5123d059e00e931726fa247c82f4143801644c2080c07906c61f4c04695171182008c9728713076e0ed40d8859d0b4a247c90284ac811b023408090a3011a1aec08041418986535a080c65d00f1023603c808d0202050c0d081950b7e07847ba81e100720d8c12f8ca702821c4c8ae414380f2097c03c956500f202341b188c112761c4c2d281a3032e528c4134101811a187c05e87f107010236002808d137e353a046c08b262e00742348c55098e077c01c8ab708ae06bc3bd87870d022dc44a180f90ead01e603c801d29c901e61db81bd046a428c1b7401da926387406f80a3015a07cc04681430de601e40c98201000a3ecc3668ca7003a25fa03cc08d02861bbc379810100f2524c70e80df014602a40f98d1716d605a41b4836f030a078452e8167000a4ddc7d9822522f5061604681430de605a41b48e1d014602a40ac41699c3a02b449b4143820201e4a498e1d01be028c054879d14ba050c1b58159800a1da20a1ce1d015a28647e74101811a524c70e9317020225b425e4101a926387406f81f3015a023403c80a30f1e172c37986f7000a4dec7cc8fb302b20404366814282b3013c0a1c01d126d04060f9937b015a49a4080871f19fd04061b48936811b387405687f5011a524c70e80a30152037c03c879d14ba02b40f980e3000a1da460c864714921a02046c00500f207cc60c94931c3a037c05180a9015a02343b481e114ba059c0b4877326ee292c8bd8dd71ad608bc53c801c811b387405480ad00f207cc60c949301be028c04687d30de21bac080819902d24ddc03f879b09a608b2080c6eb0de2524c70e80df03e601e405680e3036e1de46ed8936811b02a4a32939706d248249418de480f3524c70e80df014602a405681f3262e05e40d881ad0b3a16940d380050d2e1da42778079011a040491b8e931c421b5a080c75d06d6008c76a920910ce185a046c0cd0ef61e340ac8219020211b436b4079a8ea0dac49b406b83562d4a01bd093028620447be4033801627fc01b8157104a00dc3408a7d03ce0d340ab800b000a0dbc02881c10b0a171c01981330bf2236c5bd8b85101a38cc03589b516e901460058b7e806f29f4005834d16fe002c47f81c08067055c005882516250086046835c80071ff40288c9f004200cc00180791b0e34646768d730472334c01b8d73084a13e493240798066000c03c8d810a26061203cc0030042117423a8d5b2962362a028c0030ffa327c01080331b0e33b403c8d7300a2334c0c484f9006d0626212926480f3008401980790312334a03cc03300f213dc2838d81030b061422f93671b1501e61e48c9d10ee0c2c90c8d13243a3284195821d19f5000e0198d3b0c42000a028c50127b60f22001c0030042352c3fe8d3b009f) (ReplayFast.packedGroup 6 0x20a441887db100a0184000416986423c5a095c8cb031103be02480831d41031600e8126818704ac7f28962812705d426180930092379c33186931bc2030c042816924d1030e8fd836e812724dc024c049012618c497f8544809318c402b8049018a481c69588d1019a030c15980ad253a14b40eb40c580922344952863102ea012404980ef0562094c50c82d71d6a11948778665018a4e241b040ef812618c402b8a1905ae440a049c631009201761c491c680931a2c3448049007201741f7801501de3ed4049951681df0124318897900ba024e3c7809280bb012401c842b0d1218c434580ef03822264379800506d23dec02e8137826e2472077c0490c6225b455d891080931a2431882350d16033c140805700920ac43be87890f1e031c07782370a5a14944bd826d0f7a048c1f3875f002a1c644b14237885609948d682d71fb24414873805f1c1903be024878f0d1618c41d08235019e0a0402b8175024e075c21583ef04ca00443af931101dd075e01b80e6809301240eb8093800a08dc3448631019a031c68384330126274436186bf0a8656aa11bc6890c62033405280ab27460d5404989d10d7e13a4ad541d78c62015c151404980920014344863100ae05d40eb842b046e0a8e4b48544846f08d406782811132145c1318de9100203ba0ebc2370a5901260028631046a033402b81d70546012415942a38d1208d40938525046f024c75740498092146c4b641d78c62033490d8661056503be80782531091024e151877504d9015e0eb83fd00ae024c32f8126812703bc0eb82e700ae05d41fe85b10a2a368ca5d84f70a420a0406784130e7210cc1328cc1046e1edc45482cf1245015e17383fd03ae05d400280570c3a1e34a388a7f0b5a52ec2d8851d0a261af40ed8433019a099466082cc80af024c0eb80ef019a015c32f8d07072e2da40df80e6872f015c0778093000a075c3c3877b019a197c683826d13a20ff40ba85a90ea20acc00287870ef6033432f8d0704da274405280ab080e56ac219426d90da10ca02bc00503ae033446880570187187c333405782ea0ff42d685b10186075c0668093000a03bc83194a110b6234c06080ab1316015c52c409381de0ff40ba82b10f264a3c46894bb01264b7413694a081271e4c0ba83fd0b5a16c406181d701de0ac4539928f07420b9c066885b0ad2266c049802907fe0e5c222921c87ff0ff4a3340c38cc61d64a54907901850b9e07783fd03ae03340ba838905ce197c6e943a185623e7a173c95b0b6103be0eb928b0db217cc0eb83fd01de049c0eb83fd24f24a2c1ff8739019a05d407785a905ce194c1d093a10c76432a1ffc739019a05d407785a905ce368c3298b0887fb075c633842e83af130c0bac1ff000a18c41ff84690c3e112c20b85b303ae20f46f38d1f083a1f540f183fd080249e49458da307f6167c417817500161c545558b791ac2116a200c7d50801105e0ff84170baa1f54343441783fe18c41ff84690c3e001493c84350d2602641fd8d1f083a2b3447c8f6907dd0ffe20c873903fe18c420b87d507f617641ff85d4889707fc00e8686885f0074349441983fe18c420b87d508061e342ec83ff8b660ffa20bc1ff0d0d100e3ea878d0ba907fe96c87e1097607dc3d98435086e513c30f90790bea17fc34980e5267a010c052841103fe4092200c5d907ff07541c043fd8e263cc21fdc9030d0d02ce02180b701662e2c85d43f98ec244d21fbc1db1d6d0e2e352800884ff0e2c13f43e791923e6a1f2c00b17c62c4a1b3cc7513c504661b3811914cd0f761af8c1e877f46fc3b191c0876b46cc8de85031ed90e8e3bb878303c50e4e3e986f315fe25b43ca437f87be365a1bec0f9126904660898119150d0dc66e192d11c950d9e089811715a50d767028e1120ae1faa0f7d2f700b607ba1acc3f9252d038e09381f301c50d5621986210acd0cce02194650e710cbe8bd836486571ee43898db285d73c44285902a85d3147c291879485cb138c37d42e3877a41a41e042ad96323f420bfc00b057a06ec0bf42a9a05211ec7424293a4e60082147c76101a509ae00e80b6847300c46dd422f862e2e22116c4a70a71089637886eb132638ca10ec399040e079c45182d507fd081e28494e483d709c434041e796422ad41ce8b2a8383070437881cc83831b140f3874f0381079e36282071bb607368f988c2838349b421741678faa2a62015c12d0dee1b143c8878f040e00aca378a3f06fa07aa015c01d025a1bcc3c887850f1e059c0e68fcf07660704a3b802b25be0b5c12988492205073609686f306dd059e09686f70d8a1e3c0b381c1171e00aa0b3c01d138a079c19b93a882730cdc19f825a825b04b40ab8139025a05bc49b833706d104e63c887850f1e1de436282070de204e4373816f28de0bdc58089a306fa007c22786728273055c096c6c507660be4009946507661e44a3b878f025a25d4081412d8d8a0be407e812d11ba07340608436825b1de43c787850f2204e44ef86f1044a1b9c116821d1f5e007409392df025a2b2453089131ef904b609687790f1e04e43c286f1044a1b9c11682b6825b1de43c787850f2204e44ef86f1044a1b9c10e92df22d6055c1d9812d0cfa059a10ec1390f0a1de411286e7043a1e3c01581cd02721de4112879113be04b4081422d8d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c0864523b100ce09e875d006647d209ec1b7027a0514a19818f038f002c5c0418f8eba104c33f91fd0d261b841ed91db2692222a0a2c75d00a2063c0198144831f1f2c1f281570016560c4a58b6c827b002c564813d038e063c5bf41c7828a06de3ae8032827b002c564811107561d743eb83c11e8e1ef4093813d13fe4b344dc92df0d26203c227851f174104f63de875d0782002c56480cf00ce4eb404d8d9c81970444564402381c6002c898813d036e038c1f280cb23ea29f41b181ff02621a043728051069a002c5c087d126be35fc01181251be647f40e38b7b0e26073c005940111d62df20e7c3f116ee02fc34d8e031069071e2e688db10c24d64a14413d836e038c1f280cb23ea29f41b181ff02621a043728051069a002c1cc8b810fa24d7c6bf8023024a0ea439f8df302e647f409e8b7b0a9e173418383ac827b0f940ab800b027a498c2c583f116ee2df405f869b0f9d04f61b1800503be04f434b82cb0592289c1f082231d623f1a0dbc0e3028b002c4ff40cb81c601441a6800b028a1a040658125003a008c5648d7f14fa0444a1b89fe81971c8c3ae87d901c60d340db83e502ae0da4223821f290a1c7c06582c703c619bc13f41b78e46014400586db13fe07c40db402382ae008c16380e3038e09ac2618157058e48a46b241c7962211a2011c00b003a038c0118469016e024c89890df1dc9041e8ed8ef508f245d2011c0e307ca055c340821f0446088400e81f906d2041c46080230e26071c15f89c505ba209c52441c78722381a083c72f14f1038e01983e502ae42741119319000a24dc0428071015319ac4e9403380660f940ab882506d2055c1f288250066002c53e8b1b000100ce53e803307ca055c84e82232632001449b8eb1010900ce06480e301ce0f940ab93190a8a002c01980a91592044c08381f72a8e543c9ad829f24523d1c4f788e91431041e00584811592044c2d88f8729223e12054c3e502ae03249e680a9020e51940428332820f07cc064909d044200149e68fb301fe073c07382230a8a502c4c2403381ce091420981c7019255dc0058413020e033c56481130066002c4298f3a848b07dc209824526b6543a122c0e707b6055c2a2800b11162e020ffc00b16d9071e005815707ca20945b64189810a00020a2c7cd170104b69048000824b002c5c2411d8e860b841cf83768217239429d40eb8c6205d40a140db9e8e29ac18b83011f750286362812d0e01027604d809d1591015e06d80570cbe1e4c050843681b700043c68739221502860668d0680ef0464552404f838e0514411404b93561ce201ac31506263e0a000ce0d00024412016c049112d000601a893f009e012c0168035220e095c13289f9132201dc132804b006a441c000903d21ba10cc22f847521de440c0439229089e154c0c1404f806a441c87b804b086a10dc01689370502000481e81251fb200c423990051d6a20c4021880508b243bc0439407261635ac0bc8d6f09ee11bc0758f3b22060474a3a81b119f1012e01a9107024a012c87b84731d6a11ac91a90dc809724dc1408035220e000481e8fd904a6401402790dd276e012a027c035220e049491a8eb508ce013c877404b958e439a01ac04b006a3ce487b800b06e600b40ba9130809700d487b81250142012c75a82af1fb21c5c1fa90e6809700d487b80d7012a028479c84f0806b24dc7ec8001207a0a040508ac721ce521c02f4001806a042c883821504c600040c44035806a18a4025824501b61aac8674035a1de43dc01a8189220e24fc30490b083133f6410a897f0096183c12685ab019e26445c590dc806b107c21290e7006a4372085c21508b2117c87b90dd04c201de88280011f9e0a047068fd9200a20ac47980770856215c8734077824a48d403b40a1805a18c203bceb500ee119c87740779c1a441475a804f806a26248734001809e07fc1518eb508263f3c1408e0d220a3ce420f90e7006a43bc1e68077054e442430582b1220e41fc9948be313223f6479d84f713b20624000810b01410ac68828f39009e383420f90e7006a43bc1519246854f013c1518eb51e723834882841f21ce00d487784131f421194881404f809e3832151ce0d0546013e02790dc8547104c092923483ff104c09281ff246a3ad20ffc09501ca3834882841f21ce00d48778467220e104c09283eb001e3834882841f21ce39d42a2404f884a4412016c265005a441402790f7086e0a8c88381ff04a62402151d0f70d463f3c0568e0d024a095c2379103261e0d4c79d404f9f9e02b48828e0d024a033c07784bb01be441c352825715822d542c491030546013c98790e71d763cea151d0dd08be43bc1948f8a805b3ad4016843721ba03bc23c9106805b3ad488280e51c1a00b406780ef0856441c48390e684db1cd41644237811a0b22115c2bd2a7a373a01ec03f045500ee01e803b2a89084e0b5873e83f7084c2cf82370a4e24640e992e103f605d437987d5016209b493f8f45004109b690483691b9e4a346f242379232074c970821303f624242cf842b0a2e0a9a109c9090b3e4c5c0588175253a1ef4227862d1232074c97080050b3e1f540ba8d9707be188a0fdc0050b3e1f540ba837f1bf102c62c980b083af1f4c497406980d24cca0c4c323045e4422030c33519f900060fd802f0426) (ReplayFast.packedGroup 6 0xcbca1980fa865f50cc16b424596ae067e0c98c6707c9064e0c985911569064e5a081459d82051459d415b897a1a9a0a2c54d156a163c59a8ab5028a130448441458afa163c59c874d166a0c8416b80fb86de0002064c63107c9020612b824b1bc501be1328437086a039402180a500de05140a0406f80b618dc6b58e83082101ae4e7804180de020410f81ad008250c41b440418082130c03540a394b62f12040c25f00dd0106037806b000a064c0cf80410146030407a84a480df01ac0028193008201bc04080bb8a8e0302040c36f00d606b4a1884c280d706ac00281ad0326067c020806b26f602041b286b903c21da4053815a810301ac0408d6f04bd02060ad806b000a064c0cf841b144d01be05383e480d701bc035835300824e6c002819f01761c4406480fb0102091431b832e848b17dc81185eb035606b421a91e508462d241848bca81f7077c92940c9800a032467b83e48193010407d40bb80de0d4ca8b806b0326067c02080bb019203eea2f904e8193077c06440bb80d602ec05683e4817701bc1a99517033e064c0358041273642940d581ad01924a4c21a8c55128602ea064c1e12a860b2a05dc6b901f637ac8b6406f833e064c03583530082091400e92970e5e1cc4a2f925329460d9452186130176133415f8e870d820d544e394e908460ccc6bf406b86a6067c0209253035601ac00e929701921b4ca2f812929fa4294084834d25260d5458b8c55125a108c7bc9187202e44cc72091b923ba01ba035c085008206ac9cd90a506c201ac18489d480d70d841a9804128be06ac9cd90a5035a2d249d1806b22aa43141a243618082517c0d5939b035a250c6f58bbc86a70104a2f8041273642940d581ad06de0d4c00e86fd06122ef450a8dea86a7021400e86fc868b15b46cd8a14867352141b44333856a06ac15b432ba9e20002014c02904422732190c59f02ea277a18dd03f07a90c5629d86928627003c2b94303800a199a05cc49701710c062548af8806b00d42d142ff815a10ba0a3c517028d075e37981d685e32e2c05b42e780622c9211cc02b148d00fe01f823884ef1a2413b4025804a137216ec3b51ab90b3e3e98a00859b126c129417982f21802158c3cb0fbd0abe51981e2817315f405c4205840a3752153c2051d610a8e181831b1e01027e7c190c10602061a04ec09d1412027c4f6429f8b0e239a145c8a9009628da034c069141a2c8a13fc7d318ee0bc2135d207143108ae195873284331e3c998410f877600741dc41078cfe043a06ac5131ffd030e18b905081171a4c025801d024600741f280d5043e02dc10c920d0d02007c07b8f131f460e040458127003e0f9406a821f0432483407b8f131f46002c00e8ac916e6088c08385ed0456486c3c686f306d2030a115c00523da38240114107800a1a44757861f0d5903560ab804b139a03e451840a992222d1a025c107008a012c01c8107008a010415e82b7015206bc13f40a98152041c0208f0a8153041c02082b7015203540228011003a1f4c0938aff0dce0b0413540d5815229c406a41ff83be3c6a0cac2cb0672078206ac36f0097010406a80e500960994022842305f5035602580d502de065409380a9020e0104a1d8f0a82df09940a040d584ca05040548efd0096035406684c681ab012c262825301521c540258265008a010406387ef2a621ce4598884103060452025c107008200b40838041056e011406a804b29ad035608380410152011400985f70e3a460c58383448097012c13280d502830b5c00040d58082041c00982b7057a19ec39c404b84a6123c0838041056e0994054801502821c54659954b018e09c413a80d5009605ba06acdab20f62cac4f980d513a626ac6ef85c50c69050613282d704a6104c1328b21028205be093801d04550506129810700820adc0058045002a13dc13a822b1d5e41f46b49355158502a60ff826506d205040ff8107008a0104007828b02de02a43188b47056e097c4d6922911f2523c08140a98516041c022803903fe097c14581410fae041c0208015057a0adc0ca812704463c2c05491eb2a5505061458107008a01046438107051605bc0228041007205020b7c1ff020e01140208911010a321c1b4872f2932181c0b7838520b5035681f82ff01aa3a341818e78851709940ff426baa360f1a115c10700820adc13882bd008a0054008800f077a289c1154195832a29c40838c67002a00440078a27020e0114020826b0c06321c01c953d04ff48a4081426b85f6011408a810713ea01541388bac832b06540ffc36503430d3c0004195803a0054008800f144e041c022804104ca097c1a68603190e54f41b48195034207fc15f81e1025e301ca188c13181a2ab45dc41ff808a267a083c3e504ca270c1f2826506c6097c10a834d0016041c0908ac909ee08cc022810914fa07fc1d483c10e5633520ffd27503fe1c145c881311011041e06280e323fa09ac8fa8681008a010437e86930dbe041a135c93707ca049c00e836302ae002c02280410022008c34094310fae1a4ca9e859707a2113c5d09447060a4c24752800d21550916093801d28f507c62f585f70e2237c20e7c299078106de3cb9338831f0e6414585e6828b1c544d0413d9596097c4804033827a00cc005875d028a2bf45c086450cfe475a0a2c0330db6)) (q (ReplayFast.packedGroup 6 0x2ee5db84bb01760b6408c944b23fd02ee08c83e50156029400282d9017604641f280ad253a037c0fb80ff051e076414687d711f23cfc7458c8a83b303fc147811905b2338c1f280ad01be07dc0ec836e86e32c0c84e41d983b2005439786ed0dea181c1c3838d06ca0ad4581834a851f046400282d9051e1eec3da87bf0ba61a744d5836e851f1ed43df8733051b0b6408c836e81ff04641f280a505b207dc14785fb06e203fc227875505190dc608c863505b2037c0fb81bf140623e41b7428fa5060e1407fc1190c6a0b6400a80df03ee0a3c07f8fff0aae0dca147cb2706e20a3c0044385823247fc16cc11909760b6447a8385071204544274389870a04641f280ad09760b6447a8977253a3cec1298a76870b12ec16c90a700a90dfe00491d685b304640a0428f84ae0db208cc0e304be12ec13280df00e202b40fb810b010a512c3eb83630bb248dc08c82ab0f220ef458f899d0b5d04665638085022a005415a82c10c0e1ddc7628f4702322674073423d8c76000205ec23d0f3a147c05e8126847b486c01680150e7208f2069c6092446034a0d6c1ad22c60834035837f05b2486c14783f922750dfe3ae8319805a1a1a16cd13924360a3a0d6d163035a368c8dd41ada2c608346d180050eba0c6416c851f008a4c3c0d685ed0b6216bc5f392cd1d6648fc3d8928318dd0c666d191c3243644dc3b191c480d708348b181e500d50b6615e806e851f1d941df406b80d60a3c00a94fe80d70a3c00a800b00d60af43538b8080d746bc03593fb051e2c5c04280b280d70a3c00a8b17010a008c03582bc851f2c5c39c8b17132908368b181e506c22c5c1478001237a46bc27b851f0a3246dc8d986b315060b6422091bb0dc6243c41991bd2376184480b83190016083216cd1bd23661acc0008ee50016405c18c87f2851f2c5c8de801523761844720901723720a3c35382e700de1f1c41689f5109a0aac71282d886c3458c0f2841306c2005480b8e4124360a3e8de8031237646e4304800b0d4e0b9c41588f30c9a177c2f28723051e034c8db875d0db6497c28f8bd886c3458c90d8001237a2a0c39c836086f71ce41328b3e86ef486c39c436d8d4a2cf21b0cd55202d0d4e78583c086831ac44d4431f809627a20a6c9f321c22cc2001c14d00050c564b093cb254103be07794c285ff0f745dd42b3a8e653f41794287802a0992135c271163d090ea6e82f6841f0104107423f95a229941a88adc84332b44532835f15dd015e093805682270dec089811715ad0846375808d079d042e0258210820b303c2518a24807700ec78340cd850e4a0c11640b589860d02034c3b326e9005e08287c2802b005405a80170c62008a01cce650891005e00b8039269201a471e801680d3005c01c80cd016a0054034851709ee389c58b84410c3a08cc62a82431eda46e477291b7202e08e467781810c1e345447b4039802a00e40114017802a02d400b8022819b02d400a84c6816b005401684bd00d2021401680e50882215406682ff06f21ad43c792c7073638a41d34015802a17b418a823f121208fc00a861d0bda0c5410c883b07124c5c085861f016a049c8fe93a1037e0e5434089bd12bd08fe00a83890105086600a85ed062a1e4c1c4861f01060d4a085c0150c3a086200ac0150d261f54085894f0216086604280688217042c00a87f10702005434987d5272100560348015065e215401c891126520acc12f80171132510a00ac06906c20cbc01c83eb002a086418f80850f4e1e3c1354219865e00e49948d03002e08fc10c94bb21b50d8634987d50f261754349879313ee042e1bb84c080d30d841f2801706c2042c1f286af00d21f5480f836e82171a4c32d806881933b841b6406986c203241b0806907ca00e41c4800526520fac0078a05002e2264a5d810b21b61f62034c36100d2131c1bbc093016901a603483771bda0d841f286310072091471391b680d30ddc6f6836106fe00741f286310712215401c823f249228e4559806913e2026c6d2437f86c21eb21bbc28706c300b41f2836110aa039401684bc86c307dc1b08373a42e0dba1b0c02d07ca00e471391fe86ab0e6c3a783a886a717543ea8676804f1f4c0134345824e275c79d4341850e08b2197c02d0c610a5e15b885084ab3a9c00690b2849f1b843a1839f271908d634e87350d3e26aa114c00f003208a44d0419f8d361f4477d418780de002209ec04b273503be2578998816b00b4234406f8d4a071a02ec32b0e722cfa02bc297219500b60778437005a015c02e921b012603940058a7d06821ac202bc093005a187402e80cd268e0014683889706f210d428e80ad13f602d4037826504a652ec908819f0d4204f4926402d846a024c1bc805d030e08d4049934700ae099430f94bb019a1a8401680ad04a641c4127402d805a061a127c739049e34e459f423581de10da02bc18701de4d1c344823500ba015c066889706f21984941942f04ca094c0f38254830f2b3c750405d80ba0cbc0c380851e120dba197c18706d50176349805d0072024c0c3866101c905960b28442830f03345e6878f000a061c01c80931a0e27ec21a4187979a1e3c3c687730a89027e04f8186854702dc22b409f813e0c64151410783d2026c08342458326007407dc19f01f616346ef40fb8c6a09142c38b3b0326) (q (ReplayFast.packedGroup 6 0x28946bf8bb9010e304c4ab833117ee09c45a682b715c23b1404a857f181609ac90e8ad90bf6090a031c0a917ca26945128d7f181e02ac10a80ad17ee03041a6801517722a4c1708087065a304c910886310be1f243a187ff114e21a41ba811d04ce01ec0e48161056e301404a81050d36258468880dd09824efc21c80630562279a060c0ad17ee02a45f28a25152604c40608ae117721a5404240c1803a304c0608c0d2866301c05480ab015a2fdc2c681f50fae2a4c5f28bb924421a5416182e1022e09ec84181af1e7503060568bf7003a304c3a18a25152607b460784b728aa0a7a056c2fb050e02b205ec271076205ac9b287fb154102b605680a9181e1a5426090fa817707544ce40ad9afe2ee4602810504e202a40438b4d056e304c5708a531af202542468c0d0c5e4cdc2de8c0f1afe2d34529812709823dc2055c25f05f502a617d821f091201c417d40a584e2534463c40a18002021e00e80151afe31b41a68ae1152628945fb808502622f92042c111073a0342018c2eb1ff500be00880e50022405c0188249006200bc00880cf050202149a382ab0142021c8b1861b0fee00bc00889f52632462c194847e81432cf40088085268e1a9a042c011226602140178087015a063c0088422810f512c50c4085810a0ad4056827103cd0216008802f16621104211403180223902017c02f002210da017c02f010e0284018862100220de429a80a5015610d412f8d6b1f7e2e3a018c087014200c400880850d62363454640a180220f6490d820d035a021405e86e91791021e00881e5167a00c6008802d2376004435291b8805f00440724021869a1ce416b4011802200c401083c701c6008401890668043038c06f80a1055600842f685fb046d008607180a1055600bc05683bd01be03840858011017600842d685b10ade05dc4d980c1010e0c9c5b3402181c60284155802f015a0ef401080e302ee26cc58f80c1010e2c02010d2730062004401040a181c602b40178031002202ec05080c7015216b414940c7814200440189283207102a607180ad005e2f6a050c0e300625432017c02f01521bac37880a101c62c54181808d06e20d92054c02f01420704071836906de0014412821f010e3cb2050c16f012f0994a98806d8e2a0682017c02f00da48241a68abf05ad01b6017805f869a1ce2017c0e3006201b491482b500da48a4071801100be1f4c017836b0e2a054c1948c86805f038c1db9229006220740eb8555005d017e02f818912f2038c1db83b304a60282036c01d0062025c4bc836b017612f40c4805f002209fc036856b0b0229341c9863480db0e6400e803101c601b43e9805f091e02a45e28bbb15a22ed43e8869b02ba070c3278bc1125e3562054c05f003a00c4071806d0fa606240548c1d17fa2bb454f83571026205446688d926a2085c61c892f0c6902a602f848f0062038c036801d0176137c3e9936111ae2364466881501522a545328a9129124d44073892f153502a624780bb003a137c02f936111ae23343e88399031200c4071806d01421f4c4988adf15c64d44574892f024e0b32050c0bb09be123c59e814526c223645958b21156a29d440a8356812f06240718031002206f44218097253a3cec13b835d055a0c8c1248b20812f443c872845f21e9021e09d813680bf017c000406d876636a202fc03100be25e40eb801d01c601b41d981b680db02ec8248bc3153a2fec5758c3702ba15f49ec8813119a4d4460d405f8176007402f812700da02141b38b3a80db049c79d805f8226136a026c213075100c60168096805f08d498c401197c6025c0168011005e00c4026902700da1892026c097005a0044215802f00622f8420980cf00be0134727405f812e00b4008802f00be394c3938001010a260459e405f812e00b42158011005e00c4067805f04164654393800100db02141b6405f812e00b42158011005e00c4391897900020c6c393835f045e46541d78ab1003a0c42018c72312f20caa017c011012e10ac01680cf005e475c728919320523e9c5ef885d00620824036402f812e0044016842b005e00040428413019e2f845f18b3d13025554352804d861e0932017c34d048e0dea008c02f014201340678097005a10ac0f9921b0c4202eca3291e500223e7c06392050eaa498c0ec8147201e10f46338186809b028490d8621012e10ac01680bb019e00bc8f293ed240a04644b980a9004500be0678097005a10ac0f983e10a3a145c0f080cf012e00b4215921b01fe07cc209847b005e393c7789191251a021c336804d218a2f8c6df8882805f033c04b802d085607cc90d800b08261a940178e311b862f8c1f98ddc805f486c0678097005a10ac0f9806f036a03fc05d86a50f4a182423d841304ae00bc76b8087000a24840b886d5200d00be00580cf00be241c0178f1083e7475c72891932052002c02f41e1819e025c016842b2436147407f81d98012118c7b18e371d7646020dac1f3271202b40ed81b48143028449b40ff9c9a3df48e891d31d76463a050d21b0c42025c215802d019e09941298b3d03b2479448882b7014248a41c580fe83b3025c1328253048a10ac28e82810e1d046680780ff08f60aa47788da700be3b5a07fcb051f4d025e05d84bc81030204a0e4019812e156c2278bf30ab2078400c801f055d) (ReplayFast.packedGroup 6 0x1de03b8af517960e74601403f808651d43c18777262e061c6d980c8807b0964133403b807a00fc01d40438086005400e8c6d016d01666ac908d1e8d010e02c8043003a0604525801506720d943e986f30e5e1bc43758ce70422265c04685f503aa077c16781d9046e054c05a4081860a3c8a030c1150155016600e8181149604fc19c904f16de0892021c01d016d00be004801d033206c402081a5002a00bc1f282ab015e029c0e18059011e0a8404084990e5e1cc405080430c4227741b2806105dd023e1488164810308e415084991a3a161c07d81f3187d01661b7802f805e002402c87b50f6606640d2808106d2065410f810f03be55ac428408185560402017c009008206c402c87d700460aac14887310f6a1ec40058199034a47a4163802f00c627d43e3402f8446126405380af003a10d420881ef005e023c0704059801206c40b28009034a02040d882a101aa029c05782ab0082005424c80a100b23fbc1638ce72a2d016600a8009034a01040d880af014e028400e8199194e088c13d8059019b10d43e3806280b3104402c94fd13ba1cca050c22d0152023c33681ef2a350206004801d01021bf41238009003a1bf406a80a7015e06640d88041034a00542ed80a114ba529c35c80cd0c420b92040c1cd010103860708d9e81030564004801d036201040d28015110202040b2d2bb020902066e385db042a05e4237808082b3002406a80a7055600740cc81b1034a07dc0ac85db236e15845eb8a6309c20c4c13d41598bb2041206ac00903624aec01140a1815e05641b440098012061c05080bb01aa097c4e189ad04fe38aa06ac0a101bd02ee0508009030e02ec06a80df80c601ec21140d5935a097a05dc0a10012082c0db83bd0176097c0828431015102ee12f80b70302005403887d711f2326c58f928d01aa27bc2ec80bb1ab1035638985af0a2626740ef85428193045403140a1830202dc004826924162d640db87bf00865594517404380863a8c673873281031b6c7944009802a00245f18081022a07041bf836d0cb102060db840900132f8c0e180630142020400481b701921dfc3c5886d2b5638ac1b740c9967a020410580b7036e005411c867f11024a44a9d82c5058e272413481df2a2e188c06440a180c60204004856b036e06041cc834d0da61e44a3a8437167a0ef411c867f0ee20414493836f0ba221640508967163e18d416f81650649028606a85af03063fba040c009010251d42194081886a47fc08240098012005424a94bd1679002600a8193010211d423181910382002412b824b1bb100be01780de813f00bc04f4005800a0282108c005042103be01780ee829b00bc0a642a9805e0d02134c02f04d1032600280c8819b00bc06642a5805e0d12014c00500510a8e01782a2811700bc045409d805e0272149c0051b99066e017819a852300bc88940b3805e02ca147c02f13f90a3600283f6851300bc1784281805e0fea13fc00515890876017821c840f00bc1034225800a089213dc005201507be00281ee84cf001431c4099805e0262126c00514bd0926017843e848f00bc144407f800a01fa121c0051ef5014e0178052847300bc6ef4237805e175a11ac02f0dc9085e0028a26842b00bc24f4213800a3f32106c02f1f59082e01789ce841300bc94c41f9805e437a0fbc02f17a507ce017909483cf001481241e5805e275a0f0c00519ed0766002840483af00bc4d441c9800a27420e1c02f1b5507060179406837b00144df41b7805e4c320dac02f102d06b601791f4831f00bc5454189805e26620c3c02f12b9060601794dc82f300bc52b4177800a260a0b8c005125502de01780b682df00bc0fc416b805e28420b0c02f1415051e01789f2828700bc4ed413b805e288a09bc02f144104760178a28823300bc50b4113805e27aa085c02f1439041601784c281ff00bc51a40ed805e294205ac02f0169021e1d483550f3500be0438499005d03ae21b842300c503a67c08ef30302474a073cd9908f6412a072ce6b08e63e02071cda708e63942070caf11579037e00295050b7a2d6401483e1287d03763e8834d05aa2ad425a80dd15de191453787ab11b6223c5328ae300ce067c22f842881bb0d8c56e958314c9036e229810281a3183c3048ff080ef049c03b8f468023004426340cf82d61e82063ca9717d20d445de402f805e038a060c2d7069e4ac437340ad8c4208e2055c43300c5027e247809f01563154247809f01560cbc0a140ab82ea2424994409f8d0e0054132825309210086010800080f701ec260403980f600b41438daa805b0054016809f0156036c3c780390d2600449a34039802a00b404f80ab01b61e3c18c8e27240e4ac405684c72862485c0e88038815b0a94a048c54805b41fc01683d9012603ac1b040ab85223cec18e83071f7102a620a842d00c5028639787310a3a18841d1879f28f64a5c302407b81c6004403d408780224a6a03dd29b00f5018e03180112536018c071807b896200ba031c07b01522f940318c110e12303c3e680e9144a35fc17d8a9303da04c40438bb904de301c05080ab09463012050c0a900c62ee470a80a081571f344d389a5144a304c4ab833117ee09c44fa8c050d3603b460488711816046c0bc8b4315c1021e606868f0ff101ee00a8c0f00c630443e680a917ca)))) (q (q (ReplayFast.packedGroup 6 0x49c013803700b200bc2548ee52aa6026c5344059882601ea02ac3db0136020a027c059009e019c209801d006e01545e184b1002204446e0828b1a990156209803711f2015408a83d9060201ec04d890901050166010801d00162b240278059004e0ecc1cc80370eba21ec5738adf15d201b456e823f00be4e02036c02d006e1f4c4a3405fa7a24f2202cc01d15d5013e00e80370fa6013c5688aed0fa20374ac187370e2a2b72027c02d0966019c01b804f00be00041b18bc510ea2eca027c4b300ce00740c78111009e055440688db0b12171a027c5c3000e009c1cc8037069a06142b585c711b623644068815009e054202bc0370309009e01b8027002a428a013c0370042009a01bc02d0de200dc4b28170806f00dc02b87d30f3600b413f826480af1bac378808d01461e343c880590de21bcc00e8057296a47947a382bd228a29b43418a6080af1e4403686f30eee1f4c37880a70c0e078c388871310e602a4110801d0146015c916827714f902a63bb860704c601b63bb86070fa601b40f140a780f6028c3c6879100b21bcc00e81271e8e245c53640a38de21bac04686f30eee1f4c0f187130f2202a437888730dce1bac5ca86712882483c05380a300b200745df8bc11ab22c3a054c0a70f1a1bcc00e88a31ab225f2053c6f30189028e3bb87d303c61c4430386e70f221bac37886f3003a028c13c8127103a356417e8f2a81471bc43bb87d303c621cc37387910dd600741cd827d1729016602c87d30146181c37386f3003a031c40e40a38dd61bc404640598e9e1de4379801d024e016204fc0211609027600a82bc81330104105407980f24a02049c1bb0219022e255829e8113111c1f240839dca4d6c8b1406ba98612d40c4403983120a92010c051007200dc00a8739004209941298b3f167a189403181c3044e192481f90848073008401c403780a201ac01b800680d7481c30e80070632510c53f86ce8043001c010806b05ee005436488df28720054096406b81fa0144010921d00264ba400d807b0c66102c0544021804201460ba8006804300540038efd00a20cfc035801504ca0082035c6c527c6080c93485f503910146028801504c20082028c007002a3bf436293e3006f01ec201400780a2007403580b7000e00dc04482810016124c04580830d2219941e9408b816e00540008ee5054602742e58a80800f014400e8037011201ac04f800701260a24140913e806f00dc03580150e721bcc349405180d61a4a01bc06b1f6e01ac0058089002a00dc1ec809f01264e8c1b086b11c4a050a01bc01500a21ce404c808b009600da04cc2810111022e5a8803680a301ac0458089013201ac349806b0016007456480511aa629f2045c7e701150226035869300d6007404484b1002202dc00580631dca2e04287809c81130054032825d00d6004457d871302f602a430f91ad15b50216025812880d701ac143802c80d700540968089002a3d9c1978015010a108c1ec809f00d60aa2044c32f00c50216197801080cb0194016814080cb0dbc016c089005a00541f280650762081a032c02d0112007411c801507ca028c042802d00ca0f940178c87002a37ea051c1c301460e7c59582d5026d0226032802d07ca022405380ab002a3c2a055c72f002a256413f86f1011a0ae430383a304e609d43a680da814f0194016801507ca4554a8b80a70fa638cc16882750525029e044802d002a3c2c1f24089805a005410e802d005e00b400a83e5010b014c15a406597c6022401680650386075c38a8b3d010a50cc31a8117002a44a490d897c810b0214016801507ca3c2c01780b2810b2cf401681c303ae0f6400a834d07ca0074636821d156a2cac0ae814527b2206444e814704120214257812f0266053c2428b37029a1a94931842b237102260448105019902265f18b3d005a0054353898108560532032c365005b0f9439c92b1005a02ac03286f50a46022490880a71fde1f5c082849904e2281c0e1408980ca094c05587390a46145c0168efd247a015421589010551019639c80ab0dda1bd404684f707ca002c0eb81c300020d6c1a787150452022403283171b863d547bf8425074902ae016873903ae070c31a811701563cec0259461024e528c094801d01ea4a5c8278410815718d40e181d725621ce41ad834f044a08e40558efd167502ae0a38b3d07ca093c25b8ba5165631e455a402da5621ce41f280610c4200b421a80ab0209029e97f80a70e7502ae97f87d71dfa552c053c2d104ea21ca016c0630e72018431092ff014e4ac41f2802d0dda02ac58181a081570b240ea819b0f8d00b61298b3d162e188497f83ed03e2003c1188e33038648540168844814f4bfc0534053aa42014a053c2c70596076c0ea81df21d60682029c271165609d41398b3d0386450c029832f00c61924395861f265219a4924807480a72cf48a186ab0d4a1aa470c81c3057a03447f8809505ce20a4418921910fe1cf4823805307b202cc00e824504721d0c3b740539fe238648a1911b0792091427b914b041a014c7a3915101860c2c1ac90d12592425a050c1050869023e07c820e8113012c381801f011101de128900526de034a01fc03f005e4c5c2cf8181016e16543ea870b0f2e37f447187c30e9649cc017935b0302478c0df807708da2a240b5806705b5) (ReplayFast.packedGroup 6 0x311c07f84af03da08e40928c210d3602fc036856b0b2e30f44c7843b1142207c44d816318020ec40528271071e05cc9b28221063e310c04a93ef056901b600e8aa3026203fc0f692bb0f8a1f5c624870904de000a035c003003a08e40928c4906d21b7c10f8c2d145e168492787b5277a0b2c10b828d005e0932021c0690f1a010c2cf851d00f1010e031806d269201a4041808908aa00dc3c18777269210544369317030e103c021806b1c150226041934900d21e3421084271a5211647114083a6921e34034898c80db01b4a3a80690f1a01e6258898c80db01a43c684b11dca466c23391ba80d301a4a3a806d01d501a60418599006e4e5c3c1879100f201a403687770f1a114400f80912a0221e4525849905723b944f2828e810717a43c8878d056a00dc22693970b4a1474290806900da1e443c680b700162b242498ee522c611e43a2406d820a01a63c687910b2a17a42ac82b5070101360768113023204ec40d810a806b026401a81270a46146c2908035002a040c02587bd024603dc4904035809a008c01a89c3005a06f44ce404d806a048408f852128664aec1b487b506de284c020828d011100d600e86fd0e5e04241a6804b28c2290c01a8399035e50c401183b1009a126437e802d06c60d340348c3f20c230c42a78a9e80d308d4369834d00d22f0c6178a9d24ee202c5f5818b17f501a600a8069297a160c5514069a0c200541a6854f297a160c61a404d821230a49358c27152e12642a78c22806b010400a8035057a007437e815700462a3c3ad4035803a1bf4397813d0e621b2c02080152436512491583c68053002c15e802915920eac01a8023024a0d546fe403588e2012c01a4029857a00741f28157009a422401a873f01f2012c0b98028809b0af400e800b004607d4990804d0e7e06cc0dc817300961684a6c844f27364c24638401380162e0403680690042049433f949f035a50cc00980b7078207e476340338066018a034c06900db0f94011826480d300743ea859f00420a62033c02f012d017e013836e80a7087402940598b3613845314033824a29f4019868080ab00dc2ba40138732004a028ce6b16b63e02003c037000d013e17f8a948027009c1d4400f8782033c1dd400780a215d2001c00715a2003c5de8003178616145e28bbb0d36058425181e9017e1f448bb83f10142013a001c00f177a00845e2805500062f2437e925f0cfe476a001c00f177a05840038ad1177600845e284a3017e004c04d858f05a616540be8b5d00d20e645da8a851ab2049c2f883c302ba39b40018009103901560108055179200dc43d801280ab003c0038021178a3564093867f1f01013e5dc800f177a001c5688161178a2eec251807b00a9003e007804f00b2164c009404f801e15ac0b0800715a207a45dd8bc50d36128c05f80130b262f0c3e8917707e20282007c161000e2b440108bc50026026c027800f17920b4c2c8867f020e2d7477b8bb5038648ec135931b287a09c405d921d02720ca4516404f800e2b440b08bbb00422f142518bc3020a16248df831508721a944f34007977600840b08bc50946001c5de801d1792019c02794331786041433f8587237d013e5e3801300ce017c0038bbd150a2eec5e28161249e1ec459490c50872013ca5c896080cf001c5de859b0025017e0b08bc51776128c5428bc32ad2236c463819f0872001c5de801302da013c2b1400780be2efc0b08a85178a2eec251806717861f44ab3819f11ae10e444f8d1107e2004c7cc8bc900162d740038bc701e62ecca0784e509ce49f417c9484800f019c5e18161150a07b45e28bbb033e10e40098f991792128c0058b5d000e2ee43e8956711ae227c68883f100be2efc931811b182e07840368bb50e86022c1cc8df50ca210ca036c3b12891019e00985972862165c98b8bc924be13dc37e858d23a9017e0b08bc500be0b4c5ae405f80ce4c5c5e4805f178214bc27b848b176a1d0c1e18bc50f922a140998bbb0d360714264806d025614ca036c05f1782019c2cb870728622f1a033c05f17822a140b08bc517761a6c2518bc30fa2067cab3843911b6235c7cc88c7113e2f2468882d500ce132429888fb03462ed2033cb2117762f140b08bc3150a128c2a5870d178e19045d9405f8a92004a02cc0071771013e26484d9284e2efa009c161178a2f040108bbb131e2284467890b0026013c5e4800b026a29545ae8bb5073207ac15c404f82c22f045e28bbb131e227c46b88bb1786228446788150876008498b8ad103d2026c2be815f031a0d240278680802705845e08bc51776263c44f88d711762f0c45088cf1136205421d8021095e02540098bc9262e2b4405b81e90afa057c0c68349009f0e6428440138cfe15ec241400f8e9a05840098bc7001e0c845dc401380422f143a681671776166454280b1177e1c1c099931702c202fc251869b12320744988896b087213247934007978a001c209815a801f104c01b87d3009e01641f483e31c56545c0078013135e08ac5b1404f809e01660138097005e016400a84130022372a027c04f0952009c04b802f00b2005420980370fa623048aa92e505d2144400882dc80b3025c00a804f006e1f4c02c859f25ca1cca02cc413003a009c01b812700b20fa401788c1001e004c36e87570ae2292433a4059803a)) (q (ReplayFast.packedGroup 6 0x3401a801500de008c43280710012018a01cc00d009600aa006c02f0016000c00a800f001a21145c0400d84be00a40018015056e09cc15f801500c2016c023800d081a23a40d4817725ed00a60178029006a00e4011807103ba00fa01cc029008a00ae12f8007802a0adc15f8a450b7e08041a9800702dd00a60148003002a002c5c0800f0e5100a60178003001a097c00a82b714e2088c160820506d1003600a802f001e34f44408f83061a0034730401d801e386418e83051b69004e82e800f80ca003c132825f0006004c0478075193606d419a946f002a1422009c003001e0074132801500160af40098621243600f428e80510376032c53e4013801600741328015001e0af45c080030052450c015804500264e6a015c6a522a1003e00e826504be00e4015802f001d00ae0a586c50c4200ac05687010b7a181a01cc01d04ca097c02280f906fa4e6c75181cc801f09940018039004629f4003800f024a32c47db4039803a099412f8ca1066a005415b906904ea0afc93682f30bde03f48f98ebd077a06742948aaa80670bcc28682f4803b019402680390d8a005400e8a7104be4874a378b1d0a12008c00380330ea647ca01cc065001600741198a7104be088401c93c702e60c7a01cc0030072000c02193550c2900f69f68027242900e61eb8eff0529007601e801d278e487441f8055035606bc05e852516923eda00ec065007a008402a801d035606bc10f825b007228ec14b4039806a03e401c84a101090156145803d80ca00f4026825f0296073412f8c9b0036328436286070e4a246c030404d84ca019201ec04d005e00f2026c00b00aa00f400a8057009a018411992911595015e432847905090136026935480ab00f400a8055194214ac0df888b1851015612f806480a701bc8ed830d212d014615e817f00de024a027c0750005013631584790b4d0126024831d18d501260408f4680872cb4001403f802a1f5ca1881ce807b0004117800280730054734808f20d1007e01387d30766247a00cc3d71e29005e3b5825e801323e4a054007807e001c2e887990012025c98b801f0072001c2ca801700863cec10c804f017230ea00bd317003e00e4003859500d23cec10c804f0172000c1af8a9a8013270c0038027005e00fc00f85950faa174400c93170042356402840078012001c01f8017007a05f200bc009007e005c01ec04900f5005e003801700124c5c02980070f3a007c01387d50f361d2437f862126ee00f400b800905760a6c16b8de4807b001c02f8017800e009c03840098042001c013801f0faa4c5c3ce879b26ee08ec3a4807f0c42021c05b9058800f00840268007007a0cf402a9317007a00fc02680090faa007c51e83690bb207440e9805725ca1e54646887b06961d3c00b8149070610ac03380e915c9015e49e802b0696090c3df8621020648a449c403d807a0004130805705ad00f601e8057025901a600f93171ab1010e3218bc6807b1f545c3803d068e00ac1328c8d0faa0304000403d8e2a087c0a0401f8b3e010c01b801f069a482416b803d0056087c1a1403d808600dc00f82d724120d3448c81d300421bdc2cf816726ee1d040b8401f809a24640e88043004207ec2cf93170002007c01e94a500d2060401790d680d300842cf840c807b149c10587bd05d9007e0218037009a00041b787d50b3e0da448c81d100421bdc377803f0856145c918801f005e087c01e401f8a2e10ac291803706de08cc01084f700ce3e048e980e91de6473481491d7166603c4307892124ae23dc00f8757013d019e033847b1c3d019e7788eef1b4e3bb47358ed70c12118c42580f11dba248492b844d00e6007c3ab833b0caa3aa40fe8e8e80bb0604091404d80f600fa021c59f0faa008498b82990042167c3ea87950e921d2c497803f262e01ec226891903f62bfc0ea84f507be010c4e1899704a60b5c073805c80870604105821a807f00844848cbb007e010c67380691ac9010e4848043009a18ec0008067005e389408e4067a62e049c03a8bbc809b010c484803f262e049c65d9483004201ac3cb806d00ce00040178127076a132c071804d01ae0792036c07d1aca060492184f280d7242401f87d5262e32eca41802100d601f447181811ac901ae4849317024e010c033800100860da44849317024e32ec035807514920cdc141406b824e07dc1da406781de0ed2021c043012d013607283b48087242498b81271ab23e0c01683630466002c03380431976009c3bf87230492520c01087d50eba38aca8b8f710d8e071c810870b0c320904026825501b23982033d3171212049c0108c291ab23dc2021c067004d00fe3ea85dd03aa4c5c01080431b9600fc013802f036e09b201fd3170042242465d80431b96049c21b803f047a554c0778000808732ec21b804280b3007407f8c470472049461080590ad616842cb8c2d187a01b44c78bf11142087c46780a526a2300202cc01d154608e409292bb0f661ec43da87d7189231e46008059185a01b45f8821f27660b1c16581ff00061bf4035813d0fc501661e187c5003a03fc61080bf188e1a6c55181ed03ea016461e898f08761d1c0b188a1114a065c0d388cf0e0e2fc42a88b9f186901663d88c7924161ed400e816d264a01648f492291426085c4e082c880db00745518131078a) (q (ReplayFast.packedGroup 5 0x1e12f80030096000413289f50556001a001c0010006018c12f8ac70f8d000e000800300420994004800f289600449ad802f0166004c02c85a100160032007c00101bd0026132800100c6003c00b825f000a05ec19c800100420adc19a906900120bd401986c90049005e0109014801f00b40008063000a000400b8029001e012c12f89f504e620e200bc0050052099400183630002097c4fa817b0c6e09c416082b3040a2922004c27105e5000601f80170032006c021800900964e6c04280f51966049c084832f00020ccc06382bf22be007200dc01700960064021801b1ade017200dc03f002e006439c852100120cbc2064019802e002400c812700820cbc301953d0819006600b8099007e019400b8009065e00d4311951700962d6450980190036085a00ccc871e1609d41094017802e00fc016832f0002010c10f801517d9005e00f8003007e005c197802d06c600bc284946f1c41005e00b800900620cbc01e4017807e00b40048003065e005c00f802f056a0064153401f80120cbc6fd8c8680332c1c12f4017805a0d8c2958fc7005e487401d4009807e00241bb803f00120cbc04c802d009600ac15e4009809a0cbc0048013007e009c15a8003005a097c00b80190c422c2c3804019801a006423686a5194200e200bc03f005a097c1978009056a008c0274009803e0024017803f0e6200dc31087010f3e00b41978016801300bc001803f005a007c1b1832f001241a4555401f865e00bc15b803f005a097c00f802384460a9a00fc03f000600b412f832f005e0adc1b1801f076200246509393056614a415f8d910339007e01f9517005e000c0168363065e002400f82e2801336c4440872d004600244c48dc7085636e201fc03f069a1f02021c25d00c900fe4e18000807b0054614403b8396008c23c8880807300e46144005800a18f2018c005006100e60029020805300147714023800a25c200ec00525b500560029554802700147f5400f8d96528c45580450ca21b742f581e7081d00360028169206d002e00287630ecd00260048473000a40a2004ce85000b01941328003000a00240078ccf228600d40094009801a00d40028003001e3182002c015000608cc0048005004602640058003001e3c84024801d007600e414e8425005220ac9aa86a511e613dc03b85df0eba1c8c37e4023802a003c3018023006a0c22011c03900de00a2002c0050132000c004802280730c142fe4029801e425c18e8f2e8047003c710400580120054001800f013a001401a801300a50016004809d002a000c0078f2100de055c0bf800500e10026017803904be00a4030863700b6) (ReplayFast.packedGroup 1 0x42000400a81c6800301940008021057a000c04c82648003001c000800500c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34765 : (runProg 6 (evenMask 217) (s34765,get4 s34765 0) p34765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s34765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R Z7255 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4789,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R (R Z5662 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2537 113),(R Z6817 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R (R Z7573 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1076,(R Z4945 u76 76),Z1076,Z1076⟩,⟨(R u38 Z1947 38),(R Z5863 u120 120),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2768,(R Z6909 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z3828,Z7677,(R u65 Z449 65)⟩,⟨Z1291,Z5177,Z1291,Z1291⟩,⟨Z2145,Z6311,Z2145,Z2145⟩,⟨(R Z3016 u90 90),(R Z7040 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z689,Z4275,(R (R Z7771 u44 44) u108 108),Z689⟩,⟨Z1480,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1480,Z1480⟩,⟨(R u38 Z2359 38),(R (R Z6675 u44 44) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3214,(R (R Z7165 u44 44) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u65 Z29 65)⟩,⟨(R u87 Z949 87),(R (R Z4838 u32 32) u96 96),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1830,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2575 113),(R Z6839 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z268,Z3682,(R (R Z7600 u44 44) u108 108),Z268⟩,⟨(R u24 Z1092 24),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2039,(R (R (R Z6012 u44 44) u68 68) u108 108),Z2039,Z2039⟩,⟨(R u24 Z2866 24),Z6959,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z503,Z3873,(R (R Z7700 u44 44) u108 108),Z503⟩,⟨Z1307,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2181,Z6504,Z2181,Z2181⟩,⟨Z3068,Z7096,Z3068,Z3068⟩⟩,⟨⟨Z709,Z4490,Z7801,Z709⟩,⟨Z1508,(R Z5396 u103 103),Z1508,Z1508⟩,⟨Z2387,(R Z6722 u68 68),Z2387,Z2387⟩,⟨(R u63 Z3232 63),(R Z7189 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,Z7341,(R u65 Z66 65)⟩,⟨Z978,(R Z4882 u103 103),Z978,Z978⟩,⟨(R u38 Z1879 38),(R (R Z5748 u32 32) u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2658,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z315 15),Z3713,(R (R Z7626 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R u87 Z1168 87),(R Z5070 u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6095,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2943 113),Z6985,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3994 u90 90),(R (R Z7723 u44 44) u108 108),(R Z562 u76 76)⟩,⟨Z1387,(R (R Z5267 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2237 u108 108),(R Z6559 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),Z7117,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4548 u32 32) u96 96),Z7829,(R u15 Z727 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R (R Z5537 u32 32) u90 90) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6741 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7219 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z150,Z3575,Z7459,Z150⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4905 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u38 Z1931 38),(R Z5824 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2727 113),Z6888,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z394,Z3763,(R Z7649 u116 116),Z394⟩,⟨Z1236,(R (R Z5138 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2116,(R Z6195 u82 82),Z2116,Z2116⟩,⟨Z2984,(R Z7013 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4078 u32 32) u76 76) u96 96),Z7746,(R u15 Z630 15)⟩,⟨Z1414,(R Z5333 u90 90),Z1414,Z1414⟩,⟨Z2342,Z6616,Z2342,Z2342⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z755 79),(R Z4744 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1753,(R (R Z5581 u90 90) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2510 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z7237 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R Z7263 u82 82),(R u1 Z12 1)⟩,⟨Z875,Z4797,Z875,Z875⟩,⟨(R Z1812 u103 103),(R (R Z5711 u32 32) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2542 49),(R Z6821 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z7577,(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R (R Z4972 u76 76) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1998,(R Z5869 u120 120),Z1998,Z1998⟩,⟨Z2788,(R (R Z6914 u82 82) u116 116),Z2788,Z2788⟩⟩,⟨⟨Z459,Z3842,(R (R Z7681 u44 44) u108 108),Z459⟩,⟨Z1295,(R Z5187 u120 120),Z1295,Z1295⟩,⟨Z2155,(R (R Z6331 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R Z7044 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z693,(R Z4393 u90 90),(R Z7779 u116 116),Z693⟩,⟨Z1490,Z5375,Z1490,Z1490⟩,⟨(R u38 Z2363 38),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3218,Z7169,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u65 Z34 65)⟩,⟨(R u87 Z960 87),(R (R Z4852 u32 32) u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R Z1844 u44 44),(R (R (R Z5735 u32 32) u96 96) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2598 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z284,Z3688,Z7608,Z284⟩,⟨Z1096,(R (R Z5032 u76 76) u103 103),Z1096,Z1096⟩,⟨(R u38 Z2043 38),Z6031,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u24 Z2877 24),(R (R Z6966 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3877,Z7705,(R (R Z509 u76 76) u90 90)⟩,⟨Z1314,(R (R Z5236 u32 32) u96 96),Z1314,Z1314⟩,⟨(R Z2185 u108 108),(R (R Z6516 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3094 u44 44),Z7100,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z713,(R (R Z4516 u32 32) u96 96),(R (R Z7810 u44 44) u108 108),Z713⟩,⟨Z1518,Z5404,Z1518,Z1518⟩,⟨(R Z2396 u102 102),(R Z6727 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7193 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z7371,Z88⟩,⟨(R u24 Z982 24),Z4888,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1891,(R (R Z5752 u32 32) u96 96),Z1891,Z1891⟩,⟨Z2666,(R Z6868 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3721,Z7636,(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5077 u32 32) u96 96),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6991,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z576,Z4002,(R Z7727 u116 116),Z576⟩,⟨(R Z1392 u95 95),Z5276,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2295,Z6579,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z7124,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4626 u103 103),(R (R Z7833 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2477 u44 44),(R Z6747 u68 68),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z7466,Z160⟩,⟨(R Z1044 u23 23),(R Z4914 u76 76),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u38 Z1935 38),(R Z5833 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2738 113),Z6893,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3769,(R Z7657 u116 116),(R (R Z404 u68 68) u88 88)⟩,⟨Z1260,(R (R Z5143 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2125,(R Z6207 u82 82),Z2125,Z2125⟩,⟨Z2990,(R Z7019 u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4148 u32 32) u96 96),Z7752,(R u79 Z646 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5337 u90 90) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z6631,Z2347,Z2347⟩,⟨Z3198,Z7150,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z760 15),Z4761,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),(R (R Z5601 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6767 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7241 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R Z7268 u82 82),(R u65 Z20 65)⟩,⟨Z888,(R Z4819 u90 90),Z888,Z888⟩,⟨(R Z1817 u103 103),(R (R Z5715 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2546 49),(R Z6827 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3661,(R (R Z7583 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1084,(R (R (R Z4991 u32 32) u76 76) u96 96),Z1084,Z1084⟩,⟨(R u38 Z2031 38),(R Z5959 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6929 u116 116),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z471,Z3854,Z7689,Z471⟩,⟨Z1299,Z5195,Z1299,Z1299⟩,⟨Z2167,Z6420,Z2167,Z2167⟩,⟨(R u127 Z3049 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,(R (R Z4428 u32 32) u96 96),(R (R (R Z7788 u44 44) u108 108) u116 116),Z697⟩,⟨(R Z1495 u95 95),(R Z5379 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u38 Z2368 38),(R (R Z6688 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3222,(R Z7173 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R Z7289 u82 82),(R u1 Z38 1)⟩,⟨Z967,(R (R (R Z4856 u32 32) u96 96) u120 120),Z967,Z967⟩,⟨(R (R Z1867 u68 68) u116 116),(R (R (R Z5740 u32 32) u96 96) u120 120),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u113 Z2633 113),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z294,Z3696,(R Z7615 u116 116),Z294⟩,⟨Z1122,(R (R Z5055 u76 76) u120 120),Z1122,Z1122⟩,⟨Z2047,Z6059,Z2047,Z2047⟩,⟨(R u49 Z2917 49),Z6974,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,Z7711,(R u15 Z518 15)⟩,⟨Z1364,(R (R Z5258 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2203,Z6539,Z2203,Z2203⟩,⟨Z3110,Z7106,Z3110,Z3110⟩⟩,⟨⟨Z717,(R (R Z4532 u32 32) u96 96),Z7817,Z717⟩,⟨Z1534,Z5414,Z1534,Z1534⟩,⟨(R Z2400 u102 102),(R Z6732 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3248 127),(R Z7198 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,Z7422,(R u1 Z104 1)⟩,⟨Z986,(R Z4895 u120 120),Z986,Z986⟩,⟨(R (R Z1920 u102 102) u103 103),Z5774,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2672,(R (R (R Z6876 u44 44) u68 68) u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u24 Z356 24),Z3738,Z7641,(R u24 Z356 24)⟩,⟨(R u24 Z1195 24),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2105,Z6147,Z2105,Z2105⟩,⟨Z2961,Z6997,Z2961,Z2961⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4008 u32 32) u96 96),Z7732,(R Z587 u44 44)⟩,⟨Z1397,Z5303,Z1397,Z1397⟩,⟨Z2321,(R Z6591 u116 116),Z2321,Z2321⟩,⟨(R u127 Z3162 127),Z7129,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4682 u120 120),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5562 u90 90) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2495,(R (R Z6752 u68 68) u82 82),Z2495,Z2495⟩,⟨(R u63 Z3272 63),(R Z7228 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z167,Z3602,Z7472,Z167⟩,⟨(R u87 Z1051 87),(R Z4921 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z1939 38),Z5843,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2745 113),Z6899,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3793,Z7663,(R u1 Z415 1)⟩,⟨Z1280,(R (R Z5147 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2133,(R Z6219 u82 82),Z2133,Z2133⟩,⟨Z3002,(R (R (R Z7028 u44 44) u108 108) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z657 79),Z4190,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u79 Z657 79)⟩,⟨Z1447,Z5346,Z1447,Z1447⟩,⟨Z2351,(R Z6643 u116 116),Z2351,Z2351⟩,⟨Z3202,(R Z7155 u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z767 15),(R Z4770 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R (R Z5607 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2528 113),(R Z6777 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z7246 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7274 u82 82),(R u65 Z24 65)⟩,⟨(R Z939 u23 23),(R Z4825 u90 90),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1822,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2550 49),(R (R (R Z6834 u44 44) u68 68) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3671,Z7587,(R u38 Z256 38)⟩,⟨(R u24 Z1088 24),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2035,(R Z6007 u68 68),Z2035,Z2035⟩,⟨Z2806,Z6939,Z2806,Z2806⟩⟩,⟨⟨Z478,Z3861,(R Z7694 u116 116),Z478⟩,⟨Z1303,Z5201,Z1303,Z1303⟩,⟨Z2171,(R (R Z6475 u44 44) u108 108),Z2171,Z2171⟩,⟨(R u127 Z3057 127),(R Z7052 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z705,(R Z4460 u120 120),(R Z7794 u116 116),Z705⟩,⟨Z1500,(R Z5391 u103 103),Z1500,Z1500⟩,⟨Z2380,(R (R Z6714 u68 68) u82 82),Z2380,Z2380⟩,⟨Z3226,(R Z7181 u82 82),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7325,(R u1 Z42 1)⟩,⟨Z973,(R Z4876 u103 103),Z973,Z973⟩,⟨Z1871,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1871,Z1871⟩,⟨(R Z2645 u116 116),(R Z6859 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3703,(R Z7620 u116 116),(R Z298 u102 102)⟩,⟨(R Z1126 u88 88),(R Z5065 u103 103),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨(R u49 Z2929 49),Z6980,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,Z7716,(R u79 Z551 79)⟩,⟨Z1375,(R (R Z5263 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,⟨(R (R Z3121 u108 108) u116 116),Z7112,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z721,(R (R (R Z4541 u32 32) u96 96) u120 120),(R (R (R Z7824 u44 44) u108 108) u116 116),Z721⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5532 u32 32) u90 90) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6737 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7215 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,Z7440,(R u65 Z129 65)⟩,⟨Z990,Z4900,Z990,Z990⟩,⟨(R u38 Z1927 38),(R Z5787 u120 120),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2707 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3759,Z7645,(R u24 Z369 24)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R (R Z5112 u90 90) u120 120),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2110,(R Z6159 u116 116),Z2110,Z2110⟩,⟨Z2977,Z7009,Z2977,Z2977⟩⟩,⟨⟨(R Z591 u44 44),Z4034,Z7741,(R Z591 u44 44)⟩,⟨Z1404,(R Z5327 u90 90),Z1404,Z1404⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4734 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5569 u90 90) u120 120),Z1712,Z1712⟩,⟨(R Z2503 u108 108),(R (R Z6756 u68 68) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3633,(R Z7487 u116 116),(R u1 Z207 1)⟩,⟨Z1058,(R (R Z4934 u76 76) u120 120),Z1058,Z1058⟩,⟨(R u38 Z1943 38),(R Z5850 u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2761 38),(R Z6904 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3811,(R Z7670 u116 116),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z5173,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,Z6264,Z2141,Z2141⟩,⟨Z3012,Z7033,Z3012,Z3012⟩⟩,⟨⟨Z671,(R (R Z4269 u32 32) u96 96),(R Z7766 u116 116),Z671⟩,⟨Z1471,(R (R Z5366 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2355,Z6660,Z2355,Z2355⟩,⟨Z3210,Z7159,Z3210,Z3210⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4781 u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1785,(R (R Z5656 u32 32) u96 96),Z1785,Z1785⟩,⟨(R u113 Z2533 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,(R Z7251 u82 82),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7256 u82 82),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4791 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1791,Z5665,Z1791,Z1791⟩,⟨(R u113 Z2538 113),(R Z6818 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,Z7574,(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),(R (R Z4949 u76 76) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z1948 38),Z5864,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u38 Z2769 38),(R Z6910 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R (R Z7678 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1292,Z5183,Z1292,Z1292⟩,⟨Z2146,Z6312,Z2146,Z2146⟩,⟨(R Z3017 u90 90),(R Z7041 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z690,Z4294,Z7772,Z690⟩,⟨Z1481,(R (R Z5371 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2360,(R (R Z6676 u44 44) u108 108),Z2360,Z2360⟩,⟨Z3215,(R (R Z7166 u44 44) u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z7279 u82 82),(R u65 Z30 65)⟩,⟨(R u87 Z950 87),(R Z4846 u120 120),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1831,(R (R Z5732 u32 32) u96 96),Z1831,Z1831⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6840 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z275,Z3683,Z7601,Z275⟩,⟨Z1093,(R (R (R Z5011 u32 32) u76 76) u96 96),Z1093,Z1093⟩,⟨Z2040,(R Z6015 u68 68),Z2040,Z2040⟩,⟨Z2871,Z6960,Z2871,Z2871⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3874,Z7701,(R (R Z506 u76 76) u90 90)⟩,⟨Z1308,(R Z5225 u90 90),Z1308,Z1308⟩,⟨Z2182,Z6507,Z2182,Z2182⟩,⟨Z3071,Z7097,Z3071,Z3071⟩⟩,⟨⟨Z710,(R Z4502 u120 120),Z7804,Z710⟩,⟨Z1509,Z5399,Z1509,Z1509⟩,⟨Z2390,(R Z6723 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3235 63),(R Z7190 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7343,(R u65 Z68 65)⟩,⟨Z979,Z4884,Z979,Z979⟩,⟨(R u38 Z1880 38),(R (R Z5749 u32 32) u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2661,(R Z6865 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u15 Z318 15),Z3716,Z7629,(R u15 Z318 15)⟩,⟨(R u87 Z1174 87),Z5071,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6103 u82 82),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2946 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z567,(R Z3996 u90 90),(R (R (R Z7724 u44 44) u108 108) u116 116),Z567⟩,⟨(R Z1388 u95 95),(R Z5269 u103 103),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2238 u108 108),Z6563,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z7118,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4552 u32 32) u96 96),(R Z7830 u116 116),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,(R (R (R Z6743 u44 44) u68 68) u108 108),Z2454,Z2454⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7220 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3578,Z7462,Z152⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4907 u76 76) u90 90),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1932 38),(R Z5827 u103 103),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2731 113),Z6889,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3764,Z7650,(R (R Z400 u68 68) u88 88)⟩,⟨Z1241,(R (R (R Z5140 u32 32) u96 96) u103 103),Z1241,Z1241⟩,⟨Z2119,(R Z6196 u82 82),Z2119,Z2119⟩,⟨Z2986,Z7014,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R Z7749 u44 44) u108 108),(R u15 Z634 15)⟩,⟨Z1429,(R Z5334 u90 90),Z1429,Z1429⟩,⟨Z2343,(R Z6619 u116 116),Z2343,Z2343⟩,⟨Z3195,(R (R Z7147 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4751,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1754,(R Z5583 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2511 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R Z7238 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3433,(R Z7264 u82 82),(R u1 Z14 1)⟩,⟨Z885,(R (R (R Z4815 u32 32) u90 90) u96 96),Z885,Z885⟩,⟨(R Z1813 u103 103),(R (R Z5712 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2543 49),(R Z6822 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7578,(R u65 Z233 65)⟩,⟨Z1081,(R (R Z4975 u76 76) u90 90),Z1081,Z1081⟩,⟨Z2001,(R Z5870 u120 120),Z2001,Z2001⟩,⟨Z2797,(R Z6915 u82 82),Z2797,Z2797⟩⟩,⟨⟨Z460,Z3847,Z7683,Z460⟩,⟨Z1296,Z5189,Z1296,Z1296⟩,⟨Z2156,(R (R Z6332 u44 44) u108 108),Z2156,Z2156⟩,⟨(R u63 Z3035 63),(R Z7045 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z694,(R (R Z4410 u90 90) u120 120),Z7780,Z694⟩,⟨Z1491,Z5376,Z1491,Z1491⟩,⟨Z2364,(R (R Z6683 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3219,(R Z7170 u116 116),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R (R Z7286 u44 44) u82 82) u108 108),Z35⟩,⟨(R u87 Z961 87),(R (R Z4853 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1845,(R (R Z5736 u32 32) u96 96),Z1845,Z1845⟩,⟨(R u49 Z2607 49),(R Z6846 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z285,Z3690,Z7610,Z285⟩,⟨Z1110,(R Z5038 u76 76),Z1110,Z1110⟩,⟨(R u38 Z2044 38),(R Z6035 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u24 Z2878 24),Z6967,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z510 u90 90),Z3878,(R (R Z7707 u44 44) u108 108),(R Z510 u90 90)⟩,⟨Z1341,(R (R Z5247 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6519,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3096 u44 44),(R (R Z7102 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z714,(R (R (R Z4522 u32 32) u96 96) u103 103),(R (R Z7811 u44 44) u108 108),Z714⟩,⟨Z1519,Z5408,Z1519,Z1519⟩,⟨Z2397,(R (R Z6728 u68 68) u116 116),Z2397,Z2397⟩,⟨(R u63 Z3241 63),(R Z7194 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R Z7380 u116 116),(R u1 Z91 1)⟩,⟨(R u24 Z983 24),Z4890,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1897,(R Z5764 u103 103),Z1897,Z1897⟩,⟨Z2667,(R (R (R Z6869 u44 44) u68 68) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3722,(R (R Z7638 u44 44) u108 108),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5081,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2084,Z6135,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6993,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,(R (R Z4005 u32 32) u96 96),Z7728,Z579⟩,⟨(R Z1393 u95 95),(R Z5287 u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2300,(R (R Z6583 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z7125 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4634 u103 103),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5544 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R (R Z6748 u68 68) u82 82),Z2478,Z2478⟩,⟨(R u63 Z3267 63),(R Z7225 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z161,Z3593,(R (R Z7469 u44 44) u108 108),Z161⟩,⟨(R Z1045 u23 23),(R Z4917 u76 76),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1936 38),(R Z5834 u103 103),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2739 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3771,Z7658,Z406⟩,⟨Z1273,(R (R Z5144 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2128,(R Z6211 u82 82),Z2128,Z2128⟩,⟨Z2992,Z7020,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z647 79),(R Z4158 u103 103),Z7753,(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5339 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2348,(R (R Z6635 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3199,Z7151,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z762 15),(R Z4765 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1761 u102 102),(R (R Z5604 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2525 113),(R Z6768 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7270 u82 82),(R u65 Z21 65)⟩,⟨Z889,(R Z4821 u90 90),Z889,Z889⟩,⟨Z1818,(R (R Z5716 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R Z6829 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z244,Z3665,Z7584,Z244⟩,⟨Z1085,(R (R (R Z5002 u32 32) u76 76) u96 96),Z1085,Z1085⟩,⟨(R u38 Z2032 38),(R (R Z5963 u68 68) u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6935,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z472,Z3858,Z7690,Z472⟩,⟨Z1300,(R (R Z5197 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2168,(R (R Z6431 u44 44) u108 108),Z2168,Z2168⟩,⟨(R u127 Z3050 127),(R Z7049 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,(R Z4438 u103 103),(R (R Z7789 u44 44) u108 108),Z702⟩,⟨(R Z1496 u95 95),Z5380,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2375,Z6695,Z2375,Z2375⟩,⟨Z3223,(R Z7176 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R (R Z7290 u82 82) u116 116),(R u1 Z39 1)⟩,⟨Z970,(R (R Z4857 u32 32) u96 96),Z970,Z970⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z5741 u32 32) u96 96),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2634 113),(R (R Z6853 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3697,Z7616,(R Z295 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5059 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2048,Z6063,Z2048,Z2048⟩,⟨(R u49 Z2920 49),Z6975,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,(R (R Z7713 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1366,(R (R (R Z5260 u32 32) u96 96) u103 103),Z1366,Z1366⟩,⟨(R Z2212 u44 44),Z6540,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7107,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z718,(R (R Z4536 u32 32) u96 96),(R (R Z7818 u44 44) u108 108),Z718⟩,⟨Z1535,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1535,Z1535⟩,⟨Z2401,(R Z6733 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z7427,(R u65 Z126 65)⟩,⟨(R u24 Z987 24),Z4897,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1922 u102 102),Z5779,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2673,(R (R (R Z6877 u44 44) u68 68) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u24 Z359 24),Z3739,Z7642,(R u24 Z359 24)⟩,⟨(R u24 Z1198 24),(R Z5105 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2107,(R (R Z6151 u44 44) u108 108),Z2107,Z2107⟩,⟨Z2965,(R Z6998 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z588 u44 44),(R Z4018 u103 103),Z7734,(R Z588 u44 44)⟩,⟨Z1398,(R Z5304 u120 120),Z1398,Z1398⟩,⟨Z2326,Z6593,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7131,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4710 u120 120),(R (R Z7844 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2496,(R (R Z6753 u68 68) u82 82),Z2496,Z2496⟩,⟨(R u127 Z3291 127),(R Z7229 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z194,Z3613,(R (R (R Z7480 u44 44) u108 108) u116 116),Z194⟩,⟨(R u87 Z1052 87),(R (R Z4923 u76 76) u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z1940 38),Z5846,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2750,Z6900,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z426 1),Z3794,Z7665,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),(R Z5149 u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,(R Z6220 u82 82),Z2134,Z2134⟩,⟨Z3003,(R (R Z7029 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z658 79),Z4192,(R (R Z7761 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1465,(R (R Z5352 u32 32) u96 96),Z1465,Z1465⟩,⟨Z2352,(R (R Z6655 u44 44) u108 108),Z2352,Z2352⟩,⟨Z3203,Z7156,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4773 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,(R Z5614 u120 120),Z1770,Z1770⟩,⟨(R u113 Z2529 113),(R Z6785 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R Z7247 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7275 u82 82) u116 116),(R u65 Z25 65)⟩,⟨(R Z940 u23 23),(R (R Z4827 u32 32) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1824,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2551 49),(R Z6835 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3672,Z7590,(R u38 Z262 38)⟩,⟨(R u24 Z1089 24),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2036,(R Z6008 u68 68),Z2036,Z2036⟩,⟨(R u63 Z2814 63),Z6942,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z483,Z3863,Z7695,Z483⟩,⟨Z1304,Z5204,Z1304,Z1304⟩,⟨Z2172,Z6495,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z7069,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,(R (R Z4470 u32 32) u96 96),(R (R Z7798 u44 44) u108 108),Z706⟩,⟨Z1505,(R Z5393 u103 103),Z1505,Z1505⟩,⟨Z2381,(R Z6719 u68 68),Z2381,Z2381⟩,⟨Z3227,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,Z7333,(R u1 Z43 1)⟩,⟨Z974,(R Z4877 u103 103),Z974,Z974⟩,⟨(R u38 Z1873 38),(R (R Z5745 u32 32) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2652,(R (R Z6860 u68 68) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z299 u102 102),Z3704,(R (R Z7623 u44 44) u108 108),(R Z299 u102 102)⟩,⟨(R Z1127 u82 82),Z5066,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2074,Z6079,Z2074,Z2074⟩,⟨(R u49 Z2930 49),Z6981,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3930 u32 32) u96 96),Z7717,(R u79 Z555 79)⟩,⟨Z1376,(R (R Z5264 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2231,(R (R Z6551 u44 44) u108 108),Z2231,Z2231⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7113 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z722,(R (R (R Z4542 u32 32) u96 96) u120 120),(R (R Z7825 u44 44) u108 108),Z722⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6738 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7216 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7442,(R u65 Z130 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4901 u120 120),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1928 38),(R Z5819 u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2717 49),(R Z6883 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3760,Z7646,(R u24 Z372 24)⟩,⟨(R (R u24 (R Z1207 u23 23) 24) u32 32),(R Z5114 u90 90),(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R u24 (R Z1207 u23 23) 24) u32 32)⟩,⟨Z2112,Z6163,Z2112,Z2112⟩,⟨Z2978,Z7010,Z2978,Z2978⟩⟩,⟨⟨Z618,(R Z4038 u120 120),(R (R Z7743 u44 44) u108 108),Z618⟩,⟨Z1408,(R Z5328 u90 90),Z1408,Z1408⟩,⟨Z2330,(R (R Z6611 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3175,Z7136,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4735 u76 76),(R (R Z7848 u44 44) u108 108),(R u79 Z748 79)⟩,⟨(R u38 Z1723 38),(R Z5571 u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2504,(R (R Z6757 u68 68) u82 82),Z2504,Z2504⟩,⟨Z3317,(R Z7234 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3635,Z7567,(R u1 Z211 1)⟩,⟨(R u87 Z1063 87),(R (R Z4938 u76 76) u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z1944 38),Z5853,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2762,(R Z6905 u82 82),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z441 65),Z3813,Z7671,(R u65 Z441 65)⟩,⟨Z1287,Z5174,Z1287,Z1287⟩,⟨Z2142,(R (R Z6275 u44 44) u108 108),Z2142,Z2142⟩,⟨(R Z3013 u90 90),(R Z7034 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z676,(R (R Z4270 u32 32) u96 96),(R Z7767 u116 116),Z676⟩,⟨Z1473,(R (R Z5367 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u38 Z2356 38),(R Z6663 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3211,Z7162,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4783,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R (R Z5659 u32 32) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6791 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7257 u82 82),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4795,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2540 113),(R Z6819 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7575 u116 116),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z1950 38),Z5865,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u38 Z2773 38),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z452 65)⟩,⟨Z1293,(R Z5184 u120 120),Z1293,Z1293⟩,⟨Z2153,Z6320,Z2153,Z2153⟩,⟨Z3018,(R Z7042 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z691,(R (R (R Z4378 u32 32) u90 90) u96 96),Z7774,Z691⟩,⟨Z1482,(R (R Z5372 u32 32) u96 96),Z1482,Z1482⟩,⟨Z2361,(R (R (R Z6677 u44 44) u108 108) u116 116),Z2361,Z2361⟩,⟨Z3216,(R Z7167 u116 116),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u65 Z31 65)⟩,⟨Z951,(R (R Z4849 u32 32) u96 96),Z951,Z951⟩,⟨Z1834,(R (R Z5733 u32 32) u96 96),Z1834,Z1834⟩,⟨Z2594,(R Z6841 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z276,Z3684,Z7604,Z276⟩,⟨Z1094,(R Z5014 u76 76),Z1094,Z1094⟩,⟨(R u38 Z2041 38),(R (R Z6019 u68 68) u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u24 Z2872 24),Z6963,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z507 u76 76),Z3875,(R Z7702 u116 116),(R Z507 u76 76)⟩,⟨Z1311,(R Z5228 u90 90),Z1311,Z1311⟩,⟨(R Z2183 u108 108),Z6511,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3073,Z7098,Z3073,Z3073⟩⟩,⟨⟨Z711,(R (R Z4513 u32 32) u96 96),(R (R Z7808 u44 44) u108 108),Z711⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2393,(R Z6724 u68 68),Z2393,Z2393⟩,⟨(R u63 Z3237 63),(R Z7191 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7350 u116 116),(R u65 Z70 65)⟩,⟨Z980,Z4885,Z980,Z980⟩,⟨(R u38 Z1881 38),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2664,(R (R Z6866 u68 68) u116 116),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z328 79),Z3718,(R Z7631 u116 116),(R u79 Z328 79)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5072,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6107,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2947 113),Z6988,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z568,Z3998,(R (R Z7725 u44 44) u108 108),Z568⟩,⟨(R Z1389 u95 95),Z5273,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2240 u108 108),Z6564,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3138 63),Z7121,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4561,(R Z7831 u116 116),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2475 u44 44),(R (R Z6745 u68 68) u116 116),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3264,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z7464,Z158⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1933 38),(R Z5828 u103 103),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2732 113),Z6890,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3765,Z7651,(R (R Z402 u68 68) u88 88)⟩,⟨Z1242,(R (R Z5141 u32 32) u96 96),Z1242,Z1242⟩,⟨Z2121,(R Z6203 u82 82),Z2121,Z2121⟩,⟨Z2987,(R (R Z7017 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z643,(R (R Z4110 u76 76) u120 120),Z7750,Z643⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5335 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2344,Z6623,Z2344,Z2344⟩,⟨Z3196,Z7148,Z3196,Z3196⟩⟩,⟨⟨Z758,(R Z4754 u90 90),Z758,Z758⟩,⟨Z1758,(R (R Z5598 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u49 Z2514 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z7239 u82 82),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7266 u82 82),(R u1 Z18 1)⟩,⟨Z886,(R Z4816 u90 90),Z886,Z886⟩,⟨(R Z1814 u103 103),(R (R Z5713 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2544 49),(R (R (R Z6824 u44 44) u68 68) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,Z7580,(R u65 Z237 65)⟩,⟨Z1082,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1082,Z1082⟩,⟨Z2002,(R (R Z5934 u44 44) u108 108),Z2002,Z2002⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6916 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z463,Z3848,(R Z7685 u116 116),Z463⟩,⟨Z1297,(R Z5190 u120 120),Z1297,Z1297⟩,⟨(R Z2157 u44 44),(R Z6339 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7046 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,(R (R Z4412 u90 90) u120 120),(R (R Z7782 u44 44) u108 108),Z695⟩,⟨Z1492,Z5377,Z1492,Z1492⟩,⟨(R u38 Z2365 38),(R (R Z6684 u44 44) u108 108),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3220,(R Z7171 u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R Z7287 u82 82) u116 116),(R u1 Z36 1)⟩,⟨(R u87 Z962 87),(R (R Z4854 u32 32) u96 96),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5737 u32 32) u96 96),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2610 49),(R Z6848 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z287,Z3691,(R (R Z7613 u44 44) u108 108),Z287⟩,⟨Z1111,(R Z5040 u76 76),Z1111,Z1111⟩,⟨(R u38 Z2045 38),(R Z6036 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2880,Z6971,Z2880,Z2880⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3879,Z7708,(R (R Z511 u76 76) u90 90)⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z6535,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3097 u44 44),(R Z7104 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z715,(R (R (R Z4524 u32 32) u96 96) u103 103),Z7813,Z715⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨(R Z2398 u102 102),(R Z6729 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3242 63),(R Z7195 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R (R (R Z7389 u44 44) u108 108) u116 116),(R u1 Z92 1)⟩,⟨Z984,Z4893,Z984,Z984⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z5765 u103 103) u120 120),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2670,(R (R (R Z6874 u44 44) u68 68) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3733,Z7639,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5084,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2086,Z6139,Z2086,Z2086⟩,⟨(R u113 Z2956 113),Z6994,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z582,(R (R Z4006 u32 32) u96 96),Z7729,Z582⟩,⟨Z1394,(R (R Z5289 u103 103) u120 120),Z1394,Z1394⟩,⟨Z2318,(R (R Z6584 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z7126,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4638 u103 103) u120 120),(R (R Z7835 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5550 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2479 u44 44),(R (R Z6749 u68 68) u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7226 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z164,Z3595,Z7470,Z164⟩,⟨(R Z1046 u23 23),(R (R Z4918 u76 76) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1937 38),(R (R Z5835 u103 103) u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2743 113),Z6897,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3773,Z7660,(R u1 Z411 1)⟩,⟨Z1274,(R (R (R Z5145 u32 32) u96 96) u120 120),Z1274,Z1274⟩,⟨Z2130,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2130,Z2130⟩,⟨Z2994,(R (R Z7022 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z648 79),Z4162,(R (R Z7754 u44 44) u108 108),(R u79 Z648 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2349,(R (R Z6636 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3200,(R (R Z7153 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z763 15),Z4766,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1762,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2526 113),(R Z6772 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7244 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7271 u82 82),(R u65 Z22 65)⟩,⟨Z917,(R Z4822 u90 90),Z917,Z917⟩,⟨Z1819,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2548 49),(R Z6830 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z247,Z3666,(R Z7585 u116 116),Z247⟩,⟨Z1086,(R (R (R (R Z5004 u32 32) u76 76) u96 96) u103 103),Z1086,Z1086⟩,⟨(R u38 Z2033 38),(R Z5991 u68 68),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2804 u102 102),Z6936,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z473,Z3859,(R (R Z7692 u44 44) u108 108),Z473⟩,⟨Z1301,Z5198,Z1301,Z1301⟩,⟨Z2169,(R (R Z6432 u44 44) u108 108),Z2169,Z2169⟩,⟨(R u127 Z3051 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,Z4442,(R (R Z7790 u44 44) u108 108),Z703⟩,⟨(R Z1497 u95 95),Z5381,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨Z3224,(R Z7177 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R (R Z7291 u82 82) u116 116),(R u1 Z40 1)⟩,⟨(R u24 Z971 24),(R (R Z4858 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R Z5742 u32 32) u96 96),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2635 113),(R Z6854 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3699,Z7617,(R Z296 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5062 u32 32) u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2049,Z6069,Z2049,Z2049⟩,⟨(R u49 Z2921 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,Z7714,(R u15 Z531 15)⟩,⟨Z1369,(R (R Z5261 u32 32) u96 96),Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z6543,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3119 u116 116),Z7108,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z719,(R (R Z4538 u32 32) u96 96),(R Z7820 u116 116),Z719⟩,⟨Z1536,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6735 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7200 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,(R (R Z7429 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z988 24),(R Z4898 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1925 38),(R Z5783 u120 120),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2700,(R (R Z6878 u68 68) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u24 Z365 24),Z3756,Z7643,(R u24 Z365 24)⟩,⟨(R u24 Z1201 24),(R (R Z5107 u90 90) u103 103),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2108,(R (R Z6152 u44 44) u108 108),Z2108,Z2108⟩,⟨Z2966,Z6999,Z2966,Z2966⟩⟩,⟨⟨(R Z589 u44 44),(R Z4020 u103 103),(R (R Z7736 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1402,(R Z5307 u120 120),Z1402,Z1402⟩,⟨Z2327,Z6603,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4724 u120 120),(R (R Z7845 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5567 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2501 u108 108),(R (R Z6754 u68 68) u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3293 127),(R Z7230 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R (R Z7481 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u87 Z1053 87),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z1941 38),(R Z5847 u120 120),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2753,(R Z6901 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z434 65),Z3799,Z7666,(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5150,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,(R (R Z6223 u82 82) u116 116),Z2135,Z2135⟩,⟨Z3005,(R (R Z7030 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4210 u32 32) u96 96),(R (R Z7762 u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1469,(R (R Z5363 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u38 Z2353 38),(R (R Z6656 u44 44) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3208,Z7157,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z788 79),Z4779,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,Z5643,Z1782,Z1782⟩,⟨(R u113 Z2530 113),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7249 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R Z7276 u82 82),(R u65 Z26 65)⟩,⟨Z941,(R Z4835 u120 120),Z941,Z941⟩,⟨Z1825,(R (R (R (R Z5729 u32 32) u96 96) u103 103) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2572 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3675,(R (R Z7592 u44 44) u108 108),(R u38 Z263 38)⟩,⟨(R u24 Z1090 24),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2037,(R (R (R Z6009 u44 44) u68 68) u108 108),Z2037,Z2037⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6943 u116 116),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z484,Z3866,Z7696,Z484⟩,⟨Z1305,(R Z5205 u120 120),Z1305,Z1305⟩,⟨Z2179,Z6496,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z707,(R (R Z4472 u32 32) u96 96),Z7799,Z707⟩,⟨Z1506,(R (R Z5394 u103 103) u120 120),Z1506,Z1506⟩,⟨Z2384,(R Z6720 u68 68),Z2384,Z2384⟩,⟨Z3228,(R (R Z7185 u82 82) u116 116),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7338 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z976 24),(R Z4879 u103 103),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z1874 38),(R (R Z5746 u32 32) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2655,(R Z6861 u68 68),Z2655,Z2655⟩⟩,⟨⟨Z300,Z3706,(R (R (R Z7624 u44 44) u108 108) u116 116),Z300⟩,⟨(R (R Z1128 u82 82) u88 88),Z5068,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z6083 u44 44) u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2932 49),Z6982,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3976 u76 76),(R (R Z7718 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1381,(R (R (R Z5265 u32 32) u96 96) u120 120),Z1381,Z1381⟩,⟨Z2235,(R (R Z6552 u44 44) u108 108),Z2235,Z2235⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7115 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z723,(R (R (R Z4543 u32 32) u96 96) u120 120),(R (R Z7826 u44 44) u108 108),Z723⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5535 u32 32) u90 90) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6739 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7217 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3572,(R Z7450 u116 116),(R Z139 u68 68)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4902 u120 120),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1929 38),(R (R Z5820 u103 103) u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2718 49),(R Z6884 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z375,Z3761,(R (R Z7647 u44 44) u108 108),Z375⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5116 u32 32) u96 96),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2113,(R Z6175 u82 82),Z2113,Z2113⟩,⟨Z2980,(R (R Z7011 u44 44) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z621 15),(R Z4040 u120 120),Z7744,(R u15 Z621 15)⟩,⟨Z1409,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1409,Z1409⟩,⟨Z2338,(R (R Z6612 u44 44) u108 108),Z2338,Z2338⟩,⟨Z3177,Z7137,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4737 u76 76) u90 90),Z7851,(R u79 Z750 79)⟩,⟨Z1736,(R Z5577 u90 90),Z1736,Z1736⟩,⟨(R Z2505 u108 108),(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3318,(R (R Z7235 u82 82) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3637,Z7568,(R u1 Z212 1)⟩,⟨(R u87 Z1064 87),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z1945 38),(R Z5857 u120 120),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u38 Z2763 38),(R Z6906 u82 82),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z7672,(R u65 Z446 65)⟩,⟨Z1289,(R Z5175 u120 120),Z1289,Z1289⟩,⟨Z2143,(R (R Z6276 u44 44) u108 108),Z2143,Z2143⟩,⟨(R Z3014 u90 90),Z7036,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z682,(R (R Z4271 u32 32) u96 96),Z7769,Z682⟩,⟨Z1478,(R (R Z5368 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u38 Z2357 38),Z6667,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3212,(R (R Z7163 u44 44) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4785 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2535 113),(R Z6811 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R Z7253 u82 82),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4796 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,(R (R Z5710 u32 32) u96 96),Z1800,Z1800⟩,⟨Z2541,(R Z6820 u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3645,Z7576,(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),(R (R Z4969 u76 76) u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1978,(R Z5866 u120 120),Z1978,Z1978⟩,⟨Z2775,(R Z6913 u82 82),Z2775,Z2775⟩⟩,⟨⟨Z455,Z3831,(R (R Z7680 u44 44) u108 108),Z455⟩,⟨Z1294,Z5186,Z1294,Z1294⟩,⟨Z2154,Z6323,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z7043 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,(R (R (R Z4380 u32 32) u90 90) u96 96),(R (R Z7777 u44 44) u108 108),Z692⟩,⟨Z1483,(R Z5374 u103 103),Z1483,Z1483⟩,⟨(R u38 Z2362 38),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3217,Z7168,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u65 Z32 65)⟩,⟨Z952,(R (R (R Z4851 u32 32) u96 96) u103 103),Z952,Z952⟩,⟨Z1837,(R (R Z5734 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2597 49),(R (R (R Z6843 u44 44) u68 68) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z281,Z3686,(R (R Z7607 u44 44) u108 108),Z281⟩,⟨Z1095,(R (R Z5031 u76 76) u103 103),Z1095,Z1095⟩,⟨(R u38 Z2042 38),(R Z6028 u68 68),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u24 Z2875 24),Z6964,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3876,Z7703,(R (R Z508 u76 76) u90 90)⟩,⟨Z1312,(R (R Z5232 u90 90) u120 120),Z1312,Z1312⟩,⟨(R Z2184 u108 108),(R (R Z6515 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3086,Z7099,Z3086,Z3086⟩⟩,⟨⟨Z712,(R (R Z4515 u32 32) u96 96),(R (R (R Z7809 u44 44) u108 108) u116 116),Z712⟩,⟨Z1517,Z5402,Z1517,Z1517⟩,⟨(R Z2395 u102 102),(R (R (R Z6726 u44 44) u68 68) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3238 63),(R Z7192 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3524,Z7351,(R (R Z87 u68 68) u82 82)⟩,⟨(R u24 Z981 24),(R Z4886 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1887,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1887,Z1887⟩,⟨Z2665,(R Z6867 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z331 79),Z3719,Z7632,(R u79 Z331 79)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5074 u90 90),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6123,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2952 113),Z6990,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z573,Z4000,(R (R Z7726 u44 44) u108 108),Z573⟩,⟨(R Z1390 u95 95),(R Z5274 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4622 u103 103),Z7832,(R u15 Z731 15)⟩,⟨Z1659,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1659,Z1659⟩,⟨(R Z2476 u44 44),(R Z6746 u68 68),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3265 63),(R Z7223 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R Z7465 u116 116),Z159⟩,⟨Z1023,(R Z4911 u76 76),Z1023,Z1023⟩,⟨(R u38 Z1934 38),(R (R Z5832 u103 103) u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2733 113),Z6892,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3767,(R (R Z7655 u44 44) u108 108),(R Z403 u88 88)⟩,⟨Z1259,(R (R Z5142 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2122,(R Z6204 u82 82),Z2122,Z2122⟩,⟨Z2989,Z7018,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4112 u76 76) u120 120),(R Z7751 u116 116),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5336 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2345,Z6624,Z2345,Z2345⟩,⟨Z3197,(R Z7149 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4757 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1759 u102 102),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2522 49),(R Z6766 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3323,(R Z7240 u82 82),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z19 65)⟩,⟨Z887,(R (R Z4818 u90 90) u103 103),Z887,Z887⟩,⟨Z1815,(R (R (R Z5714 u32 32) u96 96) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2545 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3654,Z7581,(R u65 Z238 65)⟩,⟨Z1083,(R (R (R Z4980 u32 32) u76 76) u96 96),Z1083,Z1083⟩,⟨Z2030,(R Z5955 u68 68),Z2030,Z2030⟩,⟨(R Z2801 u120 120),(R (R Z6927 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z469,Z3849,Z7687,Z469⟩,⟨Z1298,(R Z5194 u90 90),Z1298,Z1298⟩,⟨(R Z2159 u44 44),Z6411,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3045 127),(R Z7047 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,(R (R Z4426 u32 32) u96 96),(R (R Z7787 u44 44) u108 108),Z696⟩,⟨(R Z1494 u95 95),Z5378,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u38 Z2366 38),(R (R Z6687 u44 44) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3221,Z7172,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3493,(R Z7288 u82 82),(R u1 Z37 1)⟩,⟨Z963,(R (R Z4855 u32 32) u96 96),Z963,Z963⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5739 u32 32) u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2632 113),(R Z6849 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z290,Z3694,Z7614,Z290⟩,⟨Z1112,(R Z5047 u76 76),Z1112,Z1112⟩,⟨(R u38 Z2046 38),Z6043,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2912,Z6972,Z2912,Z2912⟩⟩,⟨⟨Z512,Z3880,Z7710,Z512⟩,⟨Z1363,(R Z5250 u103 103),Z1363,Z1363⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3101,Z7105,Z3101,Z3101⟩⟩,⟨⟨Z716,(R (R Z4528 u32 32) u96 96),(R Z7815 u116 116),Z716⟩,⟨(R Z1526 u32 32),(R Z5412 u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2399 u102 102),(R (R Z6731 u68 68) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3550,(R (R Z7418 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z985,Z4894,Z985,Z985⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5771 u120 120),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2671,(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3735,(R Z7640 u116 116),Z353⟩,⟨(R u24 Z1194 24),(R Z5102 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2104,Z6143,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z586,(R (R Z4007 u32 32) u96 96),(R Z7730 u116 116),Z586⟩,⟨Z1396,(R Z5291 u103 103),Z1396,Z1396⟩,⟨Z2319,Z6588,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7127,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4640 u103 103) u120 120),(R (R Z7836 u44 44) u108 108),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5561 u90 90) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2494,(R (R Z6751 u68 68) u82 82),Z2494,Z2494⟩,⟨(R u63 Z3270 63),(R Z7227 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z165,Z3596,(R Z7471 u116 116),Z165⟩,⟨Z1048,(R Z4919 u76 76),Z1048,Z1048⟩,⟨(R u38 Z1938 38),(R (R Z5836 u103 103) u120 120),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2744 113),(R Z6898 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R (R Z7662 u44 44) u108 108),(R u1 Z414 1)⟩,⟨Z1277,(R (R Z5146 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2131,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2131,Z2131⟩,⟨Z2997,(R (R Z7027 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z656 79),Z4166,(R (R Z7759 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5344 u103 103),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2350 38),Z6639,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3201,Z7154,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z765 15),Z4767,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),(R (R Z5606 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2527 113),(R (R Z6776 u68 68) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R (R Z7245 u82 82) u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R (R Z7273 u44 44) u82 82) u108 108),(R u65 Z23 65)⟩,⟨Z927,(R (R Z4823 u90 90) u120 120),Z927,Z927⟩,⟨Z1821,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2549 49),(R Z6832 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3670,Z7586,(R u38 Z251 38)⟩,⟨(R u24 Z1087 24),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2034 38),(R Z5995 u68 68),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6938,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z475,Z3860,Z7693,Z475⟩,⟨Z1302,(R Z5200 u103 103),Z1302,Z1302⟩,⟨Z2170,Z6464,Z2170,Z2170⟩,⟨(R u127 Z3056 127),(R Z7051 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,(R Z4458 u120 120),Z7792,Z704⟩,⟨(R Z1499 u95 95),(R Z5390 u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2378,(R Z6713 u68 68),Z2378,Z2378⟩,⟨Z3225,(R Z7180 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R Z7292 u82 82),(R u1 Z41 1)⟩,⟨Z972,(R Z4865 u120 120),Z972,Z972⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R Z5743 u32 32) u96 96),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2636 113),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3701,(R (R Z7618 u44 44) u108 108),(R Z297 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5063,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2050,Z6071,Z2050,Z2050⟩,⟨(R u49 Z2926 49),Z6978,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R Z7715 u116 116),(R u79 Z550 79)⟩,⟨Z1371,(R (R Z5262 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2229,Z6547,Z2229,Z2229⟩,⟨(R Z3120 u108 108),Z7111,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z720,(R (R Z4540 u32 32) u96 96),(R (R Z7823 u44 44) u108 108),Z720⟩,⟨Z1546,(R Z5522 u90 90),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6736 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7201 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R (R Z7439 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z989 24),Z4899,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1926 38),(R Z5786 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2706 49),(R Z6879 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z366,Z3758,Z7644,Z366⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R Z5111 u90 90),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2109,Z6155,Z2109,Z2109⟩,⟨Z2969,(R (R Z7004 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨(R Z590 u44 44),Z4022,(R Z7738 u116 116),(R Z590 u44 44)⟩,⟨Z1403,(R Z5311 u120 120),Z1403,Z1403⟩,⟨Z2328,Z6607,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7133,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4733 u76 76),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5568 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2502 u108 108),(R (R Z6755 u68 68) u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3296 127),(R Z7231 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,(R Z7486 u116 116),(R u1 Z201 1)⟩,⟨Z1057,(R Z4927 u76 76),Z1057,Z1057⟩,⟨(R u38 Z1942 38),Z5849,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2756 38),(R Z6902 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R (R Z7668 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R Z5168 u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨Z3008,Z7032,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4212 u32 32) u96 96),Z7764,(R u79 Z660 79)⟩,⟨Z1470,(R (R (R Z5365 u32 32) u96 96) u103 103),Z1470,Z1470⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,⟨Z3209,(R (R Z7158 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z793 79),Z4780,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1783,(R (R Z5653 u32 32) u96 96),Z1783,Z1783⟩,⟨(R u113 Z2531 113),(R Z6789 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7250 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R Z7277 u82 82),(R u65 Z28 65)⟩,⟨(R u87 Z948 87),Z4837,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1828,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2573 113),(R Z6837 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3680,Z7596,(R u38 Z267 38)⟩,⟨(R u24 Z1091 24),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2038,(R (R (R Z6011 u44 44) u68 68) u108 108),Z2038,Z2038⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6944,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z492,Z3868,Z7698,Z492⟩,⟨Z1306,Z5206,Z1306,Z1306⟩,⟨Z2180,Z6503,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z708,(R Z4482 u103 103),(R Z7800 u116 116),Z708⟩,⟨Z1507,(R Z5395 u103 103),Z1507,Z1507⟩,⟨Z2386,(R Z6721 u68 68),Z2386,Z2386⟩,⟨Z3229,(R Z7186 u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7340 u116 116),(R u1 Z45 1)⟩,⟨(R u24 Z977 24),(R (R Z4880 u103 103) u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1875 38),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2656,(R Z6862 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z309 15),Z3710,(R (R Z7625 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u87 Z1167 87),Z5069,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6084 u44 44) u108 108),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u113 Z2940 113),Z6984,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3987,Z7722,(R u79 Z557 79)⟩,⟨Z1382,(R (R Z5266 u32 32) u96 96),Z1382,Z1382⟩,⟨(R Z2236 u108 108),Z6555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),Z7116,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4544 u32 32) u96 96) u120 120),Z7828,(R u15 Z726 15)⟩,⟨(R Z1550 u96 96),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6740 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7218 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z146,Z3574,(R Z7458 u116 116),Z146⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4904 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1930 38),(R Z5823 u103 103),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2719 49),Z6886,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z383,Z3762,Z7648,Z383⟩,⟨Z1235,(R (R Z5127 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2115,(R Z6191 u82 82),Z2115,Z2115⟩,⟨Z2981,Z7012,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z622 15),Z4044,(R Z7745 u116 116),(R u15 Z622 15)⟩,⟨Z1410,(R (R Z5332 u90 90) u103 103),Z1410,Z1410⟩,⟨Z2339,Z6615,Z2339,Z2339⟩,⟨Z3182,(R (R Z7140 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1752,(R Z5580 u90 90),Z1752,Z1752⟩,⟨(R u49 Z2509 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z7236 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3639,Z7571,(R u1 Z213 1)⟩,⟨Z1074,(R (R Z4944 u76 76) u103 103),Z1074,Z1074⟩,⟨(R u38 Z1946 38),Z5859,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2767 38),(R Z6907 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R (R Z7673 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1290,Z5176,Z1290,Z1290⟩,⟨Z2144,Z6280,Z2144,Z2144⟩,⟨(R Z3015 u90 90),(R Z7038 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z688,(R (R Z4272 u32 32) u96 96),Z7770,Z688⟩,⟨Z1479,(R (R Z5369 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2358,Z6672,Z2358,Z2358⟩,⟨Z3213,(R (R (R Z7164 u44 44) u108 108) u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4788 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R (R Z5661 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u113 Z2536 113),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7254 u82 82) u116 116),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34765 ok34765)
