import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 13154058308) (lf 57349)) (node (lf 6510092321) (lf 819734301314039824) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 95663954444332) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 14765514844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 684626317392527492) (lf 89620398735384) (lf 990893079265935416) (lf 684626317392527492)) (node (lf 11745452199) (lf 783709902341521432) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 963865984212058158) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 127558314950744) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731940489) (lf 810743601377476654) (lf 127550597431384) (lf 9731940489)) (node (lf 7010591510958326464662) (lf 927827290380140572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 13422755904) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 127552744914956) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 13423370360) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 117653515894824) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 1135039055815180400) (lf 7986815079) (lf 7986815079)) (node (lf 3375405) (lf 120952453726228) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3309929) (lf 134153975529546) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 7896134284241535614992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 100063611633708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 103360469073980) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 89620666974236) (lf 909830484191166524) (lf 13624270987)) (node (lf 32439284441139) (lf 109961363849240) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400389) (lf 1135006070465888308) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 93467615510536) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004497941) (lf 98966986227764) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 9297969746852769595420) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297944732) (lf 1135039055815114816) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 7453331359479384997900) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186381) (lf 119859854442586) (lf 103914386186381) (lf 103914386186381)) (node (lf 532543) (lf 100059853537320) (lf 532543) (lf 532543)) (node (lf 66528037642341) (lf 122604674023432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 120957419880486) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 134155988795496) (lf 2617319431)) (node (lf 32438747504683) (lf 900805697581842456) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241787917) (lf 138546787123244) (lf 6241787917) (lf 6241787917)) (node (lf 13724936103172250681444) (lf 1098987168514957382) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 13086752808) (lf 8117477227315245695044) (lf 702640716170477700)) (node (lf 1482805) (lf 927825092565123096) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 109963377115190) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 828737103596027912) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 85769960554524) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 131954818023520) (lf 942181) (lf 942181)) (node (lf 3522827) (lf 9002920912068589207564) (lf 3522827) (lf 3522827))) (node (node (lf 778273) (lf 684626316250775568) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 117653516058664) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 122604942622732) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 101167015591986) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 7231970454783723536440) (lf 22541129293831)) (node (lf 59927477723179) (lf 1080947480969150488) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998051014) (lf 1135024762163740716) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 127550328922192) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 4295327779) (lf 111057922818122) (lf 13892706443)) (node (lf 134153036538034) (lf 85764860084252) (lf 134153036538034) (lf 134153036538034)) (node (lf 51133398278219) (lf 102262634971194) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 9395404812) (lf 1056887) (lf 1056887))) (node (node (lf 101715094462601) (lf 131952334995520) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150619963546) (lf 981870487116922908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 981902372954128470) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 13153894420) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 79172890591248) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 981902372551442472) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 14966784056) (lf 7584211051) (lf 7584211051)) (node (lf 3211601) (lf 12348915768) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 134153572876356) (lf 155655)) (node (lf 88521156264080) (lf 9297996761853464100880) (lf 88521156264080) (lf 88521156264080)) (node (lf 127556839309448) (lf 837768490630152236) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577380161132323242088) (lf 1564780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 900803498022609030) (lf 927831143637172248) (lf 945857084065988664) (lf 900803498022609030)) (node (lf 16040452263) (lf 810731500105793560) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 819754092523339828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 120953527591004) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 109962841055278) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1080949679992438812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 113257751363648) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 765688907835981836) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 113262784675918) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 138546786959400) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 14965997631) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 7248478228) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3408241) (lf 15570108496) (lf 1089541)) (node (lf 1035927981531652258) (lf 963849491537641488) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529803) (lf 927843783054671916) (lf 7315529803) (lf 7315529803)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 837759151358033948) (lf 990895278289190972) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 83569326686232) (lf 100617462112403) (lf 100617462112403)) (node (lf 16376365266) (lf 109963243356212) (lf 16376365266) (lf 16376365266)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 109963377926198) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 819740902141902876) (lf 66524279119897) (lf 66524279119897)) (node (lf 778327) (lf 113263120220238) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 846753703007846412) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682637) (lf 138549404860512) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 1080963973643681832) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 76972189450252) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 97867943788586) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 846767994779959334) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 702645112806801432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315431437) (lf 13422559276) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250566708) (lf 111057050468426) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 85771571798148) (lf 117658683621416) (lf 990899676335702084) (lf 85771571798148)) (node (lf 64324987412501) (lf 963853889584152600) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 963880283634581558) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067049149) (lf 846751503984590856) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7896026202252887867526) (lf 1080966176089964602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 981894680399265820) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1135039060915486832) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 76973062357004) (lf 3440913) (lf 3440913))) (node (node (lf 188431) (lf 702640711002193936) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 8053588008) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 122608700391444) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 11946098738) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 783715955024183312) (lf 8560136028093227171896) (lf 9739988966106397196292)) (node (lf 1351139265865949226) (lf 810731499300421656) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8781650092016033906830) (lf 1135026961187029036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 115455096979538) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 13423108140) (lf 120952453791824) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 109961632088092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1080973874214862906) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 91268860657676) (lf 1007727) (lf 1007727))) (node (node (lf 101165808427158) (lf 138549404860480) (lf 101165808427158) (lf 101165808427158)) (node (lf 35738222026797) (lf 85769960816668) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 1135024762163822678) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 720916) (lf 3473695) (lf 3473695))) (node (node (lf 1826959) (lf 79169132527632) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 1135024762163740712) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960495) (lf 13154115652) (lf 7449960495) (lf 7449960495)) (node (lf 3342675) (lf 111063291478076) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 127556637229126) (lf 1138821)) (node (lf 1368227) (lf 79172890787856) (lf 1368227) (lf 1368227)) (node (lf 50033081278475) (lf 98962489376812) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132188991568) (lf 882796792805621798) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 2885804043) (lf 89620398997528) (lf 9003002001051137835064) (lf 2885804043)) (node (lf 16174669969) (lf 810731503863889944) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 7896044232040197341236) (lf 16309248211) (lf 16309248211)) (node (lf 8255266875) (lf 1099005860212703327) (lf 8255266875) (lf 8255266875))) (node (node (lf 5570256915) (lf 95668451147822) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136309) (lf 900815593455075356) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 117655797940288) (lf 8389402717) (lf 8389402717)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021045) (lf 819754091852234792) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911047) (lf 12818907144) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 97867675353126) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 14093746258) (lf 1409392645)) (node (lf 31338833174537) (lf 1080943082923098128) (lf 31338833174537) (lf 31338833174537)) (node (lf 5033730061) (lf 1135009369000722476) (lf 5033730061) (lf 5033730061)) (node (lf 16846315699) (lf 1044957722250641476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 963877533110681628) (lf 1044938474623008828) (lf 1946296333)) (node (lf 102816619585683) (lf 927851484602286104) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 8855401024664405458996) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 120955406614536) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 100066497658934) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 8855274910680699322396) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 117661166731350) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 8117450174931155845132) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084556) (lf 684626311150501904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601592) (lf 109963645501480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131957033582820) (lf 122604942393356) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 846770193803214890) (lf 13355786375)) (node (lf 129204361715851) (lf 819738698689347608) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 963883575726948396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 1044957722653294666) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 131952334995496) (lf 990899676335767620) (lf 5301723147)) (node (lf 64325524299797) (lf 981868288093667352) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348761) (lf 8855401025763917086774) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664395965) (lf 8117477194329896861704) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 48929945329673) (lf 113260637044800) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399583387) (lf 1135017067730141212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 963883578008715342) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 76973062422540) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 9297861653864642740240) (lf 1319063) (lf 1319063)) (node (lf 1026930679425286276) (lf 119860189937704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930667) (lf 127558314950676) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293511) (lf 103366441533496) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740061028098951421956) (lf 89620398538776) (lf 882806689282687032) (lf 9740061028098951421956)) (node (lf 1433647) (lf 109961363685400) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 131949449314348) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926621122649) (lf 1044950569250971730) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10035172900632860393480) (lf 117660831105068) (lf 1044956066809086032) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1080949679992406044) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 981886981401952314) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 103363488743436) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 117661166649379) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1134992876326813724) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 1080983764853325914) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 846777889042399252) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 79171280011280) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 131948912312360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 14966931530) (lf 16175194343) (lf 16175194343)) (node (lf 3178841) (lf 120958896275516) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 13556711498) (lf 1138823)) (node (lf 30239724216359) (lf 109960827240464) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 100059853537324) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 882806688410271800) (lf 1990771) (lf 1990771))) (node (node (lf 10403029131) (lf 89620399194136) (lf 882808886426894396) (lf 10403029131)) (node (lf 16107552912) (lf 837753097870065688) (lf 16107552912) (lf 16107552912)) (node (lf 133605361344659) (lf 109963242897460) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 9126969352) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013756563) (lf 109964250480692) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 7896017197248293535772) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 131948912312384) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 8560117989505461846028) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 117660831383638) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198964) (lf 981883680853491752) (lf 138551150198964) (lf 138551150198964)) (node (lf 15503777959) (lf 909801897895477256) (lf 15503777959) (lf 15503777959)) (node (lf 3326259) (lf 108862791794726) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3309941) (lf 16375513176) (lf 13221601413)) (node (lf 1333122668064743462) (lf 702645107706527768) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 6241787973) (lf 119852807749676) (lf 6241787973) (lf 6241787973)) (node (lf 68727597867123) (lf 945864779774967878) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 80999653353768227677749252) (lf 102265520603176) (lf 1044938474891575356) (lf 80999653353768227677749252)) (node (lf 8929061901273753084066) (lf 1080973871933161496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151126) (lf 98964100350004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419804) (lf 7453250292487068925960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893319) (lf 107214866481210) (lf 10268893319) (lf 10268893319)) (node (lf 101717040857240) (lf 963856087936139292) (lf 101717040857240) (lf 101717040857240)) (node (lf 106389051217826615441096736) (lf 119860189986906) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3211529) (lf 909804095912099852) (lf 3211529) (lf 3211529))) (node (node (lf 990895282853224588) (lf 900803498021683216) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 565315) (lf 102262634922024) (lf 565315) (lf 565315)) (node (lf 131957033566408) (lf 1004423672578670604) (lf 131957033566408) (lf 131957033566408)) (node (lf 3473729) (lf 120957688315946) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 828760195219259442) (lf 13355901063)) (node (lf 1053937981793255562) (lf 927825091356852248) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929432590) (lf 1135020364117164076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513980596) (lf 1099000918181838922) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956871) (lf 95668450738220) (lf 1098986069003436100) (lf 9731956871)) (node (lf 134702859460787) (lf 83570937561112) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549291054346977304) (lf 109963645550650) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1153060609606779068) (lf 74774039101448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 84628054252200188107210772) (lf 119857706909760) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 113257751511118) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 11408850964) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 109960826781712) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 138551887888424) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194605) (lf 12819152934) (lf 7584194605) (lf 7584194605)) (node (lf 3408207) (lf 12348686392) (lf 3408207) (lf 3408207)))) (node (node (node (lf 84122371432581) (lf 783715955561054232) (lf 909828285704781880) (lf 84122371432581)) (node (lf 11142328850567594852390) (lf 83569326522392) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510223377) (lf 109962840244270) (lf 6510223377) (lf 6510223377)) (node (lf 70926621024345) (lf 1099000918718709842) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10035389081661512712200) (lf 131952334995500) (lf 1099005860212703312) (lf 10035389081661512712200)) (node (lf 100617327796375) (lf 819740897712635932) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 113263120072768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 9395896332) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 13423108192) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 102258474057768) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1135026961187274842) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 103359462211604) (lf 3244331) (lf 3244331))) (node (node (lf 4362346521) (lf 810727102059282448) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 1135039055815114792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 14093639762) (lf 16040943791) (lf 16040943791)) (node (lf 3342681) (lf 108864805060676) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 120959433146436) (lf 90117)) (node (lf 10805813401) (lf 819734305072136208) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 95665565057068) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 14764728412) (lf 1974385) (lf 1974385))) (node (node (lf 7379382255801213173892) (lf 107212584779800) (lf 1044936275599687736) (lf 7379382255801213173892)) (node (lf 11745452175) (lf 7895990173451506008088) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 963865985822670894) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445145505848) (lf 14966161496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 1098999263142969436) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 963856087935975452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 138551887888448) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 9396125708) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 138551888207996) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 6442811432) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 1826879) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 7248412692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3211631) (lf 14093533264) (lf 1335435)) (node (lf 100617059360903) (lf 927820694518611984) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1135007169977434156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 990895278490615868) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 85766403588124) (lf 909830484728037436) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 927825091357048856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 963880283500363828) (lf 16443482309) (lf 16443482309)) (node (lf 16846250171) (lf 101164197019656) (lf 16846250171) (lf 16846250171))) (node (node (lf 29138736029701) (lf 107214464286772) (lf 29138736029701) (lf 29138736029701)) (node (lf 66524816023605) (lf 819740898383806492) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 138546787582016) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 846753701128798220) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572230797) (lf 131952334995552) (lf 121506572230797) (lf 121506572230797)) (node (lf 516155) (lf 109963377033256) (lf 516155) (lf 516155)) (node (lf 66527500738601) (lf 1044909887320743944) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506487) (lf 127554489745446) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 16375513196) (lf 4764803079)) (node (lf 58827026571307) (lf 7895909108658213191704) (lf 58827026571307) (lf 58827026571307)) (node (lf 7315529741) (lf 113263120072748) (lf 7315529741) (lf 7315529741)) (node (lf 13724936103172250681396) (lf 1099000917913403462) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 79174300680324) (lf 13423108136) (lf 8560199085085080240196) (lf 79174300680324)) (node (lf 31339638579221) (lf 8855364980474223640600) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 100062001102902) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792886373586534460) (lf 828737105475076104) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 963877535123947578) (lf 12282159239) (lf 12282159239)) (node (lf 33539064422427) (lf 1134992876326354972) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 13422755936) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 76971720179724) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 702640709391581200) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 119852807749672) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 103366038880306) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 846777890384609336) (lf 22541666164743)) (node (lf 59926403964941) (lf 83570937102360) (lf 59926403964941) (lf 59926403964941)) (node (lf 999912930287337614) (lf 119853210615852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 127558314950736) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 10939269164) (lf 111057922883658) (lf 11745222791)) (node (lf 134153036562613) (lf 810733698323644444) (lf 134153036562613) (lf 134153036562613)) (node (lf 104575551798932480008470554) (lf 1135009369000771642) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 828739301008375820) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349897) (lf 131954482479168) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 981870488727535644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1597603) (lf 981902374564741206) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 13288128532) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 1134986279256391696) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 117654187327528) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 12819333180) (lf 7584211047) (lf 7584211047)) (node (lf 3162451) (lf 134152767569976) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 111063962566726) (lf 286739)) (node (lf 319523) (lf 109960826978320) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 98960341893164) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 884831) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 900803498022609028) (lf 963859940656201752) (lf 101162318233656) (lf 900803498022609028)) (node (lf 16040452239) (lf 900818891721572376) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 819754094670823476) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 122610311331932) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 927837191689322542) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 85769960390684) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1135020364117164096) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 801717706734059532) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 95661806960680) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 12818677855) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 120953527566356) (lf 3408175) (lf 3408175)))) (node (node (node (lf 872488965) (lf 3441009) (lf 884816) (lf 872488965)) (node (lf 1035923583015338118) (lf 8855401004873196158992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432397) (lf 102261024309292) (lf 5436432397) (lf 5436432397)) (node (lf 16577880275) (lf 107758515585092) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 89620667170844) (lf 1044938474622943292) (lf 1155085)) (node (lf 133602945179827) (lf 1080947480969347096) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376283332) (lf 927840485727911988) (lf 16376283332) (lf 16376283332)) (node (lf 68727732084845) (lf 111059801817096) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931262867980292) (lf 927841589735833654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953443865) (lf 837755296893321244) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 1080977173689270350) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 121508719763613) (lf 1135039058432458864) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 100063611633704) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 9396019212) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 101166478721066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 846767995316830246) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 9297861658262689251352) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315628045) (lf 131954818023468) (lf 7315628045) (lf 7315628045)) (node (lf 16980549875) (lf 122609103208522) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 117660831105064) (lf 1044942872669454404) (lf 1171471)) (node (lf 33538930286613) (lf 8855401009271242670104) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553853078) (lf 109963377377334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719069) (lf 882780299124572168) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 102265521111098) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 109961632546844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 138551887888504) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1098955282677628940) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 900805697044971536) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 138546787123240) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 115455096930324) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 127555295051826) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 107212047908880) (lf 9002857885863061717048) (lf 9740061023700435124228)) (node (lf 1351139264859291660) (lf 819738698689380376) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6510223439) (lf 131948912312364) (lf 6510223439) (lf 6510223439)) (node (lf 16577650871) (lf 122609640079442) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 13423370284) (lf 127550328864848) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 963856087935942684) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139091) (lf 1135017069743407162) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711))) (node (node (lf 101165338640520) (lf 138551552344128) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 1134992876326617116) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1080981566367072342) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 15570108436) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 109960826814480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 119853210615848) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 14966882372) (lf 7449731119) (lf 7449731119)) (node (lf 3359063) (lf 12617121852) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 13288439878) (lf 1204357)) (node (lf 1400995) (lf 1134986279256588304) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1080962874132037676) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 1044926379995160614) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 83569326710808) (lf 1044936275868319800) (lf 5033517067)) (node (lf 1425552) (lf 819738699360550936) (lf 1425552) (lf 1425552)) (node (lf 14698569875) (lf 837768493180338228) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 134148204101727) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558569) (lf 783712103512260636) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1135024762163740736) (lf 6510321693) (lf 6510321693)) (node (lf 8658067553) (lf 828739302619283468) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 117658683703382) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 98960341893160) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 14966390792) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 101166210285606) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 14764703832) (lf 4630683653)) (node (lf 57728185999399) (lf 79172891050000) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628107) (lf 13422297132) (lf 7315628107) (lf 7315628107)) (node (lf 16309182643) (lf 107759388057668) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020038157) (lf 1134996726765027356) (lf 103361341489212) (lf 3020038157)) (node (lf 133603213631667) (lf 963880281621315608) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 963869284357554228) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366077) (lf 127552476479496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 100066497855542) (lf 5838675991) (lf 5838675991)) (node (lf 101717107974297) (lf 837755300651417628) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555800657) (lf 1080981571735781462) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326211) (lf 8560172032700990390284) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224602) (lf 6641512492847125954576) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 963872580610506792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1080992019110461640) (lf 1004418175020449804) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 111062083518506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 93465736773674) (lf 11208351879)) (node (lf 129205167022219) (lf 837753097467265048) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028331806791) (lf 113256140750892) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461493) (lf 111057922941002) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301723143) (lf 10939727912) (lf 107759388000324) (lf 5301723143)) (node (lf 11363716799950966136882) (lf 981868289704280088) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882073) (lf 981884780768084022) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975708) (lf 909801898767892488) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48932092846101) (lf 113262784528448) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393259) (lf 927827291588378652) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 981897974907617358) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 990868891083964428) (lf 3195157) (lf 3195157))) (node (node (lf 1319055) (lf 79167790317584) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 13422559272) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 7248535572) (lf 7315742765) (lf 7315742765)) (node (lf 3342663) (lf 107764488110136) (lf 3342663) (lf 3342663)))) (node (node (node (lf 84122371432583) (lf 107212584583192) (lf 891813887195267128) (lf 84122371432583)) (node (lf 25841409253391) (lf 927825091356885016) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1135039055815114796) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306077785) (lf 1044957723190165586) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389073414974177288) (lf 119857706909740) (lf 120953527566416) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 85769960357916) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 1135009369001033786) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 107761535320076) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 117661167280214) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 95660598984744) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 119854821277786) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 990893079265738772) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 1080943082922672144) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 8053850152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 1564752) (lf 16175194319) (lf 16175194319)) (node (lf 3211609) (lf 127555966140476) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 120959835799626) (lf 1204359)) (node (lf 56628540203047) (lf 1080973871396290576) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 109963377033260) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7986913395) (lf 101161445752888) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476770955) (lf 107212585238552) (lf 882808886963765308) (lf 11476770955)) (node (lf 16107552912) (lf 837753100017549336) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 963869282075672628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980598971) (lf 74772159561736) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 927840490224205876) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 8043591149838238384156) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 8053850176) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 828739304498331660) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 1135024764781297750) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429913244) (lf 98962489376808) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9076870068535266164902) (lf 1004413776705437704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 111061815083046) (lf 3375413) (lf 3375413)))) (node (node (node (lf 107761535877253) (lf 3252619) (lf 127558113624156) (lf 107761535877253)) (node (lf 1333122667058085896) (lf 6715317487938654404632) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7315529797) (lf 6442975276) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867109) (lf 108858027212870) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321394720907) (lf 4295295011) (lf 9003056046445689634876) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 109961364307992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 1080962874669400116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419772) (lf 8117333079141820743688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282175639) (lf 109963646361658) (lf 12282175639) (lf 12282175639)) (node (lf 12416630936) (lf 981870486714056732) (lf 12416630936) (lf 12416630936)) (node (lf 106390194929471084095537184) (lf 1080983770759037018) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260681) (lf 909804096448970764) (lf 3260681) (lf 3260681))) (node (node (lf 270363) (lf 7600743184681767469072) (lf 270363) (lf 270363)) (node (lf 581699) (lf 1135009369000722472) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1044957718492545036) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 127554758180906) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 7748515314347014651954) (lf 13356032135)) (node (lf 1053944578863022218) (lf 963853888912687128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 117654187327532) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 122609640030288) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 98966985670700) (lf 111056580640842) (lf 11745239183)) (node (lf 134702859493557) (lf 1134990677303361560) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549304248486510616) (lf 927843783054721082) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1139548161054572732) (lf 8117513223126915891208) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 84628054252196339615170568) (lf 119859854393408) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 963856088607408156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1135020364117311566) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 11945787412) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 927820693310341136) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 113256140750888) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 14966636582) (lf 7315693613) (lf 7315693613)) (node (lf 3457359) (lf 12348751928) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110510650499205) (lf 810737553325326360) (lf 8560199078488010473528) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 1080947480969183256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 95663954591790) (lf 7583965201) (lf 7583965201)) (node (lf 66527500640313) (lf 120952655151192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 10939727916) (lf 134148204101712) (lf 9731956877)) (node (lf 135801968418983) (lf 837755296490553372) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 119860189937728) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 115458116829196) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 13423370336) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 4295327784) (lf 35738221977645) (lf 35738221977645)) (node (lf 134155989721284) (lf 131949449314400) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260715) (lf 103359999082516) (lf 3260715) (lf 3260715))) (node (node (lf 6509830169) (lf 900818891184701456) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 138546787581992) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 14966997074) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 111063828348996) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 127556503011396) (lf 155653)) (node (lf 10805813393) (lf 837748699823554576) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 1135002771930857516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856946281) (lf 14967079004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900799099506311300) (lf 109961363611672) (lf 101162318168120) (lf 900799099506311300)) (node (lf 16040452267) (lf 783709904489005080) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 981880382721572910) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955257345633878072) (lf 134148203995224) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10805715081) (lf 95668450885678) (lf 1099005860212736104) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 981870486713892892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 113256140750912) (lf 6510321755) (lf 6510321755)) (node (lf 2023615) (lf 134149814779916) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 981897979403911246) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 131948911886376) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 107764958093380) (lf 7047274535) (lf 7047274535)) (node (lf 3457325) (lf 120952453791764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3285391) (lf 720976) (lf 1597579)) (node (lf 127005875364007) (lf 8855364976076177129488) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 102258876825644) (lf 5436432453) (lf 5436432453)) (node (lf 16846332147) (lf 103361341546556) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 89620667007004) (lf 909830486070214716) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 963853888912883736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259268) (lf 109963243159604) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846119099) (lf 103363220307976) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 837769597188259894) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339638497305) (lf 900819991501651996) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 963883583377424462) (lf 794719) (lf 794719)) (node (lf 17249042672) (lf 846753701665669132) (lf 17249042672) (lf 17249042672))) (node (node (lf 121508719730843) (lf 10939727968) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 963870381587218472) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 1044957718224109576) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 11140956198) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 828753596807315494) (lf 4764852231)) (node (lf 90067113590792198824411146) (lf 8043483061248158040088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315628101) (lf 117661166649388) (lf 7315628101) (lf 7315628101)) (node (lf 13724918087124272316468) (lf 122609103142986) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 85771571798154) (lf 13423370280) (lf 909834884116725828) (lf 85771571798154)) (node (lf 33538661834773) (lf 927825094175735832) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 100063611715638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067245789) (lf 7231970428395444469768) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 981886984287633466) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 927851484870721564) (lf 67623924949035) (lf 67623924949035)) (node (lf 942115) (lf 138551887888480) (lf 942115) (lf 942115)) (node (lf 3375377) (lf 990868890010124300) (lf 3375377) (lf 3375377))) (node (node (lf 221199) (lf 702640709660016656) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 6442975272) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1826836) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 111062620389426) (lf 3260741) (lf 3260741)))) (node (node (node (lf 22541666164741) (lf 89619861667856) (lf 846777890921480248) (lf 22541666164741)) (node (lf 59927477723149) (lf 1134990677302902808) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1080983764853276716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 14966161488) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 4496818220) (lf 990902975944425546) (lf 13892706439)) (node (lf 1499191) (lf 837755296490520604) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 981894682412531770) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 76971182817292) (lf 1056863) (lf 1056863))) (node (node (lf 828750302635278472) (lf 10939727936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1080981565830070358) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 13556596756) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 810727101253910544) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 1080981565829988392) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 14966816828) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 107764756545596) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 13288210502) (lf 77978150488493595035746308)) (node (lf 352291) (lf 927820693310537744) (lf 352291) (lf 352291)) (node (lf 6107553867) (lf 109963242799148) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242064) (lf 1826924) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1138699) (lf 963877532842246168) (lf 8560280143281303289912) (lf 1138699)) (node (lf 131403384971407) (lf 7896017195049270280216) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 819754096281436212) (lf 16309215443) (lf 16309215443)) (node (lf 8255332443) (lf 1098999263142862940) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570207763) (lf 963865988708352046) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1134992876326191132) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 117654187327552) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 6936804511016068513804) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 113260637388878) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 109962840096808) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 630578720997998600) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 127550597431316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 16375513168) (lf 1409359877)) (node (lf 1035927981061849222) (lf 963849493148254224) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241738821) (lf 1080966172666970156) (lf 6241738821) (lf 6241738821)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 107212853215260) (lf 103361341423676) (lf 15944059559947)) (node (lf 133603213615283) (lf 83570937298968) (lf 133603213615283) (lf 133603213615283)) (node (lf 16376365252) (lf 927840487338524724) (lf 16376365252) (lf 16376365252)) (node (lf 68727732084797) (lf 9127460872) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182836931263069331460) (lf 963870386754863158) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023593) (lf 900822190524940316) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 113263120416846) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 882782498147827724) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730829) (lf 138549404860536) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 1135007169977434152) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 14966423564) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473723) (lf 103365502009386) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 846767996659007526) (lf 10134560903)) (node (lf 102816082649227) (lf 83565836828696) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285802479628) (lf 13422755884) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104664576181) (lf 1004423676739420234) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 119857706909736) (lf 107759387934788) (lf 3154255887)) (node (lf 64325524332597) (lf 963853891194765336) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 109963377573942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 882780301003620360) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48930482233365) (lf 1135009371618508858) (lf 48930482233365) (lf 48930482233365)) (node (lf 103916399648923) (lf 1080973872201596956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 963883576398102606) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 990868890010189836) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614215221262) (lf 702640713149677584) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369576645) (lf 113263120072744) (lf 15369576645) (lf 15369576645)) (node (lf 15772246187) (lf 6376062996) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 11946262578) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 927831143100301328) (lf 882806687403638840) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 837753097467297816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7583965263) (lf 8053850156) (lf 7583965263) (lf 7583965263)) (node (lf 1112522164304265398) (lf 990907373118521426) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361898509) (lf 113260637044780) (lf 7248478288) (lf 44531361898509)) (node (lf 101717107957927) (lf 981870486713860124) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 927843784262795322) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 97865930522636) (lf 974959) (lf 974959))) (node (node (lf 828750302635278472) (lf 113263120769102) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723839311931) (lf 1080949680529866780) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 9298239994716249522262) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 884756) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 927820693310373904) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 119854821228584) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110620845065368920025317422) (lf 14966898758) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424599) (lf 115461338054716) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 13556645962) (lf 1335429)) (node (lf 1466531) (lf 927851484065415184) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 98964099989548) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 91266713640998) (lf 17248952553) (lf 17248952553))) (node (node (lf 80396297311661228071944203) (lf 107212585041944) (lf 1098979471933669432) (lf 80396297311661228071944203)) (node (lf 1966254) (lf 819738701508034584) (lf 1966254) (lf 1966254)) (node (lf 16309182611) (lf 837768494790950964) (lf 16309182611) (lf 16309182611)) (node (lf 16980599027) (lf 134155384815724) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 6862999529118679597084) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057693) (lf 119853210615872) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 828739303156154380) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 117660831187030) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905971869) (lf 109963242799144) (lf 139100905971869) (lf 139100905971869)) (node (lf 16577781959) (lf 882780300131205128) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 103365233573926) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 15570108504) (lf 9463472261)) (node (lf 57727112241161) (lf 1134986279256850448) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738765) (lf 113254932676652) (lf 6241738765) (lf 6241738765)) (node (lf 9224480056519836713138) (lf 1098986069003329604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020005381) (lf 10939105320) (lf 1098981670956761148) (lf 3020005381)) (node (lf 133603213598867) (lf 981894680130830360) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 981883681256456244) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329235005) (lf 9127690248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 101717040857240) (lf 9297996768450533867548) (lf 101717040857240) (lf 101717040857240)) (node (lf 70925010280529) (lf 117661166927958) (lf 70925010280529) (lf 70925010280529)) (node (lf 3350935) (lf 882782500026875916) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 6715299469142098378768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705601568) (lf 102261024309288) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 128108541542600) (lf 76972190007308) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408193) (lf 11409162282) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 1044928579018358826) (lf 13355835527)) (node (lf 837765199679471754) (lf 83567179005976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100948774286038799349235726) (lf 1080977167783411756) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980549813) (lf 122609103372362) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301985295) (lf 13087211560) (lf 990899677409542212) (lf 5301985295)) (node (lf 103916265447603) (lf 9298140881439586730008) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769369) (lf 100063611977782) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153060609606975676) (lf 74772696924168) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48932092846089) (lf 117658683621440) (lf 48932092846089) (lf 48932092846089)) (node (lf 102816351084699) (lf 8855364982673246896156) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 8855419053356566134862) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1044912086612508684) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 819734300642836496) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 131954818023464) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389533805) (lf 14966161428) (lf 8389533805) (lf 8389533805)) (node (lf 3391821) (lf 108863999754296) (lf 3391821) (lf 3391821)))) (node (node (node (lf 110510650499207) (lf 89620398571544) (lf 891813888537444408) (lf 110510650499207)) (node (lf 61026049810471) (lf 963853888912719896) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434513) (lf 138546787581996) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077753) (lf 115455969452114) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728588) (lf 10939531308) (lf 1098999263142838352) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 1134992876326158364) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 9298239979323086733370) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 108861046964236) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 117661167542358) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 98959536521256) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 1135026961187078234) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 101162317971476) (lf 3424553) (lf 3424553))) (node (node (lf 6509830173) (lf 79172890624016) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 138546787385384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 778320) (lf 16175194287) (lf 16175194287)) (node (lf 3277145) (lf 12617351228) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 127556905664586) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 109960827437072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 100062001020972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 101162318291000) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 1134996726496591896) (lf 8560172059089269456956) (lf 13624254603)) (node (lf 1966224) (lf 837753101628162072) (lf 1966224) (lf 1966224)) (node (lf 14832787653) (lf 98962489475124) (lf 14832787653) (lf 14832787653)) (node (lf 16846315739) (lf 74774038609928) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161436819) (lf 963877534721294388) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 810733701276532764) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 138546787385408) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 9002839847275296391180) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 1135024766928781398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 1080962874132037672) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908841) (lf 945830694914506760) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 11140726822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3375481) (lf 14764834908) (lf 1105927)) (node (lf 1333122668064743432) (lf 6862891440528599253016) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5436383245) (lf 131948912050220) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867061) (lf 1044943972181205062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720901) (lf 10939269160) (lf 909834882237677636) (lf 86321394720901)) (node (lf 8929061900174174208146) (lf 1135017067461705752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038389123694614) (lf 1135006070466347060) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672658288700) (lf 8117369107938839773192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429659287) (lf 109964250529850) (lf 14429659287) (lf 14429659287)) (node (lf 12416614552) (lf 85768349941788) (lf 12416614552) (lf 12416614552)) (node (lf 106390194929471084095471648) (lf 119860190183514) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 7895891089861657165840) (lf 270359) (lf 270359)) (node (lf 614467) (lf 13422297128) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 105012756578316) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 11409391658) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 97863783284786) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 981868287690604568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1080981565829988396) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 14965997648) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 100066497314860) (lf 990902974870585418) (lf 13892722831)) (node (lf 103366442524850) (lf 1080947481506611224) (lf 103366442524850) (lf 103366442524850)) (node (lf 1549304248956297240) (lf 102261024358458) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1153060609204125884) (lf 74774039166984) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 84628054252200188107210760) (lf 10939531328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 8855401011470265925660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 1080977168320561230) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 12348489748) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 963849490866176016) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1080977167783411752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389500973) (lf 14966734898) (lf 8389500973) (lf 8389500973)) (node (lf 3490127) (lf 120958627840056) (lf 3490127) (lf 3490127)))) (node (node (node (lf 110511187370117) (lf 819744752580083736) (lf 909828287046959160) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 83570937135128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 963880283097710638) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643749955258445950943288) (lf 122610311200856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731956873) (lf 13087211564) (lf 1044956066809086040) (lf 9731956873)) (node (lf 135801968418967) (lf 85766202294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 13422559296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 9395961868) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 131954818441328) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 13422133288) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 1135039055815114848) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 107759387836436) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 810727104206766096) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 95661806960684) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 1564760) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 13153992772) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 13154222148) (lf 286725)) (node (lf 10805780625) (lf 837748701971038224) (lf 10805780625) (lf 10805780625)) (node (lf 127556839325832) (lf 819754091852234796) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722695761) (lf 15570821224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 900803497552822404) (lf 109964250251288) (lf 1098979471933440056) (lf 900803497552822404)) (node (lf 11745419407) (lf 783709906099617816) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 95665565466670) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056315) (lf 1044957723861254236) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 107214061174830) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 85768349777948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 1080977167783411776) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 6936741460621285212172) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 113260637192270) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 8053424168) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 122609640030271) (lf 6912794663) (lf 6912794663)) (node (lf 3522861) (lf 127550328864788) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 14764703824) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 927820696129224720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241787979) (lf 109963645501484) (lf 6241787979) (lf 6241787979)) (node (lf 16443662547) (lf 909834883244310596) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 103359999246396) (lf 13624500363)) (node (lf 102816619602099) (lf 981868287690801176) (lf 102816619602099) (lf 102816619602099)) (node (lf 14765670596) (lf 1080973873812209716) (lf 14765670596) (lf 14765670596)) (node (lf 9298289549712696230074) (lf 107761266884616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331474) (lf 100066497396790) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119913) (lf 819740900531290140) (lf 66524279119913) (lf 66524279119913)) (node (lf 778331) (lf 981897981886939214) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 8117414146134136815628) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 13087211616) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 100062001020968) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 1098953083654496264) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 134151559610406) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 7231970444888118886438) (lf 4764917767)) (node (lf 90068884532267570048622626) (lf 702645111196188696) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241689613) (lf 119860189937708) (lf 6241689613) (lf 6241689613)) (node (lf 13724936101522781798452) (lf 1004418179181199434) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85771370446980) (lf 113260637044776) (lf 107758045757508) (lf 85771370446980)) (node (lf 64325524299827) (lf 8043744270026546003992) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 1135007169977516086) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 8117414143935113560072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 102265520914490) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 963880281889751068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 131954818089072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 1044912086343876620) (lf 3408145) (lf 3408145))) (node (node (lf 778267) (lf 6862891436130552741904) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 131948912050216) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 107758515421204) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 11946033202) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 89619861700624) (lf 8117414170323392626744) (lf 22541666230281)) (node (lf 1351112876580225036) (lf 783709901133545496) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998018190) (lf 119854821228588) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 134155384815696) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 13086752812) (lf 1044946171472969802) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 85766202261532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 109963645812794) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 76971719688204) (lf 1007735) (lf 1007735))) (node (node (lf 87971199107208) (lf 13087211584) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026805) (lf 1080949679992864796) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 117655798022230) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 655380) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 837748699420786704) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 117655797940264) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 13154902084) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 108864268189756) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 13288276038) (lf 1106053)) (node (lf 417827) (lf 79171280175120) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 963869282075574316) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323209296) (lf 16376389748) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2885787659) (lf 83569326448664) (lf 990893080339775544) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 810731502253277208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 837768491032854580) (lf 14430134419) (lf 14430134419)) (node (lf 8255332411) (lf 127558314983528) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570224147) (lf 981880387217866798) (lf 5570224147) (lf 5570224147)) (node (lf 31339772813353) (lf 783712101364776988) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 1080981565829988416) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 7231952416195958210572) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025429) (lf 1135020366734786638) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665309) (lf 95663954444328) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638257831) (lf 122604673466376) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 93469628776486) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 14093582418) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 981863890047156240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 102262634922028) (lf 7315480645) (lf 7315480645)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 927831143905607708) (lf 990895278289256508) (lf 24740957921293)) (node (lf 133602810945683) (lf 1134990677303099416) (lf 133602810945683) (lf 133602810945683)) (node (lf 1761367) (lf 963869282746941492) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 9127526408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237015) (lf 981884785264377910) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 837755299040804892) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 981902379933450326) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 882782498684698636) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413228684) (lf 684626310882066448) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806208975238779568160) (lf 102258876825640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 132506789388489) (lf 882782499154460684) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 107763548586026) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 7231952432688632627242) (lf 11208302727)) (node (lf 129205167055019) (lf 810731499300388888) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249124504285802430476) (lf 138551887888428) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16443662517) (lf 1044946171204460618) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 10939531304) (lf 1098986069003206724) (lf 5301739535)) (node (lf 64325255864341) (lf 9298122867041077215256) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769431) (lf 927841585239539766) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 909801896888844296) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31337759285257) (lf 13423108160) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 109961632743452) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 8855401038958056620110) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 1044912086343942156) (lf 3522833) (lf 3522833))) (node (node (lf 1319067) (lf 702640714760290320) (lf 1319067) (lf 1319067)) (node (lf 13490495621) (lf 117661166649384) (lf 13490495621) (lf 13490495621)) (node (lf 1126030764498567338) (lf 127550328922132) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260743) (lf 134152364916786) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061028098951421958) (lf 89619862126608) (lf 8117450199120411656248) (lf 9740061028098951421958)) (node (lf 1351139265865949196) (lf 83567179038744) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 5436465169) (lf 138546787385388) (lf 5436465169) (lf 5436465169)) (node (lf 66528440295513) (lf 1004423677276291154) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361882121) (lf 117658683621420) (lf 134148203937872) (lf 44531361882121)) (node (lf 101717107957911) (lf 85768349745180) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 9298086856935755857978) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138689183988937637950) (lf 101164465455116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101165808427144) (lf 113263121031246) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064504365) (lf 9298239962830412316700) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852630117) (lf 1135024762164019286) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 16375513108) (lf 3162407) (lf 3162407))) (node (node (lf 2214830105) (lf 963849490866208784) (lf 2214830105) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1135026961187029032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 13556768842) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 12617187388) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 115462277578826) (lf 1597573)) (node (lf 1368103) (lf 981894679593959440) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 1135006070465789996) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663541480) (lf 1004418177570586674) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9597722763) (lf 83570937061400) (lf 7453367414664683094076) (lf 9597722763)) (node (lf 16107552912) (lf 819738703118647320) (lf 16107552912) (lf 16107552912)) (node (lf 133605361377491) (lf 9297996781644673400884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599019) (lf 76974940848136) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161207443) (lf 98966985769012) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 810733699129049116) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 119854821228608) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 8117396131735627300876) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 117658683899990) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916332548252) (lf 963869282075574312) (lf 103916332548252) (lf 103916332548252)) (node (lf 16577781927) (lf 1004410478170505224) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 107763280150566) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 884824) (lf 13221568645)) (node (lf 57728185999369) (lf 702645107438092312) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315480589) (lf 117653516058668) (lf 7315480589) (lf 7315480589)) (node (lf 2007157) (lf 122608834707526) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 100066497314856) (lf 990895279363031100) (lf 3020136461)) (node (lf 6863008549520194945170) (lf 109961364111384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103366625961301253300994070) (lf 981883682867068980) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68726792364093) (lf 6789149491433807593480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893331) (lf 102265520652346) (lf 10268893331) (lf 10268893331)) (node (lf 12416630964) (lf 109961632284700) (lf 12416630964) (lf 12416630964)) (node (lf 106390194929471084095537232) (lf 1135024767264325718) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178761) (lf 9002893890470824935436) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873420) (lf 684626312492679184) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705568800) (lf 1080966172666970152) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582792) (lf 122604942458892) (lf 131957033582792) (lf 131957033582792)) (node (lf 3440961) (lf 11409227818) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 6936804531906789441586) (lf 11208417415)) (node (lf 1053944579064422562) (lf 109961363652632) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929465358) (lf 113257751363628) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547829) (lf 1098989367538212938) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956875) (lf 138549404860456) (lf 1044942872938086468) (lf 9731956875)) (node (lf 134702591025331) (lf 1080947480969609240) (lf 134702591025331) (lf 134702591025331)) (node (lf 1549304248956297302) (lf 1080963974181027894) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445872513900345000124) (lf 990866690986868744) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84626873552489231146975240) (lf 117660831105088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 927827293198991388) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1080977167783559246) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1098955282677858316) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 79169132494864) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 13422755880) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930605) (lf 134148203995156) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359055) (lf 111063023042616) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110511187370119) (lf 107212584615960) (lf 909828285167910968) (lf 110511187370119)) (node (lf 61026049777679) (lf 981868287690637336) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 810743598491795502) (lf 7584096337) (lf 7584096337)) (node (lf 66528305946681) (lf 1098993765584724050) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512728584) (lf 13087014956) (lf 127550597431376) (lf 10035389081661512728584)) (node (lf 135802102669463) (lf 810733698323677212) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407790235) (lf 1135009369001230394) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 111060070252556) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 119860190797914) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 100059182366760) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 1080983765390327898) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 882808885621522452) (lf 3162411) (lf 3162411))) (node (node (lf 2214797329) (lf 1134986279256424464) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 131949449314344) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 1826896) (lf 16040943823) (lf 16040943823)) (node (lf 3293529) (lf 134153036005436) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 13556875338) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1135017066924834832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 1080963973643681836) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 122608163618876) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 85764591607836) (lf 882808888305942588) (lf 11476787339)) (node (lf 1466419) (lf 9297996766251510611992) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 98964100087860) (lf 16443482323) (lf 16443482323)) (node (lf 16846315707) (lf 91268592222216) (lf 16846315707) (lf 16846315707))) (node (node (lf 945853788618670227) (lf 98966986031156) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737953542185) (lf 810733702887145500) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 131949449314368) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 7231970430594467725324) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 119857706958938) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150149788) (lf 98964099989544) (lf 138551150149788) (lf 138551150149788)) (node (lf 66527500754985) (lf 74773166751752) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 11140792358) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 15570141288) (lf 1006706695)) (node (lf 1400875) (lf 702645109048705048) (lf 1400875) (lf 1400875)) (node (lf 7315628113) (lf 8053588012) (lf 7315628113) (lf 7315628113)) (node (lf 66528306044981) (lf 1044957722384859206) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 702640716170477700) (lf 4496818216) (lf 909834882774548548) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 7896134288639582126104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 837769590544482358) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 7231952413996934955016) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 927843788759089210) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 1080949679992602652) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 1135026966287581274) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326217) (lf 909804097791148044) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 684626314640162832) (lf 270351) (lf 270351)) (node (lf 680003) (lf 113254932676648) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 76973062479884) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 134151828045866) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3408255) (lf 990889781804892210) (lf 1122313)) (node (lf 33538124898317) (lf 83569326489624) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 117655797940268) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 122610311200848) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 102265520603180) (lf 1044946171204337738) (lf 11745222795)) (node (lf 134152768102578) (lf 1134990677303558168) (lf 134152768102578) (lf 134152768102578)) (node (lf 1794139) (lf 1080966172667019322) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1044909887589253128) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107194376) (lf 13087014976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 963856090218020892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 9298239990318203011150) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 12616957972) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 79171279978512) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 113257751363624) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 12819300408) (lf 1957999) (lf 1957999)) (node (lf 3539279) (lf 127555697705016) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110511187435657) (lf 837759151089598488) (lf 101160975990840) (lf 110511187435657)) (node (lf 91277957943849737030778894) (lf 1134990677302935576) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716473473078771728) (lf 109962840506414) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 113643749955258445950812216) (lf 127550328922200) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88520417976457) (lf 138549404860460) (lf 120953527566424) (lf 88520417976457)) (node (lf 135801968320663) (lf 109961632120860) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 131954818023488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 120955675049996) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 13423108216) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 113254932512808) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 138546787582048) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 5906235412) (lf 3326251) (lf 3326251))) (node (node (lf 6509830161) (lf 810727105817378832) (lf 6509830161) (lf 6509830161)) (node (lf 127556839325892) (lf 109962840096812) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040714415) (lf 1826904) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 115461874925636) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p38930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a921d119045a163c20252418276059a115c599045548fe2688cb2a47b00cc1e5523b825648e68df83caa46f04345d552358aea16c4919c5550cb11dd64218774a46304f490081668fdf20343f7479f90861e7a897d12f054548be0be81aea45b19141e587c7107148ae0858baaa4530a0c04f8258a44f1d5c41c522580b616641fa40e381c6037c01343cb87720f2a00fc557003e461a911c5250e4214ea910c13d2405487e0c380d703d51d8e3df8762a3f308048fc521d80fe05b290dc69b06b94866127835c8a7f149429f52178b1e16d290ac5f10bde1592909c3ab02760c02549c179004d2946403884190862102460c8c11526295418b8a5095270cbc18e8ba091830cc418d832d152521ce9098873065e2302909c331065a220a908c58f0b61483e1408256a41b292454e837514f9482e2b285b101924592904c2890c260a52903c6f30df61b4a5d5c3b9006604a48df83ca952f2eac54b5205878e0f0425551e7a3ce2d0459983691615480e297866707ca132a900c52f223247b433384caa3ff2aec0338a1ca3fb2ab454e836914f947ee391916523d6159246ac8d512ce0cac44d51f98a4a1c8429d916f222d47de1e285cd0ac9479e8f38c3f06d630ba662c557003e08b21afc3a906bd1dfe3d8877e975733141958315175533165e4831919892a5e54b8a6306262ab28fad1eb23d947ce00d8080a3e30afc013824d030a0d828f7c6f50db147b6027822ca3d7165c2c9870a8547083c15151e9840605928f3c375070233828f2c69b06bd45963919164a3c716ac8f0c06d1043208439ec8010e7905b6103816ca3bf0c1c09d8143010d4776108858f04510d861d48360a3b70ea434d8360a3b31734053825aa3af1c3c31e86bca3ab082c0208220a3a717f42fc8564a3a312c426d51cf89a613446a151cda39a473c798842f1ea5473e8e691cf085a3cd28e7c433239b3cfc79e84451e55472e09e84c8a39310d421890d4a38f073c0ec816684970834049824a8f8f20043e351c5839e07640b6475790021d5a8e1c6150c261c2a8e0c215027204541168555057546fe3e487598f621d628dec5530aaa1a9a8ddc54b0a9a1a9a88cc599223146e638886890baa142c35f860d109e214441443b58e260e841008383076946de38a83b2a36b149438e847d0a7946ce30f810b02520a8c8d8c7930ea146be1e185310a5e0fd28d6c151025146ae04982488f2721243c951a98bb2175463751a7840e119606e810685373fa423280dd053546967e982311f2d4026803856f201105be0b790cd0ae643ea0b7c56f0ae2433a0b5c16b03a205ba8d1c11d09350b9e1d282e6a34301a48cfc7390f8545b61d0916ca33b0f0c02a80e707e908ae108805b051208aa8cdc2ed22314666863844521d1465e86384491e85465604e841ca32705fc0bd841ca32314bc0a2802702f207aa8c7c7b30f1321743c4518d83aa079c083518b900a1d7e428875ea31304f40b647cb8f961f5a064c6970d2a1592062c0c5002203228c3c2110455461604e841ea233084488c5183a306433479690bca307460c218842f1e91460e87084491e713b3e2e4841f0836008c34e85649d973b2c76c842f1d9d46062ba85b0a2ff071407a517d8d32147436c517b82ea139a796c437085e3cb27f4c53101ce3fa28bcc09d084145de34e849109f945d68ba90cd088e3d228bac44508963cb28b9cf4521e6112486451718a4a08048b6853d22df1eec405c80d101545b610083b6a2d7081c0b351698d2605dc1a3516787521a8c8b2c5ef0e1506e6319811d057506de0db81cf0371458e164810b025545762c3804907b91ce64258738a0f3457483c51618d361c2a8afc1ad018d456e39186d2a1173c548ad908aa2bb422c214907ea2b7110c83f5153806a454a8acc20302d1455e1a881eaa2ab040405f40ff834e03fc05f51538202030a8a8c6b30c8d1cbe39788370c8d453e335814706094536086812aa29719ac0a384c8a29307d40e6853b0eca21744014755904a1d523b3c1cd0ff621443b3514780720f428a2c75d101a21128a1c6830f3a217441e51418d3213f289fc09b017d022e1098ea08113022c0078088a2770f1489d513d8b1e0bcc02b822ca2771734053841ea2671a8c1ae4007800e0014899513981360a0412c5137898619b2897c793109220d23b7d12f0edd3fa62ff84649f6714c42ff84688dbb3ecc1308fe88db71b6c37886dca26b016401351338c3e0a8a898c13b066605923b9c53108c9000e13080028e6b1cd43b947d190021f423e5c85d104d1ca639487caa25f212440d45bf8b8216fc7d9477790921dda001c00700061704124512d827a07aa895c81b106a44aa3f3c72f0fcd20762c183da8e571cac40e512b8b56150c32047cd8e561f32894c7170cfd20ee424876e8f2b1e543bcc83b0ef1449e2c285aaa24b07ec292847900ce14f4891c0f9224320243a5c82f0e9505160a08145004d447e0a1813f004d447609c8137004d446e34c817f09f9446602d822ca22f0e841da40f1815e03c288ad11506460c3418f8baaa22b4454662830f17914456188832717413b5e2228ed6a22707440ec81b4a22304ec0b6510f82f605fc2104a1b9a8211e450d510d88ee11b4694510b80a6015c0f55109a212442c0158ee0a2173a64884c02d00623a5a883c2010765) (ReplayFast.packedGroup 6 0x112c22192688537081464f8c151952080439091170f7220943da87831246248465d829508ee17641d6926904de183428280ab0bbe179465b8cad0a5a446c0bf84650536124c900807b082a009a93ac52f0916446a939d11704de49c63c287b8a24b2c7c65c8513224949be3909116a317462c0ce5125963e32e489289ff03ea0d9423c926aa4db05d40ce51259952499c892526b993e49a63909259222d499e03f916b24cb05ac931c13b066d49668b7853ca24b2c7c65c8513173e2c7c65c8a9124b244944ff52618e9603da892c0b1224a1c8464f525f8aea16d292ec8250c1d496665c8ca9163e144c92c8a91173e327c19e832b1fb9496e04e80c6a4b32a4465c8b9f0a060d9491f8c9f0e420cac431523f88d611dc6568cbb01ba17cc2338c9f07be48fc8fc52578d3213fa419c7bd10654956926853e8ebb1d743dd5253a4020212928c5e50c1d493e29e924d901620c2925c5eb04f949262c791eca4871f9c3e252318d121392914c5a70c060a7290fc6bf235b208c4024c8d997a46b464f839f24522a4465c8511173e32f438a820106ca445c3dd880b0a7a1ed44118203243e0c4c646922d827605a290fd21f197948a61cf8c9f235a32e465e851106ca1c540fc8b9f06560ecc3da88230f76202c29e921f86ca3f740d6851b1dde32dc3449248a43305fc65b520f8e66200a891c1ff08f202cc891853ca403012c02681eaa3f71cc43b451f58f0a09ba3c3c78710b147c60e688148e9f03d4306874f1065477e2f98466a393006404051c18ae648b22a3c8190a8d46de1018166a35b32a45cf8c9f067a0d941858cbd0e2a0ec43db8775066e0e7c8d9805f00fe08f44ff859d1972144438a91ad197146ce1019240a35b218c239847d195a32ec8d5c5f30c2d45ee1ef84caa2eb033c07b51738e2645c628a853aa2cb047431982bca2c708448fd5149842a47c289cc525229144ae1089242a20f08449184f2d8756477a767c21123e92a5e10791b2853714c414d48d58ad644aa460c211240121ce01691ac90c70e848b84861a2ea45ca078c1f101e1217e296921e90bb0eb490c485b886e4722428c69722c9213e43988d490970844907484991822a5a421c13b238120de1d091b68b87170c8d5482f8a4e45ea40ec3bb103920b62148f2c81ff00d407f480d878a3b3a400c03322c51ffe1099138876f0e841db427b874e09ea123c20d048d092610682488a7b149429e43d787760f5a1eec3bb07b90ba61d282e8843f082c10f421d84160872110c20b044109f61d3827c85d70e94175427f874e09fa13cc3a704f109161068244854b083c15247bf8742441a1d9c3a107650ec61d083b0875f0e841d74487877e121a1ecc3bb07b10f6e1dd83da89070efc2414485877e1212271c52709c5139e29384e688af14ac22b47418f7e1d0204ac7bf01291ef63df87bc8f4b1efc3d247918f7e1e423c3c7bf0f0d1d3e3df874e839b20340e64761901a1d823eec80d0fb91ec640687fe8e9b20343a6475d901a1d72006c7b100191cfe3d8873e8f331ec43cc473190021cc23fbc8010fed1d0e4008742904b20bc41647db905e1f6a3c6c82f0f191e1641787848fdb210c3f6482390a2213a3fdc8510ff51f5642887d48f5321443d4478390a21e0a409c85d10251cce42e87328fd721743f547d790ba1f5a3d3c85d0f4d1e7642e879c9033209441b47f5904a1fd22f6c84b0bd91fce42587f28fc3212c3f0476d90921db2393c8490e4d1f8e42487e28ddf218c377481790be1bba40ac8610ddd204e42d86ee8bdb208c2f64547902a151a408c8130a8d1db640885468ed720642a34769902e151a0e6c76b03991d963b481cc8e831db40e647338eca073204ac74101290036399800c8e631cc4006472d8e5a0032393c72700190d1e1d1834686930e8c1a444e58a4e139225cc529097112f629484bc896f14a425b44bb8a5212ea22ac52b08a91166295845889130efc244453b8a4a14ea29bc5250a6d14e62928538a44b084c91452238402488a90dc3a9243545062969140a3df1bf48f751ed842247b28e5c52f239547de10991f6a3cb0ea48f2519b8b32466a8dac1ff236945b6390916c8497170c1255193878a464a8cac3c52329468e31991a2a2f30f148bc5169874645a28c2c3c5230945761dd915ca28f0f048a351778a5a45da899c3a92265446e28e911a851f0eb414744698a6211a212ac21304a90966109825884af084c12b43d187820f4227cc52d09f1108e1e28422883b0f1420e441b878a106a231c53108c51186298846088cf14c4233430387560c0a183c3ab060d0c261d5830886c70ea41b1435d87520d721adc3a906b508b6108822c84530844114422f842208ba12dc21304b50ade10a82b68577085415d449b878e126a113c211044d0fce1e183f2899b14bc26644cb8a5e132a264c52f09910c061d58300860b0eac18242bf842a0afa15cc21505710af610a82bc84bb084c12e43f587860fd21f8c3c307e10fb61e183ec87df0f0c1f7441f878a107a210c3c50841131629784c4898f14bc26345018a5a140227ec52d09f913ee29684fa89ff14b427f510f878a443a8ecc3c32449331610991d88ac7158c662514b8a5e452a0dcc2150371453e1d5914ea27b084489e412b82160a8c8d8812aa493110c35f524782b24916403875b9086)) (q (ReplayFast.packedGroup 6 0x14ec8d686bc8f4b1e94377523f8e264a8a65ec48b0df613f265dc3c7078a13ea0e4c1c901ed32e633082e6996f060c0f54cb38ec2066a656c6f10dea32a627f8c9f83b61dca60ac68b0d1233c23b1c76303392e7e0b9868b255e067258fc5d708fa49e24ffc689105e4a4435f492383b613fa490c48b22950a6e398877c84d72c7c60a8b9f0536248c49089ff040a09ac65680dd0be6119c65483e3036e02ec05e930284d709ac2358cb8952714c423381eb07c62a4a5cfcb9f1975305658f8c151966327a60acb1f182a327e28f8cbc982b305464f8b1f0a061c542ee8cb904024b5c344851b196d476e96283b69967327c1c18c14992b0ea49784c77a402020258fccb918ee327c58f829b0a264b6c7f84c779972327c58f92db196602ac64f8721173e32ec63b8503163e07cc14d9323247e05c40b991db192932ce2818c9f163e32a496d8cb2a4d31d6c3db83b698ef140c58f8c9f03e60a6c65e83850e2a4a643dd8761173e32ec63b80ab26464b940b88175192a32dc3528361197248fe04d89ff04d611ac656829101f617cc12c91138b9a1dca70fc59507e531de58f8c9f070a31da659c9ff04d611ac656923f251d31de14d8c150bba31da5cfc26b08ee32e24ffc9ff173e32e263bc0b71e512e7e23c826a95234464203426b84d631dc102829b19722a4497e9026952309ac5cf8c9f18ee32e43908cb3020202f405d89231242140c431830b06562a4488e91e8996731dc14d81b7196632f465c8c9f182a31dc10091129967147c63bcb1f182a32e40fa9317193d12de2ee90ac84d727fc60a932b197207fc64f826b02fe05f465b8c950a0a0da4934426b84d632ec959872318ee4cac65c9305204d09ae95d932b256632e464f872118ee4c2405589ff03fe305414d85d92516387c1b48c950d360d8411f809b050a030c01c81b303ae080c5488ca904d64a1c2828cad196e119c88d83d307be120465984d1026614fc25b92858fda201a70fc9ff26564acc65c81ff25764c240558c9f0e4230542ec928b0536387c937926925a21edc3dc85050392033c3f68825196e32b4306911b0bfe119c376848109160f4c94252bba56632e464f872118ee4c2405589ff03fe4aec14c532f87c6119a97ec50525fa32da63bcc77193d4cb639186d8a6130a6c9958c9f036e31de99592b319721c844ff81ff182a0a6c281851d24d214f41b48809016632543a5930902fa1a6c1b080f518ee093c12680cf08423fa465652b3982a27fc65e8c9f03fa0e0c9598cb8a65730544ff8b1f015e0a6c64f83812653031479153278ff62012992c7b109cd4c8e88b9321833a4c7e3b087baa63b033c07a4f7983263de23a7c5e5019e1d3a98dc7eb100614fa98cc179035d18b6316866ca62f144c1c09268a62b05f40d95191817a4642989c17902f6009a988c13102b94c3e0f582f9051d1d963a587648f971f2c22b530d8ff61f62985c8270c194c260ff829b019a03d43a2874b0f12202429e86e30e2609ec65e823f04823254983c17d23b54c1614d85110a0a32f48be8cb6a607009c980c17903654bfe37986fb0db14bf60bf81b2a5f71c541c192d0a5f31f5c22b528b8196039c945874ea5771c8c60a829b18ee4aec1b48c950d361b62889c72122254bde331870aa5eb1034979c5eb08ad4bc634f835f25df18b438552ed8bd609ea135c5d9236a20143c1826aa2270e0c1da926922264bae3dd92e9901614fa90cc6a306c1444e14d85032226486428381cf040632dc54884d119664b9e24584fd0df6132290cc29b0a06141c90c81b4a5cb05cc1b5819ca5330e1494c52e3819a03d2970c703051d4b7e28a92dd8e2614f296dc381182944b6297912ca5b31c5496bd11725ab1afc969c8230f694b460fe80b325714b3e1009268a4ab495430652cd8a7e49140ae52cb8f121d12964c693081a139a963c3b3258b1d740ae52c3a23e0c1a960c6a50a014afe2458500a57b04ec18252bb819a4ae688b912501e94ade419860ca55f1afc3b1c76310b132360bb869306910a6e14d92af0e46323295ac64b0da54abe65c8365197a327c10092af2567144493452b182ee139a957c39f197a32e414d83651246248423c851108d632a44ff8cad040a48fc2f980dd1522119c03f83e322d6119409b80bb017a009a931d26302cd4ab60e981e102cd4aae09d8306a553163c953c04f230d4a9638985110bba4a8e90f853ca2ff45fc0ce52a183760d2294fc5f50c2d4a762c79186a53704cc0ae52998e2a445a94bc17f09fd4a562cc83f2a527076c083526b82ea143c34484e68537323465d8365197211dc392926b163e0a6c14e52918f62215a947ca91251b01fc8d3528b8bca32b2944c20303614a1e0ff80cf0bca1834418874d0fba03dc22c805f07a6100293cc71124f246d2942c4bd19654a0e0c486a509fd4a061ef84628c230f7c23387030995182e30886e30c1549fe0fa853ca4fb07cc93d526b86ca07d4289926aa4f320144048823104a49e293dc71f222d49e635f86e90c1944963a687ba991b32348928c9f182a0e4c64a83651246248465c87210402445c3dd874d195249dc11f824118ee0eb493c89ff053a02cc23c85f501ea49a406580cf0a0a0a3c6568cb70a621dcc34c911b23d6185c20984910b5e159293cc291053549de1008721222e1ed43c1826704d2) (q (ReplayFast.packedGroup 6 0x173421154558c520af2a20ce8f158650ec0f281d71d02059c2588e3f28820fe42248e30a6b74d6c6a14ac39586398aa29c42f1ca12b0e38386f70c2e2b0c235846d15ad2b0e2988ac101a711dc56140d181a2034c393545190821a0aa27c52f0a5a468aa20c52f0a5a14c41f683ef0aa60064211543f825250e6913864695ab1b6416d86d2948b2914a1c8ad10a2a2b52a1cc5090a1e2b6a976c0d525d9353e297852d1ac214c46a69195287128ae32a86d283d314bc2989441287e353c0f484731455511e8df8124a87750eca23530981aa17ac984544d884a398aa25c52d0a6246546dd84491d1d51262978531289228a42358a20a89311e4297853108de3532a23d4470a5e14c4a248d4d08da398aa24d44708ee398aa23c52f0a6235946a7846b1cc507a629781e903ae041c03f8d32a88b49741db5443a49a183aa1fc1e90a5e075c298847108fa3494a1f8a20a88307a429781d70a6235346b284751a6228a4a1fc07f020d50f638f83b0a8771c1c37b8616a4bb49743dc5439881a3942a1bc3ff010d207e40c881ea86b0bb419a543389a632ba8d1c3c7234550c602883eea85f1c4c361542d8d4a06241b047c7870a0de454c40078ae620d441c87930f8e001c1e552d78e2a1a2496b542b89aa144433f8a510a754a5602d9294a69b0e448f24a45948a4d3452351618e4645828d8c10b0c3e0b2409491b105494a4e0e792929467110c7564a2d946628b29dac56b276950a619f825aa84f163ca0654258502461aa11c58d07e150862ad825aa83f0d2c662541d8e06185aa0dc67309ad506634c84f8a82f19042ea85a6a82b09642a99186a827173421054118b06010c1ed540f9f260b547ca540d85da08b2968c69b0da91dae2c292d08e6b1cd43b5540b85da0aeaa04c6530da94d3e335934ea80f0fb41fa805108114c8e0f99322a80b4f1c40a406d82a201b2a01c36d181550063de8846a7ff0a943ccc7990ed54ff642387bd076d4fee38d83b6a7f30e1461853f78e6a1f226f9c6550739379e6f38e09087637ca9fac0130042030a9f9c01901854fc6009802101814e460098021018d454630e91509bb31c2437c8dd927214fbe03593ed904216a29f5c5830b514fa60868128a33f467c1e553e7805e0f2c8cf806a8ed31f443b453e58e5e1f3a9f1c31d065e30629f0c3ad05254f7e2ad8658a7bb0ea41d6825d8b9a029c12e53c18b821db26ecd3c11bb14f6e00783d0a5d34ba43d153d982160b249e293d7a44e21ca9eac4d51ac14f162b582c927894f4e1ee8543090d4f4624393cf8fce1f3a9e6cad30a0a2b629e5c4d11ae54f26390850510c528ce26984d5145128b651689c109a228ca9e3c52b01aa07324dac9b5062e26da9e2c61f2769285650a8d2908de28629e1c59900b608ba9e0c3ab075a47729dfc01901814ef60aa806ca777160c1eb53b989d245e29dbc05107e54ed63398644a74f06349d353b386f230929c8c3ad27214ec61ca8afca75f0ea41d593ad823a18cc15f53ab87fa4ea601b83d0a74f1aa41ce53a587520eb49cc53a3987e0c5461053a18252489c322539f8c520ae29cecb17162a0db4590539b8ce609aa9ccc09b04a94e5e02183dca72b18840898486a727054c09453918c2e0a520eac1e303aa059a9c7c3ab075a4e360278226a6c7134c9b1538b87461a2c40953898e3e4ae60fe92b88ddf1ef437752ef8c624bba9c3c68b0d7d4e1605881f103394e0e2bc9146a703192c32891d2a6ff14ec5288684a6fb076428052f381aa4bca9bdc07f26f304f40b3513583d6045c89a537783121a9427e52798e2649e29bac0d701b2009a9b9c17b02f24dc603c8073004d4dbe89283b6a6db19a4184536b8e26141c29e53698a0a103423590dca6cf07fc239931ca6cb198409a82e8a6c704cc32e84b8a6c346b43614b9f86f22e7a6b7c4d509a235ba9afd11f004e0aa4182535d8cbe0c7433e53539d8605447ba51a9a6a646a4635535b9a8e11c4696535983ea05d4284918ba31614ea9a2c31d26894d5e18e81310cbe0ba29aad11908d14d4e8d485dd1af944169a990930cee44129a9c6730cf642528e7cab7239e34c2773c195032e3b9a582cb0518d214245864b058a0e145458252518b4a49429a8c5d70d854d3e0a384cca59b07ec966534d8a0e292a91fc689247d4d2e0fd815c9a6b4d2469a84d515654d2626784d115754d1e32e867ea68b04c499b5343a39a216c860844921c9045e08d811703d54d062498520a67f438c7a8843121a54cf62ec85d518e92d9628885130a0a2d9299dc48b09894ce6288851314954cde38c81fb09aa4b3299ac17d071e06ba513d335146611ac513533588f211bc6ac53338e2a1a2428592d6a6630ea40be81eaa65f03942f9932ea65705f41b0511384b217dc88953178bfe039c2334cb9826a32e2985c36904823232938c7a90f691e06938826c84f7179c1b4824104da1e043c287890f7209ec0df927aa613463c13d530787264c1a937c20124dd4c1634992b0942b11ac23c8a14a60705f48f245b990264c2a2dbc5b70a9216e28bfc1f10e9a1d848bf52fda24203d23a7c71d03fe1d3a3b2c76501e94bc601a80bea5b7122c26452d18082087a962c1e106114aee2e5825aa56707d423b92dea55f1a2435f52a38a22145c5b4528f82f206c2945c14709954a1e09e84caa4f3) (ReplayFast.packedGroup 6 0x26c0615441822a0aea10ec041043a5104035549d806a030aa4dc205035d52665c285dd17f1525e5e58377175d525602883f0a927187c08582a4a9232f2c1c68ae68547042c151548f97122b841c28b7aa91b006412c548b82f2047a6c4c7151b113a3e1df8e8ea9131714210515185a2454291fc507247d4d4638893508e9f11d43a7538f866648b2767d38f1d9d2a5e1648a96a637046498d4d518a123542a43c10125e119e62678678a25f0b248975161875245829e3c3a7278d4bd606a92f4a59305dc964424984c60922a42c38124f91dae11a876aa53307cc94c52df83ea4b7a42ec6a310b9170e10685c28f7f1c843df548381ba477a88dc52d2235520610a821328ff0e64a3ec39f28f705f41b1525b8072496a124c08f0b820922a3cc573079551de2748420a51719ac94554758b12162c38554258b1e50929d5c577275551ce2bb9146a6c3146c9b042e78cbe0b9a9b0c48b28914ace38e85d526c24aca693cd39142e11cc693544982fe13f2a1bc7030dfa18d490a53d583b207440d8536b8b220fc29a4c05503d51156067847308a94cce7b482c51f914c9610280d903d54c6e0ef81dd25cb4bbc15e4e7d8a6203740f54e6f83f20562446c21107861664064488b911622342b24885899e22124cbc99709a22692735c20103f22b62723c36706d62c7258cc36706d62c6270bc5f70ac9381637e877290c71c844314db98bae1c443064459819e11d42f284589b67029427884209b4b026c12d4da18dea1bf43694d9b840e217c9b88cb78a5a32da6c4c50b0d124abc999885703764c926a8c1751aa1361e0ff847326d535460fa819c956707cc9724971862e0c5456c48858e324d1a3b3c80f0f7a45b2151c61f054519e638c81fb26364d8a337c2c91bb90116022866f0cf236dc2518e7d08963a0a33cc0450cde19e4251868d8d1a36e23b2c46b18a11a3674584431cbd19e6731866f0a5e075c0ef852d0a0619e425881b10d1a144c2868d608d1b14bc2968b590a0a2d6a33cc66f008a12846d984411cb519be02284a11cc616749e084a30cde4e0c34686791c8e109c72d46798942128c9c1868d1b8a4f0425887650cf239142198e648ecb079429781d70a5a059c3b28d9b02a22b1c2828ac88ecb14bc29684e1158e4f546a8468d9cde12c41e984071cbe19e608094488cdf01142518e7d2782392c2138e5c808b01146e244b38fc6121a023c4b1272901166f58e6307a616740228dff07fe12cca278047021a37ea271c2d70575011ea27856d00660f2c3e287f50f921d643e080471cc512d62388c42808f1f8c39483bb1ce614bc291852d1bee360c6fd84b123a20f5c1ee84d91a5e25c4243866f01a2011c299868d0cf112ce7318dff1bd615b401983cb0f821f8c6fb8ddd021612cc24f84391c0912ce6fd84b11b490f56086810b1c2d0536313849a808b376c1ea8e6307a614bc296859d02960114313849b0026013ca1b40459bfe052c1ea8deb1cc6376c02284b10e6636cc21e8e5a808b12cc6f58e6307a614bc2ce804507fe34c2022c56d00660f2c3e1872b029a1f043948e7307ae0f74022852f0a5a167426a85a70bca11c438e853d10061f5c22b84b5081a34ba25ac3d307fd12ce28184a687ab0f546ff81511b250f560eb81e502ce398c1e9859d080a37ac2b6803307961f2439f87590f8214bc296853115662ad45588ab7110a51cca3a83d5021a4d2473543d587aa0eec291812501a21c9c0fa8175082212cc6c48da11cd601a425a8473015a1d92259c523096612c46c3876709c551d60eb81e502ce2adc2978ab3093e4d2473e54738a5e14b42818509094e04943138109093551c631486588fd74d1c3f5883c8e6700d439953598e324d62a37c2db067951b66ee82c51bc91cce02794328cf304948e8867902ea07d40e68733102a200c229853ca25f042c30f912f278951ae2368bda9cc714bc2988e62a8530bb419b5393821a4e4a2ddc793041e1db415285bb285151a601a81010109519e24d84aaa81b0bb415d801b2819519601983cb0f821e4c08582a326ae2eaaa25c7390ea5510641d87369ce714bc2988e72a873026c12c543382020202546ca8d28662a3a546c4cf09aa2a329e5c2ed05714f062968531232947ce10685692781453619081590eba0eca6bcc5051af13a3e089862127fd17462e885a69d0f18743224e81a8ba37b210ec585008208d410e4e738b0a160c731cddb23b237b2728c2010e420edc8b792229ac7358c2688ad29c7f2d3c2848d429c63013c0434d518a5e14b42988d63081a35426e8c01323e536ee39487e3090e12142a1840d07ad369631084869a9f1874a1c914c95872b0c718944b28812b0e7318ac31b76110c7474ac3958614bc2968531232a39442138e87093a374474093cb1ce63694206945d1c7e12c46a7946389aa35426e8cac31d0205446e854618e32517e29d945394a21a0a9e5cac30a5e14b474093d52796358a9eac52f0a5a134c9ea544d826607ec2688713248e14eaa20d44d1ca150ee02891ae95873a3c5618e312882514a561d45f1ce62b0ca1d81e503ae3a040b384b128ba38faa2fce8f2882394424e84331d0d5176297853128b91cbe39787c4a8bb01441fc83eea8835104739945b8a5e14b4298841d08360084a2cc55b093551062968531288246546dd5457814e)))) (q (q (ReplayFast.packedGroup 6 0x16441f651cf81b2050c02e46018a921802690cd21167e0de466f4d359a6a473a370d3e30dc1571e1b3837d06fe2cd2ae2c71b2b8956b655481ef1679563e31495aca63f26044bd84cf12e931f62678c7c833f0df4ac7931f033d3496267846b1a49341e683847708da3412300c54b0c01571638a8d7e99e305d40b98cf0ab8719446d0532183e60df4990958eab831bf4381855f0c6a125401355bf8b8a107aabbc71b2aed56f638d95bb8cbe55daadcc099012e07aa4edc47908d6276a8abc7090e0e4d14aa49156ab6f04641a682b6ab6b171c12c55b3854232e2a67d495299d56c605181ea9a67351c2678d3282cb44740b2534d854e4d340ec8304ab5f003c00c80c6ab5b557c25555ab8bba43fa29ccb3719fa14e467d5543aa8633f2ad4c95f08d6254aad3c1472abe0c22abfc5ef04ae09641c880a32afd56960ed8362ab47084c10a895929e224daa9ec70f09aa144429d526d865e135428994ba8d2302dc936468f80320fc22a3c48d242909fe09783088437197c1d380d5278e1e3c422881504fe52c433f868f0d22086c2b58546a68b171c12b47ef8fde1eea974c46d081a438210ec1fb2a7a201c42084d50e3204c4974821d2689559e28d9566ab43193431a54e78262197ca73559f8caa1b52acec5f90bfa1c0c1e3955f23a60844184559ba80e0ffaaccc2ab2b0d23ae47588e90ac9565e9838b78ab2b08649b2559386ce2de2ac8c5890b65563e0f9837d076555de29592c90d2655daac6c32104d5562e28c91768daf195436b4afb95f62bdc1b58c08ab131c2437e87070e0648548b18213042a55f257dc37d06ce2beaac3c3050606050c8c346ef8d161bbaac2c18504b1056638981210a2a0562ac1c6fd0e060accabed57d06111bbe32e86eeab031234264557f8bde1bf41af8361042a0ab412c802524293a3e1078e8ea48b491429d557d83b20d8aabdc17d071e0a9c1af475f84220854181419b8b8e50e20acc1ef0a76201c402875b0ebe066c0ac55798dfa1bd41ca86d4aaef1fec40b55758b1216c2ab9c3df2aa5385e2fd8e16aae318dc255556f96120e14639556da7c61592ab5c017004a031aab4c38b15f9559e2489448aacb30ac1b68c6eaac71bf4381848d0c9e18d2ab0cc3f099e30da9f1c3c7078613129d1d3e32745087610e94b0aabf08541e386330ac921de43a88770ac923f647d88fd0ac923de47a88f70ac955760d180c6aab70c5ca58555985a240e2aabc2c91f91555602c83088dc305142654685891a472a340c6850dc21a02aa9c48d09895546246914a8a6f1c4c29b554f816e2acaaa6c0e903d5552e0fa89c88a6f144429b4d51827a4b6a29cc1f50a72201405b875f1aa1552604f8258a61b4b2498692f4aa8f14040ec84ccaa8b04cc9634ab188d62ac2aa1c46b19f1530619794c0aa835504197832314d155065378329181554fe1c28b06a4f331242358c428f4b1a2c3d246e78e1e144426a81fb24f21b9ca1552978a3a4a5aa9ec4d52a771c6429f553981622bfaa9bc2a7229d54d60a38308843b087492355338e322fdaa95cf6b2a564102a98d02d1ece0b247e3552f89a22f9aa96c2bf05bd50be411942eaa570b247e547a5874a19843d29364a9d353a46a05529840a39f2a93c515070a52ea36bc51f0dad5496153934caa470a9c9a6952183b20c2292cc13105cd1efe39092590f7d35766ae846b1af5547e32e84baaa3b1c7429f45478a8e191aa8dc79f05d14ba69ab84d525d152de41b92d3255d4fae02194b727d554661aa81eaaa2f197c18e8682aa2b0f34a89c6570af5544608c81eaaa1f0434243514589aa1c640ae91450cfd54360a38306aa170e4c36c5143a2864d92a6bd4d718bd542608c94eaaa0f07cca82c385106d540e3fd87b4a81311c45c152df86960b7a0dec6fd0dea50220afc49f2295056e0af81bd02b5066e0e1819aa35b145496f91ad26a15406a68805b0bfe4daaa7fcd7b15ba13446b554fd86960e72a7dc71b258d532e21294ca95570cc455554f9871e031aa7bc05704592ea65308bc7062a2ea2963c1f9258d53d61648f58a9a70264a6954f3a2ca0c2268cc43d1e05341e68c846b1a0d53c60c48362a95f52bc80f9007085a40f2a68c05b230d28c602b94d08edf1dbc2d44a25944a11ac51854ef83f253b61d994010d0553ae1a682bca9d313546a354e78eb61e7c42094e6843b00b410e54e785ce0564164867ea9cb1cdc035535989aa4d62a71c49f09895386387863d0cfd537e26a8c6aa9bb004400c8086a3e3197c09891f0a9b7013c0268308a9b31c640fd84d50a7d4efe00793bea987530c610830d187d29d653c84cf14e9535e26a84d318b5317e53e8c6d09a2317aa6ac00f2999534e0d080be8fa31dc43e8915ca9a30bcc11654cf82c2132aa5cc2012971533604c81a1018d532e8c2901ea9933fe4217900aa98f31341978c32a98b0d4412d54c183f25302a61c31106463062923d2470a7d530626a94b8a97f06b406254bd8a3e0312a5dd22322de1efaa5cc72125d61efaa5bc82100d552d608b849aa8a7514c29f54b3970629342688b80a963197c34154afa95a400c2198ffaa95b10bc222901aa9570fec0289422a95311cc62a54a794a214fa618d4a706fe0d9c61854a7984a0dcc62054a596f62e241b68b78a94710ec2218ef2a9433ff42248ef8a93f) (q (ReplayFast.packedGroup 6 0x17fc081964101f606f41c895790a9a151c20095af2bb21c0c9bc95bb05be54346784ce98a32519a5d8c00917552c467528ff3046a3e5236bc5a50d0119365e6846b17a5151e38486fd0e0e1c0c36b91c3052219341ca96212ad62c442a34b33abc22d2a588c65319d1151e37a86fd0da6140c36b82910be21c0c3848707238619341ca95af230e17cc9b5839106ca17bc8c2819b01562ec4b2292792a86151c28c849d098a2ccc10091f9162234d4185816a966734a4b038d392c7e103475c45478dae17cc37e87030e121c1c8e182910be219341ca95af230e02ac1b283910dea1b4c2818bb12c8a550c93c936b2c4217bc8c2819b0af6578c10091f924de1eec28c85471a4a2ccaaf1d6072c7e58f2326c5f30dfa1bd436a81bd0c9a587c8b196452bc644344b6846b12f1458e38486fd0e0e1c0c00f9162ac3f230c462910cabf707cc588832d062633325d8cbd7177a2ba4b138bb0a21b1bf437a86d5037a33a6326921495631bf4afd483186d6589236bc295051217fc08180ab0dfa1bd42ef87030b6e195436b86d50da6588cad783650a0614649b58ab1271e4a1c67488312c5e2f3e5eb8bd3099e2f3a418c5b710624434b224ab18a061b5c2ef8703156257f4b0f562fac8a58bc692935aac9b59247ec564b970647e45bd56499d5a08c47ce483197aa2df42ec8830ab770cec16a953499d333a467f4bd197ae2e345de8bcd17622e8c5e8871b074e56eab23c5f722f2574ab22d63b1d5958be67e8d431a822d2c2d2962e9a5711ac695564397ae2f4c26a8a56ac830a2414a4831977a2f545e6846d249a20c4405922317a558fe7dd82351f1d58f67568eab084a3a9ab1dd029046a3e72b1ccf010c0e3be2b1bcf69029e3f6aaf5c2152bd5470601991c0ac570b5c36a55778ae240226a3d62b167933966728b1099d30e846a38cd11a5634ecabb8ce8ac6b194c2bd5629816e3122829d629166e30cc1ba8cd8948f291c8294ad58dfa1bd456a54438e3a510ab19ccff2c6311dc67e562fa21a497638f925d24f958b63c492ecac5733741ba8c3a8a7314e46195629ac520e041b58c26ac532bfc1b48b2cac4f1c6cb12c1732645588e37e86f50722567aae6d0852b5b3c6c215907c96530e441b04a3b94762ca292ac71d24a9414eae695ac9e933d24856825f20a51a0638d8681076d30b66168b0906d22cc251dc32f1475588600a8023018d57f6afe8d00ac3f340467e8c33154233fc38c81fb24ab11dc2ec9254abf71bd4acf4d7ba21a3502558ca471af61eec40587612c3a1c848fc92cf2bf61354558561d96962acc673561588ee218aafed615154135ee5238d7b0e36445a4b8c9712bfa0cbc54a54c7a98e29c2672c1f903e62902588c3af0f761ecc3b08b330f4e1c6c5889323156605d467242e999fa0ba467f496f88a225baad0c6fd0e065682b0dc71f076d586668684d31551493638f860c8daf0e5437e86f50dad182e926860aa5d74bac8b64cf98f1209f2174c47119f109e6174878d04f1585e38e9254ac2b135467e5613840245be390853f22de49bab06d60d165e0da458356118e3e1822b07c71f0c1220cc93d4c2d87020dac616560d87020dac615560798fe09046735585a43656148f253a383a207840834d7b948e581c18593a3269a479c937927b1af54e8e59495fd24de0e049d18a7cac0f0ebc1db871f2c0d582e05b8c5aa617339c69c930b18fd2c465a48b2d16224c2c57f560998921354538560796da0e04638560587860f042004a47ab9a07e40f98a46ac07580c1b68385165d580e679836b16d5580608e84aaa9ff1a240ba850f09c92ca65948315149133c6a7f82be96af07e40f98a4896671ec43b08cf116ae2ccc9648b6299e333c40ce55ffa5b61482afec97119a957ee29e95f988ee357267bccf706da0e145994cf796e20dac67b556d8d0a55b2a53c719099e529c44255f7abe6284aafac1d903c202a488e42e785ce070c1a353438a321b4a8e6c17f2511216e8e6934310b6112c22390c48d0350043404b9f81622e7a10fc049043d45c638784d522e157ceaf989c906f228120acc32909aa0562a88c37106e62d0a4e3c37d06ce271a3d0c71b2a211e363c687a0833f04840cf55f386da0e144e355f188de355aaf7d401268d421e8418673210d43be83f90ef0cea43aaaf6c2010a7d4dfe31b850326fd57aea7f8026a8a71c6432e84cf28a557a60d38208936726ccaf48a11065226daaf4c321064627024d9c26b13f20cbc4d949b5abd226d4197831d140157a650889c1062a280aab9c7032ae6385aaf3d0c721da10bc86d4c8389a2320a640c4d509a63202516c14b14593dfe8b284a69dab3b547bf907eabcb0aac31a52b58dfa1bd495a45478e0613149f18546abc725ec235896eaa8f1bf4381954695632ac455b55e188d62d1251dca3f062e28eaa88c70f1a3953ae38487070e060c240f594eb29ff1c2438381152a2135e66bc94feabbf53eca5d8890abbb1c6c1d955db967a33741bc8d1ca9ff4a8c6bf4d79a54635e2565d4ff2bb62b2c56b55db89aa134c6b24acb899e2b2aaecc59107e948fe2ea923e8f4b14a43d255d79eda0b247e655d58c520aeaae9c0dd08c557462368b52a9db1c6ca7655cf81b20172a77c71b29dd334632e865f19a1573610081f503f628fa7bfc14f1efd572e9458d34ab93) (ReplayFast.packedGroup 6 0xba4b414b0f89da062a45fd56b117d28ae2b2887711ee134447748bf8caa1c0c00f88bf07fa590437a807f15aa0c2c02f86fd0daa0d94add821b067604bc08082952cea17e42fe8a2b205659a481294d72a2a1274587887694570f042819515093a2c3c8e98a2b15963cae23b846d130d3bce1d787b70eea08f2416c82d08863caa558cef304c63eba45fc6fd0dea22fc2c491810daa007cb20807f15aa1c0caba95bb04360cec2a6813f19d122fe55887032c82007c03a807f2b7622fa9a6d36b2699531e2e2841aa8d758e4a04c2631f753cfe79f842b087a431279fcf35084a3cfa9b5c26504c23baa9a6d66f1de128ae51595df1102341c99b895ca21b2f5423b8bd29a4b0cec6728d3499f319541704ce5ab4e452a5eed35b1a4a35ea5d0d0c71717111c7a14b4f802a00740434b4580a24daa596c16103d52ca65f98be309a6297a218cf4321b610c486340078ae6001a593c3df25152c4e2698d58961f0aacad04a2b934a39444b248bfabb20ffa3aec15d0eba0eba323c04f2c0d13d637e8703099a076427e43bd89ea062a110d409170901260248220800f001c323421d97ba11dca3541bd8202007e1de821d2746007c0b687030c2617d42f881bd117e0c1c4248e9f2c863f6a45fc7032a02164c945934d1a6a4d147ed94c7117759ac81b41bd843a0ef430985f10bea101ca6892932746007c0b681bd072a526a0dec6fd0dea567c381830710923a7c2fa8391037a4d1413c85399706293426a8b8684f359ec7f0401f877a4e8c8b583bd043a0cec13c85f52c562b54281830b0be617c438486fd0e0e177c9d1929304362ca410882172a02581c00f910d25164c941b28d35148e146445d88bf2a8614e245fce512c52339245dcb4f166d09e61de821d0c2617d42f893a3080e534410dcb45067506f60de85f50b26291c2f986a90582177c1c88a2b0a0609e474f8849174258945e48b8b14aa22fc45d8baf178a2efc0988719048205cc292821a84f30e441b285f5268a164c4248a470be6177caa741bd8bea164c42486fd0dea09e40de86d92afe140c67c42798bea212452385f30bbe0d941c88a2b0a062cb45898afd16462d045958a3f161e197c098824104f12c4e59691f9169e2c4c10c8b26acbb0cb456c554fa3f20ebc3dd87b30ec21e24aa78b8318a6300460e80d5043209f2aa7d54f2b7b59b4b13554faa9e2ed267ccb2d2c4e59b45838e5115f92d3e8fc83af16a62c4c3d980d519f12d1637e86f50e065a2c18482d50da92cb65778e5115cd2c961d08b25168a2d3c5a495bd16593e86b2e8313065a3352758cfa11d615a2eb38833a8b27164c1145619ac32346a927c71d249e183289cc17301aa44e25d1cbbd17ae0c5c5d15689977a2f5c1978a56ad0f54bc53184cf14b554be26a952ead0b13545e4568398924b3c6195681a3f22fca515c6fd0dea28aa25acc4b096a3122174c2e923f23122b3fcbcd17aa2f4c2389678acdb599cb36963eacfb30cc4318c48acf32ef44318bd2ace30b5c184565f96f62e1c18b8b76ac1b2dec526832f170d0876b38960d077a03ac38193a32c820a54b3a830704e217fc06d8107040e597c10e96792c99087610e967bacd259e62218eee843b2e145c18b77170e2934a04821cacef3c6c842843d20e159d61428294ace73f84b398eb4ace35834b2096711fc159ce1188fa4ace31c0c1de965eac571bf437a962aacdf098c1328facacdb098cb11562b8b8e4d141c8962b2b09599eb338e96acd73edc1318efc98ab31ac2358c54acd33be41318fb497bb2f742358bf0accf098c7505409a8122dfab32c44308523ceab2ac46d1ab158361de96410e0658345585627ac4e3ad2b06d3a305aa0a5418480db2caa0cea13cc21904f1351eb068d46acc72bc41c08b84acc32f1457783811705597e9d18295060e036c4249655840e041a93dd65524f5597668d831b1985596e5e28ba7062e2fcab2cc20103ea2b9ab2bcb7b29722e0ab2ac833249959466168c3cac4b2dec7288b82a3f701248fd56239e0208d47744fa1a07608d47d04eb39d660cea2a3c8711192134446743bd8a8e0ef438486fd0e0e1c0c07d81032386588c32a80390a8e17cc38486fd0e0e1bd4abc86d5299a56bc0f596252caa4624b2856558e121c1c01c86fd0dea1b54a6681eb2c4a55e4ad7925b0a8e101c2f995d9028e21247f096539fae10a47ec5625aaf256bc2a385f32c4a04f4b2856258dfa1bd436a95792b5e58942a385f30e0656ecb28d5d9080d593e2148eaaac5f407411a8f9aac4f3e9411a903eac4b00e41e085f50422581c8868019072a031ab11c6fd0e061c2438391c308115796196831b1831503e1718eb385da0b821dec6fd0dea3acc1de8eb98daa235625186d8877b195475c95751d660f041ca86f50dfa1b4cad79621093a00e4063925b0a8e101c14a95e501360d9435485ff23a6588caec81030c3255449bc82d510923a7c7ed8fdf1fc63eac7f0940f1fae16142b5867311aa08342df83bd0ed9579637e87030b2608b4b0395e523a53ace75c95751d65588e2ff91d32ac65762759c4090a8d3a7eb118eb31d3e08cc7515623ac4608dc1188fa2ac473e4c11a8fde9da73b2c212843b1da5587e2b8856d207d581e2c99186abc740acaf0c42f202955ae2ff8294a8cf164c14491869d73151c1e68653052a))) (q (ReplayFast.packedGroup 6 0x1212b50c7f50f9d5a7e04b809d0ee54eee2958529277512162938529021a1212b4ece8d087e3a4ab4dc43b1d255a66039816cad2f00ac0355285aa3a4a1425d56958e3a14f2979c0d525e51efe10087be84bb4d1412e8772a827029ca095693898239f2b46c05b2d195a461ca86daad1f005401180c2a217442c1175539816654e2b46c59907e15a2e33384caad070f1c24780e2a5770d4c95d567f8aa6152c2da567ba5de0ae2b3bc175270918ae317862b0e1559d62c7822cacdf1894311870aabdf07f438d95ef076d59ae34d8362acd307f4b20c383222d58e602f806702ce2b22b1ac1fd06d2445a925c0d5249558ce37486baac57179423a860c81ef07f407b56258cba134c341560387be45eca8fc1e108cd4dbe0fe806701ef4dbc07b53fd8266134ca8f48858e320c8c9fe8884abbf0f7c98b460f8dda183aa7ac32f22d93ea677082c91dd92a4ea7a8fa8897b17cc391861701ba577ca418a93097a17cc3b985310e4616349db960324be5892b14c02308415896102962b2c4a06c4b1486d2ac57526c36a96298d2e443ab12c6c9034a1c2c26181eaac074eac6f355df82022a4e25e80dd0be61dcca418531040a041c54985310be6577c391861728e6379a549c7050b2a2a4c887917903d6126488d4a938e46152c2da8616897b0374a4183c30be61dcc2988723040a0f7c1f086170b5e0fec1fb82911e22041c05d80bd22264c1c6f395df097a156c2ae866d223e2a4a25ec65b07a6443c8bc81eb223604bc240862b199a12f433682f7027659ccb2688992bf710ec80055df8e462144385869922f112f645a88bd11720da445e88c9119e49bc3f784bc8933130402c83f280e31264280406f80e2000403755db98660cb462655cd8b2a1c2aad3d1c703615686108828eab3f3314147559da5c20c220a6c4ad029a129a02ac05507dd4c260fe9116a5e717ac979930904f956669b780f4ab030f1c253557f8bca04b2abcc08500960144233538988ea4e22ab5c2611fe5559e12d828ea8070fcc02a877298133024a018c16aaa7014404246d7865a1b5aaa7c5c9083554362658a2ca9e7147c36d54d78dfa53463788616a8d716b42d780c8a887051c945914b1e2253caa1bc51f2857195436d540782760cf29ffd2ed25e64c263ee878ea56f4c249374045808a2b0a096c71f256e0ec2093c20702d100160968005024d416e086810b20b52b961b68ae4a7632b9c5e58379175d4dae1b68b6ea61f580caed5303840e4dcc0d75297827a05a292cc02d079545462b791508f431c643d0520b8cc656028c1c31d24b144e63319552a26b00bca3c50798d3a559a79fc699252d1a1633186849e2719aca864f118b325342678c393260533361e191348ca7083c9ff45898e1e50aa0dec3ad261d013632a82e2803f06f400f804d199a081c916858901fa194c9d441bd803e33340398079037a01342c4870328ce3cb4674cba317b933360268589003e1c0ca6e8b4f199a00dc043804f00a23cb437088491a6a3f6a666c01f0b1253740de8cc12b7e3bca660c5ff0be60a5262fd4432a392e8e5d18a7594ea0c6c1968cc094eb33341898d008ca7153432982e305be0e446784997a06a08cc7cf4589803e16241fe83c1009a01d403f870314ea21243af946706060aac4cb95152429265e14a9515132d29d60de8589003e013403f83f907fa1bf437a870314ea17cc2fa95150caa1b4c24e8519098a531cabf9079109e5734a808ad5888610a47884a7587f20ff437e86f50e060a54b3a85ff0caa1b4c24e8519098a531c83c8acb15aa213e62f94d714e91626381804d003e01fc78988490ebe213c03a87090e0e3cfc2c49139003e013403f8f13109201d44278f3f07f64a2c03d87030ebe4d7c01086f50dfa15343298ce90da53cfe38196351e7e54348a7914b028e581c155959ca27355d490585f52b313cfe381875f07fe58d42c894070bfe566470b4f13809a06f45ee4ef3a30620b679f843b10592f76b3b8bdd0876110c7874bdd9e2611248364bd18e3214ea56ad5011fc2181ca3549978e062124427875f06060aac8e948bf888e10e4789404d8caa013210dc0130036021a026c6fd0dea1b540de821b009a17cc4cb833307220d94abc85f52c562b54281830b0bbe14645e888bf164b49e4b3e48bfaa02550c59280b72bf5086e02685f52c562b542818997003e191c2f9830b00be1c0c10d95bb025e34d445f49978caa013456a85030bea58ac00f807500fe191c2f9830b00be1c2437e87070dea1c0c36a82d5037a470c10d95bb025e57641ff88bf078217c42f786fd0e06545424e8635286e226644589971131222e445889109a6264a445c4d5099e222a45fc39106ca22ec5ee88bf18764ec46128bfd186a1c641d1913897bb31b4a5d8c3e917f52eca7d8a7885d34d347fa404daad6195400f88bf168a2b5437e86f50e061b541b282e9009a4a1c281801f020259d45ee88bb1a4b49e4812404d917e007c01b8087009e013410d42e9852a1bf437a86d506ca007c45f8ad50a061c0c2fe81012cea3494a6782e917bb2f74a80968285d322ec174919721d9349637e86f50daa007c45f96752c8204042fe85f906ca55e456a85030616017c38194dd148e34942ce95bf26d63bcca80d66920553bceb198ef32cfd4dae93c91829a4b0d94b1a8d251176) (q (ReplayFast.packedGroup 6 0x14a46e58dcf1c6635942ea8e2f132626542938d61045e148c209845b1b32362c2bc966f0ac938ce29285291aca11ec51480dd0baa149c6b0822f08ce1bf46cc8e890942145ca248b5a9c5f149429485fb08f634c451483e11c05373e6e585250a52264c4ca85271ac208bc2f98d9f1b9e2d6c83c817f1c2638bc0d8822f0be6367c6e58d99235616b48a34e2f8be6149429481d31c4338842334e139c56159420984fe9b9f372c29285291b9e384c713d3a70a2e388a710c3e11a61384e2928529045e149c6b08dcb1bf34ddc6e9c4a11b31372e29285290a4e358428c851b1ad22d6c6e58dcf871a316a6e5c22f0a4a14a42938d610a32146c5ad8d690946140c31b86eb038e070437286bd10ae1d840ce8dc7888610f47194dab845e374c21d84a31b8d369e0c486a506bd067e190819e9b4716349db4d9f8aea185a6ced4010cf913ce37d84bf134113360f381e10a461c2c26683c307d211741ef852512f2129471544cd899a13cc2304d999b2a38826c2c5231b2a361438584ef1c4136166c2843b1b15365621c8e569b1b17ec1f48466924759bc313862303c6132226bc43b0c0e38ba252c22f0af2120e2418e53084a38ca24bc7031b1a267a242c3df23bd120e214843b1c4d0f5e37a86f32c050abe2aa855907d236d2117c22f055e12aa117c2af1b4608bc6d585290a4a0f1c1eb848b1326124470b846108ff13a425643d7878e0abc6d184a5045e11fc6d585290a4a0f7c1f089930922385c2b284130ee6074c0f080dd092e38d41fd8be32c7236642128d94855f368c252822f1b5614a429283c1055e0f5c1ef83e31326124c24883cf004e385c20a80e10ee50f5e1e085290a4a122c4c9849309220f3c24e8e171246119c20a8e90855f368c252847f1b4e14ac29483d7090a0fdc1578d9f1cd237e471d42af8a5214946d184a508fe369c1eb848507ee14ac15787e50906367471c804307b21f3c3fa84d902a2372a157c5290a4a368c2528dab08fe08bc6d383d7090a0fdc4cf87f309ae136415785fb0b1616b42338d6503c2037423d950c855f14a4292899307ee0f047158e49079e14a4292899307ee0f0420984150aca0abc99785b0855f14a429289930782009c0c1958b1ad218f465782af2b82547c08f43d78a5614a41fc83fd262e38f473884830fca1f341eb915d0afa4a9c70944978a5214944378a2907be125c6da4da3a2aa39ec29585251312261c2948d4d094a08bc23f8dab09160f3c70283f7090b39fc6d18e71090a373a960c183004d45568aa822ea48711ec6ab51558a4a14ac29491551a9939ee29585250a523534252822f1b5639ec8aac48b095539ee29585251312261c2948d4d07f200dc702c48b22724cec26386fb0cce07640a2856508321402252c52b0a4a34a411784a5091637ba6dace1708c2119c20981e12d161592252c5290a4a12946984da983b207847028500894b08bc4cf84a50e06363637e845b26fa1322252c99f07d20f0c1178dab1cf607843b98d8d09de38ac00a83d10949363673d822f1b5612ac292813d156e451c9d4936127462d2c50c80b11b6a36a40a88d8c9cf7267c1f483c3045e36ac29284c90df6198c4d087731baf104c4bc85649343076c22e8500933f131c26281e10e06119a117c5250a4e267c2958d530a5235844d0822f1b5638546eb95732a3e131a70ac5270a4a34e2708c20508c90ece96a83b299a758a42b24c8587c217ec233422f8a4e149469c85250a4e267c2958d530a5235841e38dab1bae4a2c98b8cd3190a123cab9846108ce078405080e52d16009c11783cf17d60864708843b1c2939d623084630e0639b60f084cc9247118423186fd1245327e27c84fb0dfa327a727c1892581392628081db08c538d672784251c5d38b6aa384609c571a7435085649c5317cc3b94e219c6a38b2705ca2908f63592701c0dd08cd37e60218483279e0f626f7c5290a4a34c26f4c70308b613326e6c58b0cc615923f0c2811e2111fe6d38e0b087637a43f0847f087e39b23f0c5290a4a38ac71486731c06135a23fcde91c16181c6d3852b0a4a10a46f78e691c92373424187e50fc61f8441a847f22a2110c0758e211b6a06b4060c039013a03026f7cda71cea1fc43f184831bf137a6705843b1bd2382c21f8da71cf637bc73a4e7b9c1610ec715843f093a39ea748c0e5004d39b673d8e6d1cea380e74884829bdf1fc43f184831bf212747014dd78a56149c29485251ac20f7c6a94dab9bae152c6d58e0b085245546f791790a3610a492d8deea2ab10fc7014e93813a454a746c05107f2021a6d5ce0b088636aa742c03707f2554a6ebcdd71bd139de1ef94829ceb14a4292941a9caf10fc7194e41813a030a6ebcdd7087238d621d8e889baf10f46d385671bae38d4019843b1ba5375e281854b087610946eb4e358796490c2414dd79d1236fc72993b91ce9120e30e85270a52120a6e1c09d004d369e6d3969b1c69369e6eb8e572756369c7208dc31d1a39da720d3ab1b4e15dc29585290a4a451c74283f702a2390426c80430fe21ca41ec4e579cae369c6eb8e931cef39dc74284858a5214940a884d9090a3a463f187f09d1b110424e8e8c9caf3a446eb8e5727524eec73b8e93893a5a7272bc0370a963a4c221843f0852370c7468e57013a45e428d9154a7770fe472093bb279e) (ReplayFast.packedGroup 6 0x10ac87349899312599486d84371e8526268768f510856438a491c32b15bd20fe99e8c710bba360241ec5530a9616c23cec5590aa216c23cdc2132b411d8e8a591188dd74a2c7888f128dcb0aa418046bd8aee16341fb85b48d1b4c4c0d746279562401a312c3c910c210f421c8f528c4707e40fe89be8a4f04ec1d5870b0a4e4aaa295c13b075619ac789870b0a4f0c241998359263513d60a891a089af08340478726894b082c8fd449788ee314a241c52f0a620fdc0e043ed8d1a397c9e08e4d08523a2a173c4772d290b4e38a85d72c6604b2157c31105421a2c31e82af0f360b4a157c79d0f4e0b9a117c3ad0bfa1c2a0f3c2db02d1072e0fa918a838f0b648a741c18b1a0fb20abc1e7045e14ac29485251a9a125c2528b530c4a0abc1f2815729560fdc2ce852b0a4e14946a98989130e38ac2948d4d0c6e1bac0e381c10dca122c8a58ccf09062b040e5864f0c96482c6558d5b1ab20764090838b26ba45dc42285031965120e24586371ab2471c27e85030a3205ac6ad830b09ea34120e5c5250a5614a46a685271aa6122c8a58ccf0b3a18dc37586e51ab24d7441e883f0f3a208c8c1829f0396062467682a1195619546ad84a706f2140c35e41cb9312261c715850109fa47dc281851906c6356c67683790d79055e24b81e70a56149c2928d531312261c2948d4d0c4a0abc1f28e2b07ce08bc24581cb0812055c56091cb00fe1bcc3818a230c2e490a0e5c4a3079e13f40c3c1872581055e29485250a56079c6a682af0a4e354c245862507ce12945a98989130e0704372840902ae061c0c4818319da009c03d8035094e288c28185191ab6120c5cf41578a52149429581e71a9a0abc2938d531ab2055c96d87030de6482c245914b199e188c24b8989130e18941f28e2b094a2d4c11784fd0a0214648fb8d5b0cb2185c31382db1aae50b426b876282af149429581e70a52353415785271aa6122c8a58ccf0c46125c4c489870c4a0f9471583e7094a2d4c11786370dd607040e586e503b2050427e85010a06128c28c84092276356c02f86270d0a120c35c88530eb61e7c0ab918302420a7c655836305b61d8e67683791c491a1601a8dc28c4f386421d8e1c8c4b14ac29281e71a5214940f3852b092e26244c385291a9a149c6a98625079e3812312c52503ce14ac24b8989130e14a46a685271aa61004312807d1c09189624b81e70a56149c2928d531312261c1ff84010a5235349458ccf0b3a08bc31b86eb0dca2b046ac935d107e208c2458e05006a129c28185191ab6120c35c462386322f6a241c443090512960f3852b0a4e14946a9851b094913ce09e91b6894b366424b852b0a4a079c4c489870a5235342938d53094a451c01c93611c0a0f9471544a58a5614940f385271aa605fc24b8989130e14a46a681b127aa081450a92031c564d8224bc4a5045e15e42a581e7230a125c11785791b8d125e6df8483887636ba22fc7630d790abe0f3852b0a4a34a20f3c2af045e15e40f386f30c460f5c27986f108be366427491cb26c2195c24b445f894a0abe0f386f30c464f8c27982af07ae120c37a86f10a4a122c6eb845e8c4714a4292862513262654279848303ce189c65684130aca38bc6b2872303ce189c27986f1045e188c6e994488c4708bc31384f31bf2188a313c6250a5214944c9899509e6120c0f386f50de208bc251849f08be104c2b28d3103ce1bd4294852507c2119c1ff80dd0b5a382a312c4f303ce08bc37581c70a5214942bc85751a6210246cc8d950d9635a432b851b1ace32bc6d58b5b0716475c090885715921d8403f93851451188e292930f0a522d6c7138d6889eb0e1426644f383ce149c29485251ac20f5c69c44cd8d7a4b4caee4483890608bc31381e70dea1bcc29385290a4a3584266845a890708bc31381e70de2120c9bb84fd28920764117864b0c9e14a4292920b1ad22d6c657851707160e6c711448383ce08bc28186cb0a36193c241868507ae125e2928dab16962adc0908ca489071bac0e381c10a5214946b48b5b195e359c1c591d710ae1d84b05819c88bf11844d0877288b739b423341e7845e120c0f386270c46116c73a83df1c2a36a4264445b845e079c31384830a46248c22d899e83cf079c252822f03ce15d48d585510a96152427a845f0906148c29284e909e213bc4cf849713420f7c6c58d410e0a130c28d865708f607ac6d58b4b194a28641038121156d079e24184f509e6148c29281e70916267c1ef897889e70f1c1e283c31c59079e70b82af1b6a38ac2b284130ee6079c279870a89eb117c241822f0a4e149424f84cd133d117e24185270a4a117c2668483045e374c4cf44cd87be34e222fc48308be122c64f445f890613d40ed845f197a133227ac413090608bc6c684f50df61bf4312846707be362c00a855107a236126c5c3c5045e15942bc8d8489eb120c6c583df08ce122c27a4d8b8a4608bc2418d8b1b1a104c1e28dcb0aca15e46cc4dcb802a15441e88d989b17189c27e81d903ba37a4b374483845e149c29485251ac226544c98dcb090635a432586990ca2385c65484130aca38842928529132a264c11784831ad2194432585271ac2372c34c8e171952104c2b2852303b6079c22e84fd28ea37bc25083fe890714a42928dcb0a4e35841178d8b193e12842414d8b8a4a))))) (q (q (q (ReplayFast.packedGroup 6 0xc0437d8d648aaf58143fd85631d5e21ac2a796050aae16d2435d035118a20be11a8f9e8ff73abcb0283c3078e4d3c4ba87fb078220bc4358333002e221c4c081f90e3619741db87b7108255c433f486bac0a3f6c417c8c50a9e155c1e183c5046e406480790350b6640948dc896e905312ac36884a68ff7581448c87fb002e0c7c46247fb878e0f04ab883c7205e0f1480c89190ff6005c1b3882909c224f2414ce5112f51fee81c83c70abe153c1e08fef094e1b4432c47d983f21a02306c1f90656586a10fc587043d11a637d86d4889b141498644318a3e4da200bc431002e0f0c1e295d2802f005c4b5844d12b61464964444dab52254c4af801712d611a44838505081a4bd498687d90fae24e43fd8803089a22b4983823f27fd113641786df1c5910c623482990862257c435844d03fe11a448383c5078e239c05992e323421d1412087d712724bd491c444d88fa11cc4b18431a372254a00bc0170bba239a00bc60d12c6005c8dc95a8802f257c3068963002e22b42188cbb12b60f148dc936912a510c64af85110c1a258c2348907105210c405591b912a64bd420687d90faa1132218c95f07820f14218888312cd255e97e853c9053005c456851b12b518364af924f0a0648fc6dc8469120e179c38989570c1a20a441186b90c6e4812927c95f002e22b465d895b0a0e48fc8798db987860f142388db8a47f11a448385e710d607fc23e924e92af0f141e3868b247d220e26784d512ae49344414017831a005a8dcc3c3078a46d26dcd5d312a511a62348017804a0f0400b83c5018e3bca234d2690522239c96d896b12c611a44a983c5078e36e4727895b0bae0f149744db991ce25ac4b187110bca24e41bb846d1b7246e4414895b104632ec28192d2a5b749a41e28f3f12b6239c23489530522258c2ec92e8a5ab0bd4116497789a24b3249ec3c5078e24f47278976a5a7175c9c352cb87825602964c3c5078e5062960c5e52c2d49a601283c1002e0f140618ef28fb714143ed524d87860f1c921c13d098d11a62ff8468a47f24e434492399c9e256a234c3c3078a039c23451fb83b207440d951b58be6118265dc17f197546869b392cb25d93ece0738fb2a32f080c0d95103a8aa459408c9140a0bf3e2c82f82c92205462e28894baa3074b7c171515584064cc2873d12f1e09438e198832d155d3f3ea5194a09eb7004c00881a503150b1e7e78f6f058e3d6a7e7c2c505a23f3a86ccca509aa2a2a86bd52715d1433e153833ca197165433593b6839705cc2898375016e072a5ccc5051731430e0528422a0ef17cc5a24ba18a2a54141c2942f0f692e2e5c58ba108823cba82ed5271385415eadc954c9eab0ca45c9415987160562672c66b19c9348617c95188c6b1bc431a4cf59fd21d8a598cd211eaa2cc41c28cf49eab0dac9b54f4b93e652a46354f4788763d0e2148ffa993f2e7c3398c9e9e6f152c9ef4f35883a3bca799ce19023a452a748c42f20ed3a2e04f80a10b9d105e07084169d13587c8038569200939fe81a8675207139eea6f8a7a9ceb0eb406f80a503d539c65778af309aa28da736d0fb225e4172734c48f09552ca6b438b289cbf172c1af4b9f973e3d545cf8e5f1e8d395e21d8e569cbf2e7c21d8f329caf10a48614e5389d21482726c52109d212aa724c46f1a090f961e183e52aa2159271ec46f17b538ee26a8a609c73037406b841e9c6b3f7c3398fe2971710e45c549d593ae0c5c4ea4417882e1dca719c5f32bb138be06e8e2889cb05d42724e2d83ea142429e4e278b1e388a644c31b191138960ff953a9c4704eca7b4e21a472001270ecb7d13d6019c5384e198cd654d270ac3df1c0537e635183629023010440847638ec64762408c23127791906a9c89ea8ba320842d545458b9213bc2104543814e173412c40ad80321072018c4ef2a9d002e2588583077619cc30e8031001600241ee87cf0e521f3440c881b1022174432040318c3a160c2b784b10ce6121c3f287e30e5620d4a0b400d82a204341df8031008612c46fc85450a860f743e987590e7e003409280ad00d137e60a8810d0062010c25884871bf21fa2705c3bf008612c400687e9090d37e63ac873f024a02c40344def83c2074c03e81669bd344940794dd786d649f21f5c5f307d6119a272c1f50a125a5499384e484bb0954070825c9ba70c549884dcf894606ca6e5d39d2b8e54445954dc787520e726e1c5550a9a16d2150c2a120ad36fe29792f69b6b4bbc15f447588ea49ea3fec0b726451f6e206869302ee4b2427387fd037e1f6c22b4daf895a51dc2554dab8c3a04349d04da9850e461a6ccc4c307e936562ec924c81f308140d940f381e606fc07c4d8b874a04c43a04d8588ee48fa6b3c0d315ae11b456040d388d6034a6b2c1d906bd358638a81750a1e4c8a676c0cf2711333e332830706120aac19e44e78a7a4c9c2734cbd846208d4341460b8452089c2a9948c86e711f430591b4855f0dcc1574cb384aa027cad84caf865a45b2656c6fd0e0e1bd4a3a9180993f327c7ab8f3708763d2a0adc15b03f249a2655c441087e3cd264fcc9f087a112487d4c9fa1b2110c8674b9f973e10f422490f6973f435c22190ca96b71c0c32383068c4b10ec3124ab1887a11248154aaba32e110c21d8f2e94530cb455549a195ba0cac68f4993a1ee) (q (ReplayFast.packedGroup 6 0x1c4c198865d228a4d2c35a9244913b084c7d648998626484c498486d84623e7a434c89d09aa26b2432c561042a15442ae82110ab238643a7833311311d3e10a82111c3215842a8855d0ab2484c44c46f584663e92152c6552d2104b6434812d0dea0a94436874f08e62192436c8790522231c23888d0854b1bd40968869054a219414880db0f3622d445e88d10bbe1bf4100886d11720da4457c5d924f521b6462890d1e5e23341b288a10a124b3a152c2a5025a22f2152c2a510d204b437a874f019e1c8410988b506d2243c95c42a5825a21a41528365121a22e2152c869025a1bd4152874f019e1c8410a8211042649bc95c87bb0156202c43685f511720a3c46281db119a59ac6c388d690db084ca8088f88e9f21e446342a583fe21e410a874f259e0a9449f88c5130a142428388af19e2263a152cced08960a923a7c87906ca243449f88df042621b43a788d984c23ed2436c21304be3ed237ac8cf025b21a410a8211042604b42fa828f0196076c0f0886d1356236447a895d03fa36843a587b90dea26a4b35894706d20ebc1858313060224c26d0c21301ea243e055950091b326ac4368211042621a409685f5051e032c0ff890f0e422364431853d2c92202402f926091b30a441098023002a236405f95010a26229246cc5030422084c2fa828f0e42032c46c81d303b615842a8855d0ab2368443b8f39257202ac9444f3986ca465a6d0c2132a0202ac95c8a2b86ca06ca487c869025a0a44109886d121e238a4d5c86d10d204b414888670426243eb47950092030e0c437c511259d21b6434812d05222404437829110f211ac4364903872a465a480c86910f211e423789868fb759ac1cb46f58e2a59a225bc7230c2d04b643486f5096e1f6c09682132d1e540447a412d90d21bd425b87db134621e44c385e506ca1574011841f12ba3cec47a830b02591f6e1b2855d10f2008c20f82110ab20a7406d879b0bbe1f6c08096212c8a40ac0d691811b42240a3edc2132a0223e447192cf040249ec219844b1e711bd643488790dea262c23589a28deb21a443c8f2a896f005c434890d0aba21e4011841f0ac2154410885590426005414e80db0f361c0c2ef84b72c8a0404779950107a20fe447688f911c623d446f807f204a1c7c51587db267623ca25bc869053a036c3cd86fd0dea24342ac91810daa40ac48088f9121e12dc4d54f3b8422593479d810127563bca79dd02904223f641198f9c92ab257444084d112a903de06780f685873f1c7ec82c31ecd20ceb08883328793cbe10a821328f538b65158fee915b07e419588ac9b7336e4452836b11bd36e61b483811151334e1098556933b07f4b0d4913842a084410981d903b65672488c8e312d20ddc49b490f91f225841b48948921b0854109835b06ba076c37e879a9217588c74b490983c20a3a482c68b0a1610349584903920223e42ee89aa920317642ea88fe91b30cac9b7487981ce17fc3cd4869852a21e44348db890f321a4480890512224b3cb10968f1222008c2ae85110a0a244c48784bd083e3cfa434c0171202236448285610aa215742ac88692c425a3c488820108d6242c71784bd19a6244c46285dd0a222674481486992222364109847908d621a4484890b29064a341ef8879121a134445d4db991b2358610995009977084c45d49a7840249ea4c8d62105d1240646c890506d20e0c1bd890312262644480499d8d164b624ccc4770a264b3a4cac7110bae1aea462c1891189264610a82130722486a2fcc5f9051d1b0e2d289628d831b0c36f86c0930307d428a8bd092f70ac41b14975802e4a4c05e931292df1c64a58496b802e040498147ad82ee1a4c1a4826d0f0a1eb24b3c35f06b6172ca1c4963840211c42f288ac8a9f13442a7495f85020a524adcd451696143c69c4953872606ca49ec0331279250e019810d127b511c1e54939806e021248ec72101ed23c6290814c91cf3c8c7bc90a8919707d40f981f1141d231610a82130d4a0d8a458c0e701ba0a4a1ebc3d7235522b638f9444825b176409647678e421d9a252c587021a129223ac3a708e9226e32f83170cfd1ff60ba850d07021ff244ac1f92c35221e235844c90d71f8c9ca47678ece57b240ec1fb248d1fee23892c08f2b1954255455f8ad64f9440e4557acce3ad22a7c1331cdd1336192833104d50f160fd953c87830cb4a934025871e4c5200bc017004a0f041e2855722a61fea23ac5eb28090f1e1879594854b179423a4017a5960a9498f82a5002e0f1c266889509a6269a266c4cf09a2226a1e3c86b24d10f0e1c28d60854b0a941e083c3080222b40129152854b49344628886802f005c45680ab0a060a9448e89950e42266419184cd11620f1c99088e7133913362af854f0a3e1e521e3c37f0c7a0c8c38d83c5078e07cc99084cd02e205d4343850113210a964ca87210402140c1e283c7240a266431b8655133a232c19688f111620e14266868b0d120a92478c32d0e420804281851b13221a24266838311e1044e31081129233080c0d7890783b205a2473c1750a322642462c97b09aa2602456c3c1078a3bca435c07f2c091e561e083c710d50a964a18e4f1321092e0ef870a8227044c1a082a50f2a092a441c17d06b51fee99f87fb217e10dc797486b8cb212aa3fdc42f08923cea2b1c2a70606) (ReplayFast.packedGroup 6 0x55e1088157047a09cc3c582050dde11940d6893b9d6210fcb1346ef84223a7c10a833b1c3200742ac83f5080d055e3c58157068a09cc09683a7042a00742a882110ab216d474f830b06760cf470c838f07e6520c4a7898312f225b44bf897312761c6c8b685eb0ddd24fe2a6893e8d870cb436149698e1232b24b0c69926852566a40827292a306044bd494d8b2a36621f5c0e507d51b9609c96988c4708043114183827e1b92038c18300e1105e2fb84169293055c730494782ae386a4a2c1571be9038e00b8271025a038a4a0c3a523e124fe2aa958e926f0c44a73458983f6162248fc3c91da5246e2fa91629223591c701419f83f2067a47ec5c722ad23ae19794ee918f0cbca7d48ab871a46b244cc511256521a60f791708f0f1c6caad46bfa746059a11ec869047a1e2c218834504e6084c35f88bb035a226481946bf88621e2c1a285330a6a231c139836512d23ce42ee86bf0f0e22aa463c78b068a10c4139836524de1ed43c188ab08d617744c789ad0be63854267899a91570814139836502ce4e8c055826e91071bec1844869847a1e2c21883450422220c45588690bba59cc19e88b390ca0cea455c27306ca47e444cc899087210fca4183f721a5220e102827308d625442f984651c2a06b44aa88832b5625a244cc46b0a22263a11ec8ab0b3a10c4102834504e604b410a82111352257444c87b70f661dd43c488b3130e4bb492582410432251c4988f2f071e1bec48f8309063e4e8c02f823c916715442ac948308ca0fec2da48ab88620d1405589a90bba22ac3c287b912ba226613983650e2a2262455c27306ca09ba3c5c431068a1e2c4d485dd20551e2e218834504e61e2c0d6827306ca008c108902722a65924b268883297222ac096821504263f1c7b38fb51d5a40b40a88241005a46c2455c2730ac2154416d8658910714444b4478b9ac210c647a827306ca10c43c5926f11c51e2e09682150422386446e82190ac215442ae85590f661e2492588ed0be638544754431886209cc1b2812d11de237410c81350cc2238c93783132a361eda218c8e3068a1b7c139836523f2144447f434584e60d9409683451c5a12f4218824111c623d4476820124de1c842f580d50f7609d4405821911ba1b7c235853e8dbf08541088e1911de23d42b085510aba156426788fc886338b425e821519e209cc1b2812d042224dc4a3893f040217ac06a82750432249470c8941086245bc267894a8863085467888c6868b04b41388293042a33c4139839506ca04b425e83450dbe10c447192b711d910c6139821519e212f41ca834508621b7e1398365025a251c4ae8987063e4bb43c587890f521ecc44c83af0dbe4a82218c4bd04e60d94096821308622544976878b0f06099c055846b2a0110c6139836524ed0d161398365025a247c48b92b7123509ce096834508623cec44182731b0e22ac25e8e2c9157220c139855d0046107c79f8431025a23b4479888711e9227623b92ce886338b410a82131106486c2188949068a237c2ec8ff488630854109888324360d1413980230aba12f44a3841f116624dc79f89450a0a4b3a1a2c273042a084c441921b1c5a10c4455834506d22274463c4bd11650d167168273110610c41a2895d097a11ac4a848b3928e11ac49f48ab84e6220c21888f51c5a11dc23588f9097a23b2218c431042a084c441921b11be22ac1a08fc69157084c7da4431886211362ec902a886308541098883243622ac218812d042625241208fb4886322ac13988831c5a0854109921b0046157425e841f1e7e11344a3893f08622512455c273110638b410a8213243604b4011855d11be23e447a84bd083e22ac476444d825a0da44ae8951089a2562455cf3f089a23ca454c0dd0ee522764a48477128d0d164b0847712b909fe281942a84eb49bc8c7827c84e722a413982150426220c90d8db911c509ce45488f5114a07d410a82131106486c46f8173113a085410988832436237c7e18345025a08447ca827304ea22ac46e88e30a4a04b41d3821504221c8493787bb0f66073413f8812915733b409648a9913a22cc10a82131106486c096824111520e0449b489d9156085410988832436227447148ab842a084c441921b115624dc44ecdb9113922ae45583750426588405b8f06915708541098883243622ac6dc8fac9167084c4c84883916626ac2ee8ff5116626ac10a821307060e344888883115522ce4d58215042625a446383690702253444188b2918f26ac09688d7130a086449a88c7129a3cee120889c9e731a1c344868b2b450a861b3830d054138b60968271052536860bf851b251126ae4d5812d04e215842a8855d0422156447188ff116a237c47a871506da49bc3d987891b0e0a4c79c924b11da520c8248da107be23aa6d0c01d042215641f98e2d16220fdc6d08ff49c5b005c00e855907e615842a8855d00fe38b279cc2131f5a0854108812d0432237470c88ef11ea14942b085510aba156413a938b0cba23f213fc65b04fd255e23c8956913308541089117076249bc0fc830b119e22644484da18876411a6c3c12d04e20a524d5c8ff042a084c1ad817d114a26ac1c288e2935704b44d5898519db086445a49ab918e23724c2c2111f29243e0f992d8921b0984b1f48c7842a0844109835d06b61beca9048b98266))) (q (ReplayFast.packedGroup 6 0x45fa3a2c8dd03611b8e0be895281eb03d437192f90e8924be93291b6915f1794457492d901e1ef4a7a492b85ea19b2494cff705923f0a493c0e5004d14761ca817f0a3a465a492c381259d245e05e949a922b080c0ec81af11ff02ec05e83c691f7146c0bf919691ef1c542ee8383296d23d60ba92312a06541a479cf111fd25a32477c57700720fdc1e84663898a4a2c33182ba8ed3465404e803924b6030c8c9851b01f10006000800902510f6e3b483da8913043424447d18ab215442da4791802a22f2295c1df0a551a163c88846843f1f4410f406d805a01b22c8c5912b99125624a8629023d005e00b868491db005c70948eb802e38aa474c0171c09238e00b8dcc830f005c0c3468d802e1a3246fc0172321237600b931291b7005c96148a7802e51aa452c0172bd5222600b95f482cb005c0b24881802e385a43fc0171b3521de00b938090eb005c9b84867802e4dca3c5c01726e91d3e00b935e8dbf005c8e94565802e48522afc0172291032600b80c889d7005c88f43c7802e44720a2c0170289009e00b80268787005c2b243199f523c12187c1330e4225da0abc62f09d6126a00ac12d04e20a4c00a808b02ae0c4c471415781161d3c1878319002a09cc1b2812d04e20a544718157114e229400f81f3075e1edc3d9879f0f124d9492588ef11da3854474431984e60d941c78391118a229447f88f311c607cc94c850f07864b5c3dd87b1086e49aa187c0150e9e022c1398365025a09c446d830f052a0a4c4718157114a07cc1d787b70f661e7c3c483c7249623bc476948307be23a200ac74f0116085400e8211002a237418c88db0dbe22049098875064a361c3c58867010221da18cc08b0422085446e8e1911de04b4138831911f6361c2af829290ef019c75b455f81160cc443b88df09a6197409982c10e9e09cc1b2812d042a08440ab88a7114a238c35481ef02e61c6c47588c70762018c3db87bb0caa3e447d387ed278e187c2af93fc90ef134c13985610aa215742ac838f0722229447f88e32a4e23da3a7c88910fe04b410c808b04e60d9410a8211063238b446e874f11c6219418088fb025e4e8c02f88c6863315842a8855d0ab2237418c8876914f09cc0ab839c911725fc4bc84cf12e5222609682190116085410888dd1c3223bc36f921310ea23ec26684d31fb51e2e0ab878a90fb16947ef478b872e09ca36fc08b04e60d94096827106160a5414988e311f6055c38d8397114a0ec446281f30f7623cc40588f50dbe14245e8474f8116084410a812d0432237470c88ef063221d4099827306ca0c2c47188fb10ca07e4463865d046a53b218cc21504220ccc909408b825a09c401180151c5a0a540ab80c7025a022c716874f06320844109878b043222ca3c5c333061609cc1b2812d0f1624cc493871b07621ecc3c492ed12564a34494408b842204b404582191f260c4c18d896481170c6410a8211242638b43a782130f163e3c045807f12511e2e1398365025a0904492887d071e2314453892f1116249a3a7c12d04e20a4c18c821504221d3c9098273025a09c4109878b111225ec1208915124a0a540ab839f238a59aa48ac12d042208641878f9291131e2c18c821504221d3c909810111120c7c18789268f170c6410a82110e9e484c48a878b122d22ce77489311f491d3e109821504e604b41388293052a055c1cb839f2cd6076418c82070aa215643a785b500fe059a3a7c01704e604b41388293052a055c1cb839f0e4615842a886172b120cda218d3a909590c66716892d08620cf445981010e9e0c6444448b39c5a10c419e88b312a925ee108821301163e3a4aac2112ce6084c6698889046224d6774893184c63e3a496ccbb116704b41388023002a24b2218c431116632ec43fc12d04e20a5414981572c4121f61398925072224d243dc10b0c3e194a218c12d0422084c43d8f931f1e090443f84310f160cac43e487b825a09c4149829502ae09cc10c887b07222314440843110fa229c49a892f06560f0c0558888910304b4138821504221564109888090f704b410c8271052a0a4c0ab82150046084400a89311c320c0443d80c72745022e1098fab0462022a43dc12d04e20a4c080887a926304b41098431124a21f4120832b1f5524b614a8157018d21ee10988bb10ca2554496833b0f1520be81a882f1d5d0c6618c887d064a245218cc319061e21ea496c87d125a1344498495dac7e3a824a5c01f096d224628792d6911707cc28783c304c64b5a3aec1f90eb921fe0968271042a08442ac82130602561c0ec86fb06c6252c198887e9113084c13c48818602561c0ec86fb06c51e2e096821104320c4c7c94431825a0844493888104320c647c9434580fe4ea211ed6932845055e2188345002a00740ab823d010e1e2c2b082150aa215741088559042604044bd83f91176520c4448891135225744d2832f0bba222c7f089839c320cea444c46b131a1354444497b842625b6313843b1a31220e6ec8e070466377a11ec15700fe0854108823d2426220a4a7cf011f76098c81f4883825a08445d1892904323e4a11ec55102ae01fc2ac85b508620d14139821302c208f416d93a9020222ec64f897e84970774125423d842a084419b888312b1055e0ab8273035a1e2c108893b0aa2156411e85b482af055c377d3a3236d) (q (ReplayFast.packedGroup 6 0x470a37fc00b22c11bde00592ee8d73002c666466f80164cc208bc00b022d06f600581bc8c8b002c64a45ab8016480229ec00b10a114c600591ea8a5f002c767452d8016459a291c00b0e1507ae00581ea8967002c31594b4894b0e54a1b4483806a50ca208cfe922250fb6005895307e10f562b58645103e16aa0f4c2db073d002e0058df70876109472a800b1bee10f421d93c11b81075e30e84a482230864979409596be1354521403d89aa3442005cdeb007a517404a93ab1586075c0888e671c6e39940f48e5b0ad6002a0f4c66f1bd504460eb8deb007a4eac37b80950e0e185c56185310222181c74a867303cb57e4b2a411183ae37ac01e93ab0dee02543838617158651742978531159635743398e431d2a10a472c93c128b607a42588e78821f133c63e8219199102562918dea807b37146c98dff19e20fb4087803d093e513c6518e0e807b364c04a8dff02aa043c6f5802d007a37ec71f810d246e04443a885411da612ca087cd93005a37fc04a8155007a33c41f6866f1bf64e4c3a887530e521f8c39c87f31022043c44741df83f61974a304095812a075e72e853d1b6e4f0472584291d0502566c98de10906079470b852f012a21ac566409583ae385c01e8cf107da1bfc0ef852d0a62224c6c78e0f1b8a37ac24f865505b60b5c0a883d507723b4c71f8adf1bca0d7c6ee8ac515a62b6444b8bab00821d443a98713182a2a741a085710e4e034439c81770d7210446cb809510b1224e678888f07d907962418cf107da0794447c4a31c1d07966f0848303ae07942698e17099e223c2968ad10a622b04449865d007a33c41f686ff03be363c7078dc51bd6127c32a82db05ae0f547698e3f15b637941af8ddd175601043a887530e1e2a6c1a0856d0e4e034439c81770cfa10446cb8095108d079670b852f03ca2b24435c1511b89079670b8cf107da14bc29884d5157e0794251846b1ccd07960eb803d19e20fb46c78e0f093e0b5c6fd8e3f1bba21ac3a841d7807a079429781d704d6059c54644838906378268cc4010b1a16c2241c52f03ca075c0b38b29067637d468c86370956360c01e8dc51bf63774016815105da38fc6ed87511b9a1ca45618e07090637b26c1c03d1b8a37ec01681511c7e1d443ab87e31072011c9da8ded09062b0a68cccf107da513c24e8ca39bba37146f581510ba11f9e2a685b08f9f328c6528671899e09aa337ccf1093a0fb22e8c5731b9114f62218e82822300f4408873b0e7e1d543e49393079615c46ea4045a4220c2201ece05008a04446ff853d0ba200f47078ded1b26398c6e2802d02a219bc5618e731a3208d433991e28cdf120c25545d18a7a37fc08880451c1e37b46c98e631b8a46bc715857d1586346411a86730ba219c229ecdff1c0a01147078df51bf612c429e87cf0fce19ba29ecdff1c0a37ec6cc8ddd0a7a39841608e07286a376a337d50f1b8914f670b81119b8a38140228111275612aa088c0450cde398416081112852376a088c045158639841608e0f1bfe19cc19e814b008a38146fd8dff09563914740404582220b0467883ed093e1b446e285230a7a26a456180451bf637fc6f580330ada0f2c3e087c90e521cfc7038ded0ce250ec2a494708ce337346c98d8700d914f66cc8ddc8a4733c425183ec8223044467883ed0a5a14c42518e0d1bd610bc2248df1232a36b2088ce0f1bca0b446e2410f9b06187467885231cc63b4c02191d1090e0f6426c80690ce2043c08880cf08e607fc907853c9c0b33c41f68481093e3812730ce611bc1366614f8dc528da0a7c67883ed1b32128c6f58eb71b5a10f46fb49bd937e26f426789c09d6f33c41f686d10a5a06b42904d978082365c0344e619bfe33c41f68e61093e3c1c75b8ed30a6208cc1188ac31bf6364c25894ab1bd93c1e75b831f064a0c2c0f2852f03ae05a45524ed39bf612c47314eb7861607946ff81d702d214bc5944e619c1e0b3c6e24e459c0e5a848e84dc9859248aa6cbc0ef1bed363e6cb8033005e363a6cbcdc9005a365a71fcdfb27d23712715c52f0a6238862c683f49c3712c470393cf2729295e52b8325063e2a8252bca5706422ef270bc1e503ae059a69ece3f1a79384e0198e209c0f12c48ae4e058a5a14bc6cc91a31bf534de2678d369beb187430f8dfb289e37726e6c2351b25261e0fc898684eb03542f582749b7304046d8c03527e602126cdc01901092076099881c9b333714337c66f1c1d361e02080431cc5358600793f2935b010c4d64d198ad6383a678ccf11a3210fc2198e449a3339542138e6499e314b4298919519e237042208e6499e310fc2258db099db0c1c1848333057928f628888628f8f1f1c51e836d147d071e16d81c699cb11b4abf4b2d80220064051808102c62cb263bc03518ed334e6728cbb9e224a2a589cb13195b32b456284cf157d32b62689462962735345898ac0993f069c89f49ad8962054408684d90fe21ca43f193d293570afc15d82d52859198e3318141098d26a62ba9470934b0624352942d06be150c4cdc1b91c9d26463438362931f501c184486f88f221ba4c6c2632085261e099914c930b134caa2497f8406241c944497b82fe05324bcc50f11e925de24584c6843f04c4099821e92e7005445a4965802a233a4aac3c702cd254e02c934892671c7493f49318162) (ReplayFast.packedGroup 6 0x4c7e56a95aca6373bbc1328fd087db508ca6a83ec8223103408853158af20f42989c0a3004d4c4611b894ea61b5024780530397ea584c5e552fd814621d2968c4ad1c9a0e4496852f991761bac69a52f79c325a3494551e98756095c44985cb23d1293e5278a550646298a97ad035046e3aba979c229044e15249ed4c8992a609ac1968c88975b2eb45e5831717f54bbe588962704ca242a974d58329d5372e96d8dcaa5cb055c25552e38b1619b296fc223004d2cd61b483831669292e3e38a4aa5b70e041c6837519c533aea4d90528d1f095c12a85530d1d33666758d0306ee336296ac7230da933ae1c1836919d54b4e42886f705c14b2e1bd838707122d0a964d3ed00dd4b0e25f84aaa56f07840e98168a56744f40b352b181465312950c55b1b494a46127834b0cca0c22946c5cf0785486e1cf921b073949fe102839ca4f7123c2634c87840a068405e87391e7512462488520950b2a146408c86a4ef485c9b6526d976a1a2c5fa52698e2e1a0a932c7190e1e35f2930c5732aee410a8aac3630d3e4552929c57510a21962927d1950b9d49361a581b91756173a923c8510c5612aa922c2a7073948fe04d94f9273148f62c6968a9b7f0ea4291852d1b7d48e638281e3099548ae2e788e2a41f1bec90750b5a16a224a90dc2d506c5485605d88dea41f173c3325205a9d22ae2900c6a529e147c601a94d3159947ae42c80c6a3d30bdc29151e380160fd28e9cc9d0c7a346a261c4c308ba07aa8e1c2b10f1546fe00583f2a373360c11351b1840a06c278cc6c91e3146be33285229b5b0e641598daca35b0e7400f8396a3430c1c18482d50679435e5e78bbd17b2435c5e950b184e204b40d080bd2161464628a944ca2e30ccc95e516f95ea2f2c5328bfb24da2fd28b3c5310459458e17a8522a2c3082419d82f303d5457688c81c723b1198e0dc86629a27344c68e4dbf8d3e0f0a333cdbf0cce0f0a188c3111a3540e67b495572071344e55784d11a2541ae661906b1a35455e0fd89b6a2ab1a8c1e150d98aa6436278cc6cf0a453c5678a86731e31453698b9456a29316441f846658cd219941e14a2d84e204b41d6824d06a20f1c0f549bd945a26f227fc8eb030e13fa8a2c0390185450e12d855b057d447e23b911ea24f1724291511f88f2289288ec24f0785442e6df91f6a1b3156c33650bf8cda148a85dc52306c61bdc33650b586a207aa353c6310d4d42c61d683c71b3141ae18e8aa8898701642615069813e03a266fcb3f06ea337a807d00f20d242ec33b90b0a0d319d433d90b4a0af080c0d75047a08e3c8a824c02f0ada4faa823d0a9086a42824e5c0b70166272a807d06b20d219cc832500b940a0ddc5094fb9a2763bca2ddc08d0b753eb604c80be9f5309cc39188a70da93e9e2cb92d49f3f5a7c8ec4811813a107c0638553232620427c8c0992ab93de6335814710b21d3a408c2171bb207ac27588109e7708b446e84eb03d53ce646e80f89dff076c0e981b2966f3ccc77f8b369e670e0c1c08b50927b06a40d181ea8013054492c893d0f92002439f806c9c87390c7b34eb39d660cf2797d49107020e0c57a4f07840644b277fc38d1a053b4e0b1816110b13b3e0b18eb782c207aa74cca31230e19bcad74e95808216149f74e83859e3fda740c859018539e646e81ea9ceb040c07d81ea88bf05d4344845e9ce73c0c2b48f009ccf0324369442391d6108a732c859004d398e1e3915884a7094c01343118622330a730d4c3180e302c18b826a9cbb0e7ca7e82de9cb70ea41c883530e4a1c2a72cd0d904d539560c384fc9c974a1c6f24dff9bfe4eb20a4c115029139169d682de9c870b3c81646b78d6e1ad487d4e3f8b6a0cf419d858b2ce11c0638084fe9c6f1bdc15d4e2b83620e7270fc6132b21108e2e484228a4f36d42da858b0a4d385e16d83369c1f195419b4e0da7c21fca702c8eb09fd37fe94191a29bf7406480b90211f36402c6fbc4b1021a18749e88e068783305c57b8c0b18220f045ba4df581fa07aa6f8d02703263be26f6cef52026098c7d84deb9f723bfc131903c9bcb313462284cf18912d2628a85071691378608b80269bbb06146edc181004d37561d487010da60e72261c4c31c3d373605284209b931ce4ad74dc5827e047a6e0c2190636450a6dbc4d124a936d61d5813b03d536b6a3e835c925b24b4a6c4d99840e036c0f5492992523d7a6cbc33323d12b1e26784d5158d364e95792912461363e071828e9b0f0a042a14d8380ae014c0f545f783b6464c88785f708cd348621e909e8c670474319940a99e315ac8934ccd820a07aa664c35503d5125e2368496996715cc91e4ca385920a8a400c801237e51e264acb651ca131f607391de98ef028c0f54c15982a312c2ea8c4e982b17642ee8d489757107c20e85c909f92e4e335814728863ccc013878b172306140f54b5f8e06165445483f095a32b44596cb2d02aa05447ae4b2d9d46054c74c4ad1ac6e3aba4a9d115172209ac18b8b928017002c4a94acd801631da2c8c00b0b212b260058b2c9587002cb3d4abf801639d254dc00b20ad2a360059154912f002c6904893801632ca447c00b1b6908be005822e8a4f002c293486b80164b9242cc00b2b7118ae005862a90a3002cb3748118016442a3f9c00b24a51ce600593248e17002ca3a47078016)))) (q (q (ReplayFast.packedGroup 6 0x4dbc45d82e508863c0477090e71dd9400607e81050df240042d581eb02c2021a800c7230de633ac7d7936f190f38c46434faf80e6219c7a1cddd07393bee22195009a2703f40829327006e150c13c83ed1df601fc45d928b1652177468990e312453bee379875f0df23cb471892a7027636d443f855321853bde705826508863faa705cef91c1310a477b4a8d9f9e20424a6c86519b201d43464811a00e3c0c21e902a8f2b08dc82445d387320e7c19e816115190ed6976918f07690fb65d1807f1091024e2a18ef280af10ec313400d801a02ac02b809304e61e4404588cf06ca1c841009272812700342e9809d00ae0fb404983fb1d6a0a447888fa500821af4803802f0c2a184c81b8e09205616bc0758811087240f49b9854507c61c1c3ca814b22d601a409d873f25c61f24428913520851e5608180fb165259cc19d833d05ee199473a841312ea148425987949023027470483fb0b5e16b41ef8f4308460764383916b0cd6212419d8fe08ba7024c02b902b0d7a401c212901e89eb0cec90791a083af040c2d694cd23c6185430985af0b5a533477d8e751b7e25340a2409380ae0034a4180fb0522040c8158e090126084494e800f1b06075c408901e83af109c7c8903c8127015c00681011c1240aca4183ed0b5e16b4049901f013a20348c2841d0e0e156c2ae84f500721002049cfa50416404c0808eb50b5e16b42128427200e40f401c84a30e7640dc24e90431eda3ef4818861d005a024c0eb44f5818e13d40bf8e7483af0434705405783ae015c1488f1080af075c10b8dd9001a520c2e98291253a003c02b8053020639d46fd94cd1f223d6c214843f20353d6e7da82611fd537ee10888108bb70cc41958b408ba7075c006809b24a600e407d8291020650949cc805709e319bc06341d787da16bc2d6800d09e200e41fe86bd29061cec0eb876924b602748c2841d101a06b42ad855d28924d842498027239e573c97181e30e0d075e0eb8429087e406c251849d1bf63d920ebc5d30bb63ab48068f9d1f6a40541dd80930866409c251849d205a3d9c811802d03ad1d5601c80c68e771854309829104264e9404d94392732156c6df84f51cea573c6ed44f5828a4d22278c3ed0b5a003407584f525b6379c9ae805f087e10ec21490031f5e3e5c7fd86130c2a0984020809d1fca15140d687072c42031c9c880291ec21004800815100d21cec3aa937307be4e048d2937d20b613c47ad91c725a20cf282dce7521760bdc1cb92e3111e0b04315905b10e54e06594924722d604ec9715373a6e63d0a9bed46f1c2e4dd609d916aa6e70274278841ca6bb13d4006843b02023a9a7a1c09d0b5e16b42118f42a69313ac971494d8206006401180bb10b20e744a688a70e0d494e006925307d942ee73a836305fa42ea96dc4f5052249662a18f469df7040c77d44f5801a03ac0808ead1ffa3e742b8802f00823d9c81284f524b1494e08084009e87040c3838efb9cea002c4a643ed801a51cc1f647d1a996401a277c331065634021f6c00d1bce1f44b3f83ed200e3beca6581030c265a7c7178439084240f42778db324a53bee00683ed200e1f44b3f948329950fb60068de70fa23becb3f8613020610ec7d782611e860fb4b4f8e2f087e108480184f109de494e261870687db16347f281031bce0fb27a1c00d0fa210eca418f432cfe46128ddc39f073a414616a92009f1f3eac1308fd09e133e3c1308f94990f537427591a08fa33bec14887d1001a03ec0818de71f6a40ac7fe82611fd6321c2b8967f1e12163407581010c2618547568f9d00824144816802f020659fc1f6969f1c5e4094210913527ce1f24b26873f00d2052c19d89211a693c26a418f08a0a315d42da870b0d8e494c16d964d27cd3c268c295e0990f163c8ee929d001e00640a18c8723d53beeb3f800d052250e2690c86505d133ae04588c2966b0f1c0b4496d9a423ca2432d2db166a2cac1bb8b428a4f149c13282611e11149e791826320a1025669a923d0b69003629393a322d64d742938dbd11764a4c8c693a30c2a184c1488ceb0b5a16bc8dd833d10ca25b435e94831bda4a2c1e7800d253a0bd439c85231b7e229c04a400d867a21942ab9293231a4e8ca808ccf26920f0c2e4852305e20d8c97c8107040a025432a9207093a3bec7819031001a3db277dc4431df63bb470d8ee8a5f3035c3c5841d092637124b6c96d2a0146ee148935d0a4e54042ab88bb1b7a09e43758155165224d47889483162611ac998493584f2155c11889352ce533ae45d8d3525f2572c335833d1e22468418482a719d60ba26ded3a322d64dba293d3ab237601fc3e88291255203f408286150c2636f41d5813b0a4e36d443f8d9f0a5612cc2554dbda6ba54049d58627237601fcb3f80fd020a2e8c779843d0c4a10ec13c8db31b7a3ada9b8c4c30a4546ee9ae936f052203f408295010c2a184c8dd83fd12d902561ce82e91a8e4b6c8f384cf012946ee45d83ab255259fca6e821b1a6a4be4ae5866b028e452c70c8921067a1af42c6852303d60b5c1ac955f095a062c28f91baa6df212419d8278a6d7081c35f535f8c3e40b29aec291269f150c9a4d327268740ac99fcf03267710ac80f5327a64e4cea99ec5cb0a454cee8158ef9086e4052998d65d15514c9e21484431ded4c962a193219fb2) (q (ReplayFast.packedGroup 6 0xa430b87090bde00dc32380fd020a520c12f82e9267602dc22095bf0836217c7d2903d0946410c2ae84f102c20b549b78f6d1f9a0b9489788ba8abb09e411986750a362bca278c703067a0cdc03981611b6a0c2405288a4859f0a442a180b52685090e40880b5816a40342218ef482cb09e479683ec80af015ca8040b582ca0eec00682910052185c32385f10bde1bf43818fcf1a264d3412180b505820b6c16a930d0b063bec7758f051dda187c8f98835276a22ea121c03704f20fb445b95871e5a0f341e182ab1b59059600682910052185c2f79483264e150ca80843f083614646f540b58c8e03f408287090e060cf419b807900fe05846da82cf19d60c249a68867069a46b2014d483001a0a44301870d0de61be439180b5020200a480981651d6a13c42df903f20563ef4203858300720eec08180fb01561574b138dfb243a407c73a84510486168c69645bf815640fc7f08237080e15765de8bd317b208041c1927289e303ac20184f1077603ac744903f0b06401c7de90492c4e487473a824384864d747fa4243861602ac1b281a124a609bc7b6839f073a3f343c282c105b60cfc3dc904310f60ec41218c7889e340fc7f08795200d059608180fb0426026c9cc816509e250e42a99399047e100c1da8e992c4d0596a1c85532732026c11f8213112e589c1da840300721e640b28fe08053003405a81010e461be437994830522180c0148e7301d63aa42ae80391f62404413085691fce16fc7b1802d1d2a3e6490e92d08b7f403401c81031faa22dc32688591cea494c18281648abb403421d8ff88053180c006829129061bcc37886f90e4602d40808e7301d60eec93f80290dba15746de85bf24b210a480e8f650ad2160c01693eb01164d2473a81a124a60e7c1ce8fc505820b6c19f887b2041496607590291ece15a401693eb01164d2473a81a124a60e7c1ce82c105b60cfc92c455d807253348c28e750aba4d2236ec7690dba10a47ad4ea19d4209847525259877640a42b485830b7e3d9c816887b1f8d425e214843b212d00a6301800d0522520c3788723016a040437986f91ce649fc92c84031d124b6c21493730dba0274014935d08763f927ddd56b1f7500a667580eb1cea0d8490e8eab19b23e540148e951fe54dce301800d05221bcc37c8723016a0404a4186f11ce649fc20192591d124b6c2148ceb07764d2473a81a124a646ec1cf839d05820b6c19f93730b0646542df90211f8a21ec7b25373887640129a4c1d9243602ec05e8eaaa5b70eec07590291f6a3d6c7fe858320921704b1d8f67243a39d40d09253073e0e747e382c105b60cfc43d902ca43b0764179921ca4ff39cc075927f25b600e49a493731cea10a4a6687690db94dce07593490c9b101c01c810301f633ac9b9864d1d3e37ec5c65373974604ec27595cb269f10a404e9018a69340a47ec85690b0608dc964815520494b6e739927f080603ac96d93491cea4d3c9aecb3702fa33629a7d34f17460c1421d92531fc94d2607592db08064d249a7c43b1fa54d265d1813b2b9657ea96dd0291fb21e547fe527fa4fe0984750527fa4b200e47518ead1d4a22dc93f92d1a99a39d245bc7910116234c3af8317116d49fe93f84eb013a593a93fc8491b7a02741e352599d5a10ec753525383420d341ce4e73820603ec73993990a86026c109810301f636f4929925900723aac33791eaa4a74e6404d8213020603ec92984f10805494ea1c8553273208fc1da8e992c7513c601c8eab09e1427621d909c9d5713ac1e3833a9ce750e42a99399013608fc10988971d3e0ed420180390f3205942a19652971b10a47eb43b5979a2e345de8bd3076a2f626deceab08523ab244bc229112e561a0b2c16510911e661099587112e236a05ac7230df21bc400682910c0603ac05a93a3252636f43cc90bb207e37b4a8085571e06097c015842b1fea407c90d82050e72041c73993eb2c4e494c8c34e738ace15ac82182db28e251fa3cccdbd016a4a4c00682910de21c8c30180eb269e37b4a808557269a0eec2218e731dd63c0410685c10b0649fc17292d12cda0bb41b18eed07320b0416d8ee11e0a0a8c30f8798a5a344249f5527f8aae4a4c37c800d0522180c075936f243a052cade92c8a4a7154c71c4e95846a3a5290ec33b040e46e2519ca33243a00ac80d521d888640a277bd62f1d5536f605a93a3001a0a4437987230c0603ac77b8fe1217640fc6f68557262236f41828f0304be00ac7fa93eb0ace15ac82190e785b251c285dc54326853bde05a800d05221bcc37c87230c0603ac77b8ded0aae09e498890bb1ce63c042c192c902aa22ea85dc26300563eec80dc56927d53bde9d185430ba63bdc56a8305174648744244ad5869649fc44945d395aa3f6205aca8d001a0a4401b85d3016a406c2a1903f1cda01fc9b7833d11760b947c1cf8320b70ba4781825f84be3ef27c1d46f05aa3db4821912f1f9939b639186f120020ba466c932b166d36ae87b90251cda3e0a167c21300e605840f588930146376a05ac5d3151a0034148901b0a8640fca808279117619ec7818441016a40f4251849d20863db4818856b059e054c6d5501b8ba64d0a801ca5917be0cbc5df45d38522174c689c543264d174e006829129061c8c5468d13006e03f4a80934d0ba60b5416d900100fe) (ReplayFast.packedGroup 6 0xfc6b13903f1f4a16149648eb485473c2475082a31e8e5912151c06f0e6e20ec3b58e572051022e02b800d056600ac08180fb02020a440148f110116589c1f88039054602ec0d08e75225a0f1c46988cf1192133c81b42a3854600ac0068547052200a407d81030566015c1da810109e1151e02b802b08a304040b543f1801a00ac159805702020fc405d80bd034239d422883c687e30034014802b020203ec02b829102060acc1da82a307e213c69bc91c70566002c90d8e3329a10fc60068291005200ac02b8f110202022c1f792ab07e23f82151c00d052200a401580fb02060acc02b83b51e220404045962707de1c8c8d586170be2007c0358e7503420a8c95589531fc10ed604d9439216a444c2a9806a8117015c01581030202059c1da825f00ae003401581010052016471986170de21c8c045816a88a3102467543f188122e8a1dac0570056040c080937885671be4384861685470034015810301f60a440148f11096e252c8d692e9066d097e02b802b020603ec08082910052026ca1c91130aa605960b3806b80b204f41fa4057801a059419d82e50056040414880291e2203ac02b96271d6a40fc7d280410ed61dc439e806b005a3db202bc16506760b9402b829100523c44301825f054615a41598f09059f08d42c2876f0ed50ace0068165067a0cec02b802b07de0a440148f112b76468402c8e330c2e1bc4391808ba692022c2ee88d68547097c0068165067a0b0419d82e500ae00ac1f7829100523c440758fa300823eecadd91a128de0b5402c90411f963dac71982a3005a185c3cb86f10e461cf49a4808b00d5097e0068165067a0cec1858057005604041f7829100523c4475083652b76468409780591c66185c38686f10e464d243c8808b0a8e4b1c4384165801a00ac080829100523c4474f81651fc221247898b29206d0596006802b02020a440148f111d3e0fbc0b288491e260c1c02c85dd1c66185c391825797962fec1978a6482cb00340158101052200a4788860301d63a8c7ef85691f263a540168f5c80af0034015810301f604041f7829100523c449d29439273214f402b805904be42d4337833b04ad015e02b802b001a0a44a1c855301f6026c88993a50426040c08083ef00523c441fa81650566097c19d42b3801a0a4401593a50202084c04d80572872154c07d911300520fd40b28103216a237c1f7853d1e223c4c12bce9f10923cbc7e84165828a00e4204405780560034148943907de4e9429e855301f6026c889823f020604040148f1107e2016412f833b1d3e0ed2015c05726d6003402b802b07de0a440148f1100f201fc0b2800d005201fc83b861700f239b4015c2070d7e0a442a18e2f005201fc01583a90d1d015e02b800d059e0cec19e82e504ae40fc7c188ba84af0034167833b00ae0fbc14880291e220acc9d191a104ad0ace1488543059e0cec1d582b30051095e006829100523c441f7819b0756097c12b82050a7a21947fa42cf80ae003414880291e22114478982cf207e09e445d86f516510b3e00683ef052200a47888451060e4e8c1d582ce88a30a449b7884926490fbe379941c8127045c255405780ae024c1f7934d27461c0c2ae43ef81260a4402b85ef2a92041c1038029268a150c9d187031e22066c19d83ee8127015c2f98703052200a483b805100fe0fe4aec8093269a4dbc0a384f080af003430b86f300ae4e8c228934d0abb45ac278c29100523c448d0936e88a3015c9d1800d0c2e1c8c37c86f3052200a4788845109ae0c2456a92ef22d63c4412f819b040a21942ee916e89af4e8c8b5833a88a3003414880290c2e1bcc02b854327463c44183816d07df21242e942e98aa60fd202bc00d0c2e1bcc14880291e220ba49a6805707f200dc1f7405785d2015a1f7d00102c90ba6014800d0c2e1be414882cf8a860ace01583f91de5097e449819b860e433c184402b8052014407e81050522150c717949507de154c12c80a3225a5372014c19b202600340158101033600a430b8291020617bc38494830c06097c01c91851d6a40fc2c1902b203e11442139411207a1ca47c884a31036410c2b585a92c4e360cb03425f801a00ac0cd80290c2e17bca4187d12055090e84e90aa8337003401581010052185c148819b020617bc38494830c06090cb03800f1b06097ca6686dc84bf180c006802b020200a430b82910336520c2f782432c0e1c240818d83001e097c8c28f4684bf53347ad424381d6090c2b491851b7a097c74a802d1ece10a47b2425f9f3a10a47cd4243a052461405ac429203900ae1219013001a02d41219293274600a430b87090dfa0a4430180eb059e164cb0380190e7256d42ab903f1e0600ac12f82e9235a0d8c17682a705663f841cf891b2622159c9f542cf8776589c167903f2176155c0218f031f4a3ef401596971d2a1cdc2b584d720861284818810d1ed90b3e81f8eb52092401a121c0b5001a00a430b82910c0603ac1678ded2b6a0064b0390111dea15a475482431f310b3e301800d052200a430b80b525264e8c38486fd01d60b3c2c9960700321ce4ada8557269a4c348d6836305da09e4884931120350b3e301800d052202d407582cf0a86155c986966d2212406a167ce0b146659142148ef6848700ac74a40b5816a3c0c00680b504860b3c81f95010522))) (q (ReplayFast.packedGroup 6 0x1d946fe93708ecb37946f3912c8ba716741038723001a25cc148807f114e07540b393790e0e1b4c9d1865b25c6140c055855b11de174c29a94bb186e306461f8b7b17fa1c646e045358a6a1efcab045d398762c1c63685d3185514d629a8b15099e1d9258acc3f161620c461748ef80fe081c0b393a31c5e520cb4f88ef1b5d2ba64a581d695ab132452381d70e460c2c006897305220cf419d946f003e0b541d589530c2e1d742ce8ad50df6229c34b86c90d322ba4a418aeda4f2106c87690e90866436a574cf110b1a55541f94ad58da6148c281865b03be53b47288c6c8993075c1ca84c906792a8661994b918911326102800d12e616fc08088670a3e06c212fc5530ab619b429641d784be081c264800d12e60e741d48a8902ce4e8c0eb839f26f23794148921d05b60c2c56a84ad28e6496c7178aa095ab0c2c555c50309852a2610380fd00f23ebc75b48ff834239d2264c25f001a25cc54485bf027a081c0068973020201cc03c88ff0e8a1c14264849d1bcd2a2612f81d7001a25cc6f28dfd0b7e23fe10380fd10ce3ada2dfd1b711fe4e8a088cc0117063074629811118c5130e6198e511891097e261825f03ae0cec19e82d5052200344a98d351a4a0a4471794830a863c448dd8a8922f256bc2a983f289870cf416a833b04be075c14889531a6a00346928205075600344b9829101ba38bca418e111e2216fc0d084c310212a8693c96452cad25d628d841c89eb0b6c25643b587de321a12fc1d7001a25cc12f93ab006e0fbc643833a84bf04040eb830b0522003419e833b28de0b544a98d351716097ca418b2484bf5374028943107e638bc2a98dae83af075c12f83b509e91e966008c530bd61e921dac00d12e60a441da86130c2a16bc2d69375066e135c4ba8039299a48fc1ce8aab243525d610384d711fe059a1dac207001a25cc14882b329ae101c8b581e127460ed49a444f5867a0b5419d829109ea254e65d8e1889eb0cec1d5833d05aa097c0eb800d12e60a443ae89530c2618542d785ad0d7a13d41ce8dbf0df60bdc4ad8103007247aa4add2931312150c1b144f586760eac19e825f03ae00344b98291040a0e3c4ad91e90b26473c4ba84f501f62a8417b8e7489eb0cf416a83cf09e9254e006897305220fbca6b8953080d256e102800d12e60a4499780dd290638444778f1107de20423aec00d109d097e0eb800d12e60a4402f8105020203f403f807500f60cec9d5854707564a2ca4194d7109e0c2c4c4854304be486c0f591b1025e256c28187a10eba30fa4adc30b025e07644ad921b0a0646c23d2cc6f187630045c18c5b183a30ac38a82190f49075e0eb833d14670cdc48dc07f26e91c2697188eb0e0d13d69d1833b23421bec94984f52436081497c810683af28cc2d685af0c2a184c48d800d12e60a4420081d7040e4de40ea870902ce03ec1da88ff26920e74555c6fb1b7d075e148891b08023c4451985ad0b5e185430982db05aa00344b9833b075638644278aab001e0f8c0eb890c95570cec1d582911e220fd406e8e2f0a862a240818aa105ee1be473e4aa1820600344b98dbf10220e72544c33b25264e8c70891a10df6486a519c91b0811254e788833b234207849d18143269250e404d855322260fd248dc00d020201fc19d895307f64a2c48d41df909e30ec61b8c3f03be29ba4adc75d187630d4537846b25991d76728875c92a701fc00682d50676040414883ff1e22386448dc84f121b2aac81b475d8eba29e2277c4ef15420cb455d456b8ad63a52464d293231a041c8e191b8917f256c5a48b510a1234fa45bd1870032108a28acbd917a614545744701830e13ea0eec1dd0e0122960ec80a909d5225e9658b1707062c8243dc5050a262bb241dc27312ea06ca40dc375162d204605d80bd0f211f46197838314c91e6619796808f2f5a7c1fa455d8a2215721acc35902320afa3cac36907022c523c8c3ab09d6009c0f5811906111e167788feb08823fc23b8c1871b991dbe19d82bf05b91dae139807300f21a3239ec1310eb91cde15d947e8e134a4c8c6846523c5097e052825f004d1be625684ab034a13b429046dd8432492a347c39f073a193615391708ba71c6c41845bf801e133400545a397d614345774593a30e003c2668d828acf00641fa455d8a2e2bba266d4cd25250a8e26682a3063e0c9c55642a3854609aa2a3c0371d1905060a0927a89e308cc7cb42a386620cb45444275917e420421e8f1684bf23740c0839c8487086413a408b8bea191a02bcfaf1b6900ae1548dc480534454644400d80ae0034015810302020a440148f11011609cc121803907e2097cb138ff51e5e02ec4aa425f8116015c0a5800d0056040414880291e22180c075825f1e123a847dd856905450fc639186170dfa3ae2121c08b04e6015c0a5800d0056040c07d8101052200a4788860301d63a2412180bb017a0f1c337939907e23c247508fbb054708d42784243801a3a240458057029600ac080829100523c4430180eb0a8e0a8c12196271e5e3b2485c84f12099090e2a382a3001a3a240458057029600ac080829100523c4430180eb04be3c247508243121a2c42121cf2f048613c62c292c885470034744808b00ae052c159802b02020fbc14880291e22180c07587230a7a46ac30b9439003e0cdc8c282e50546) (q (ReplayFast.packedGroup 6 0x21d210fcc3317fe306c62482431885075e8c7924a8247101c7888b1080af075c006821f00ae2dec5ba8123170e1c6c19183b10f6e1ecc4208789099a164c31f859d29621a0c5bb865b255518fe0eb8057024600345c3859316f6087c5ba83230e360ec43d98789099a18fc5bb83ef255518fe0068b7b06461c6c1d887b71082197ca708b891706592c3b3800d08d6144c5bf84bd15c1164e103800d1706133c5c08b7d00fe4622091c00d043e015c5ba8b7b03ae180c0758a4d03f20c841d787b70f661e242668b870e360ed449b812319751336006829112de2dca091c71b064207e41d787b710821fb44c3934727fa58944c281230c7e4faa1dac00d09aa2e0a02bc05703ae220c0b5405783ae087c02b8883076a184c148873711924a742c7800f0286164c2668dc9040a0e7c1cb86ff0d3619ac17d875d12b523260068b211e26303a39bc00d1642220c10f80570c26075c4b9829123ba3224b2696730aee1af4221948318ce16b47ed884f02820f3c89c88e907861cdc0648eef0e76493a39bc00d12e60f0c3c5829123ba0e7c1cc82050d46041c39d87369107015c10f81d7001a0a44082810101fa4eac954891b00fe370c4418db52a12484a441ce6117b9015e0eb88c900ae081c148911115d9015e46481d7110603f4103800d12e60a4409d805716b612da441c8c900fe087c0eb800d1cc23f644418723235649e2441c00d1cc2220c03c807300fe03f41038973132e44b46f28fda9193246c0068b2103ae0a444418e9f1e22520c46487230c2e17c4b0385930032040cadf932091930a440eb821f123633ac74f8883073e0e64102817d29ae164c2a988c9287223fc17c836291930a4474f83ef040a0034590897327460c144648bdd079e23d2675ce9f044e08a457680190036154c2aa81cf040a096415d87db8fb60e7a48dc1d70202003459083ed9dde3f642218fe0876b37646ef82311b21087e0eb83b507da087c006859d0c26246c0b58a4c923700345c38b7b0e360cbc1d887b70f6621043c4891b16f925be10b8f112496520c5bf491b801a2e1c5bd832f0e3658945c0829116e638545c18b7f09aa492c4b782171235087e006821f16f932ee5c0891b9e262dda10fc2912552017c0068b8716f61c6c03f83fb1706293419784d5258e411410f907287db0ed40eb83ed12364eac2bb86bd242e520cb268c67801a49e25a4cdb515d3029443a4a75abca30fc1898c2092370fb41da81d705222ba448d8c2f14ea4774592491b95d2081c0eb938f0202246a574c3b503ae0a440068b2118ce32241d58b490b1e2ba25a4c00d03ae319c5a44c89a3ba2d22633cb21171704045ee43ed876a0fb49d581d702d60ed41f686bd290616bc0eb800d12e60a445908b8b0dd6303e3ae8fda97172c8435e93ab23ba5934b398fdb0852110c42783cf11d23f5c8ca8eee87db2e2c1f681d7181e30be1039110981f00345908b8b07560fb41da85ad03ae0a445a48ae995d2164a5c5c291076a47741f681d7001a05ac5a4cb21164b5934b398ad588762a868d28ebe87db075c006810100fe2c921dac00d15aa2df456a83ed1296075c148800d16920ed45c58e9f16423c44a41927911fa2a821dac00d12e6041407e803700ae0ed25a4cad507da252c0068b4909862e2e4a5813b1b2e0fbc34744c3964223f46278c490a22130a5a4c3ed129600344b9810501fa2d2402bc07900ad2d2608081d7001a2c965908bdc95ab0fb40eb8291001a2c945c38b8315aa133c3758b80964b2c940eb8e9f05223c442034b258522075c1f6807f02020034375875d15aa422c590cb21187e0cac53e4b21865a0cc45374b179806492c62b4aed9d3e220c11391b9001e1332574c10317b92b565c1964b0a22144c5c4839515c12aae39191aa932f23747a143ed9556075c148800d07da265c9798e9f16f9265e20383d31e223a7c5c18b7b170e2ddc937865f0f6e1fb44cb8a4d040e46240b68b81025e133c25d4997862e13547ed43ed85220034082938d006e0fb41e885490cae2b540b4813d1bca4edc7ed9483132e49e48778b8695ab003442488f591fa3f6a1f6c037020200344b9807f07f20fb47ed884f11ea44e41e6856491eb00344b9884f079a23a425b800d07de132c26281d90902128424e91b111ea441456a8f150ce6110c8414ad59e3a112c84848f5987e31d45858c671af223d2555c94b03ae2aac204816b001a21246278c33189a3124b04918a955704040eb891b87da2f7247ed609189923bea4192788f1b104c71747658f1a492a264d5c3099114c66ec85308ba730443388c0e89934ad42b241d795aa00340eb84c90ba60cdc1cb869b07521c8c18587650e0e1c2c335891b0b6a37942ba8aab0da51d9656a81d70992174c19b813b072e081c39182910c2e23f40b380fd0c8e4ba22e9c765001a075c2648ad515d20c2c00f82db06660e442e9967f040e1c8c477920722b61a645768de5027a4de491e94ce91df2c5436488ee962b1c140ea8dfd2956392a477d67f1b86081c4b985230e164b8c2da813d26f215dc08080fd10fe106c779476583ae132456a8ae90616007c16d83330722174cb3f87231c5e1d946ea915b0d32081c8bc8421234e02940b08e7c8ecb00340eb84c915aa2ba4a4186bd1c5e0374185801f05b60ccc1c885d32cfe081c39186c91b66) (ReplayFast.packedGroup 6 0xe1435a889b15f109f6390854f032a2c2c58686b5268d03560068b21052231b46008a790f1a1c6c0fc8e77076e314c3d985eb01aa1e2413e821704323c4c60e4403801a2c84097805706ca0a447288503036e04044088e9f1e220fc4201483b88d629ca408ce510ece015c1b2800d0a0606dc0808811265e220a3b2c51114fd1d060068b210522213c3758e7700d631b46008a79183a314c10c876526ad01ae8b687b30f121cf426a806b14cd1cf66018c2104322c5a1f5cc1106fa2c1a097c00d025e30cc006812f187600340978a6f187e0cec19e830b07d62bf43a08c370cd6051c23a8291001a2ff45378c3f00ae21a41bc8803184a1e240cd82171e22492c39e4741801a11d40c7c13303f61494148800d17fa0e9c02b88692322201c407818f0fda1d049fe80d507a61cf6a418c3487d700340978a6f067a0cec1d588df186e0fac23ac94b18810fae0068c3f0cba04cc10281fb09aa1c64292829117fa015c1b289731172017c477883b004a03e49978c2502e230d4345847482b729fc1b68a6c825f231c091812f067a015c006829107d6252c185815b0e79246ea9f8c6e8e7b25bc19d415b8a6a232402f81050202056c39e891b1ca10fae19e894b040a231c091833b025e0eac19e830b00ae0d94006897312b623bc408802507d649e43b39564930b0db4615496f916e4a2a4adc20506ca040439e8e510a0606da39ec73d18dd231e19e894b025e237c19d833d00ae0a44006853512b625bc463840692df0a4402b833b067a003429a895b12e6041407e807500f64a2c19d8147075607ac0c3866b06163c440cd8c951a8d256e4a982a71a8e13548f348df8676051c1d5805706ca00344b98205126e23bc0db80fb0176237c1f38406926f081407e807500f639e247acb03070a3182477c8ef252606ba477c0bb017a068c7558e7491931c6c38a8c74825f1d7419e830b001a04bc3c6876711ea2324477491b832a2bfa3c6c75d052200346368c0114f2316c3c6871b03f219741db87b70f661fb4420878927fa32f41e9924b2906314a47ac30b067a04bc203830b067a04bc464c75d118f0a4445bcf11105d220e235851118b12046102883a825f1d7402b8365001a017c080878d1ca2140c0db812f129614d23c6cc6d14f2316c38d81f90266476a097d16d0f6e1d6c728872102b604bc9a5473d86fe0e141b68c11160e4cd4615453594fe0e1451c44cd989e0e1457f41c386fe0df4586412f82660654581406b94e61b74535405780d600340e1812f00ae2e0c7f78b87040e133c9bc8b80838701ac0068a4d170e0ed429a412f801a01ac0e1800d00d629345c3812f00be00340358b7b065e0ed438d8737130a1cf43d98b8116ee1e242668f12825f0034035812f038701fc5be412f80be01ac0068b7b061629340fc83af0f661e2426687a700ae2e1c19d833d076a1c6c4638985025e070c5c0866b1c32066c14f82d716f20d1c343868b25aa2e22035c00d00d62044441878d185e29d2441c06b00ae00345908fd090230034408807f2bb601ac44193ab1715220e408807f001a576c408807900fe040403580570522418c786843d20c2046c953854907a12046080806b001a2c8440893ab17b92046080805700d600345908f0d20c60a4421e90610a8e046c9c6928b0eba41923d2cea504623e523c6c06b00ae3f423b4d0ad1e46112484c473b9fa23fcc11b8ea482373f447ca82331fe501ae39d806b0236015c103800d1fde4de46f2473b80d6048c29ac0571fdd048e00688fc80d7046c00689730522048c30986150b5e16b40358535042e477489e929d1bb20bd400c801b01b21c1c6df88eb0e76081c6da91b703151cee00689730522520c2d785ad042e37648ee82f50e0e22dc02b800d0c7e429c859842921451cde38d83b08a6b015c08d8de300d6048c0068fef0c7e081c920800d0c7e1004a4185ad0b5e184c185805712e60cdc26b80390ed21cec29a92870d071bec915453580ae1da401c80ab0b5a16bc30a8613001a25cc14891c70b7e56bc9c8868305c2259c251865509fe1e945b285348d071bdc44783c325c614b231fc33b2516213a035c1230d7a16b42d7811b00ae378c7f7863f040e490402b86130c2a16bc2d686bd0c7e081c0068973248e4de42df816707864b8c09b806b0f1a14f4478463f85223c44006897306760cf4427892107ce334c3358e190a7a0b5c256863f020603ec40885208c7f4a4ca4d85208247046c02b829102450f061e0826a843f00e47c8411b843e046ca4186832cfe4eac07e8101020a015c00689730c7e058458a887f03d6430c779411b843e1a0c2c685b50aea0a44a558e2f00a2368c9d592a90202041402b800d12e618fc03c811b066e08f61d58b9282370b8425580511b464ebc11e811b15d118fe47e863e8d074eac080805700fe0fec19d928b0eba18fe8538f25087a426a2c9c43b08863c7a10fc5932906015c00682910c7e087c9458de524f2429a31fc59300ae01fc19d928b0eba3fba2c9c05105223c440828057001a25cc2c9833d066e01fc03c83ab1fde2e4c6f245938b260a4407e810500ae00344b98de31fde23f46f28333225a087c71780a510ea046c1f791ca8b2701fc19d83ab07f201ec02882911e2203f4080810500ae00344b98fef0eba19ac0a3879103d6029477942438302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f40918c19066e46e410c9044824704ec73a9056822301ac00680d51876019402b836502da31040eb859d187e1c64103897302462bf41ed880710824e3c08843db83ea09fe13f8bd0874f04ec4b58d9683af0034035847502db00340358c3b187e1c6406a806500ae0d944b982910246057457e859d03ea45cc1bc8807184a2104088813b0666158c954816c82bb003403580d50a6a30ca088cc3f14ea52c460c40d5801a01ac61d8065040e30fc2678c3326f630da035c057001a25cc035859d0c2a0354088831f03ae0f6c453869b07d60e9c25e815c87d730441b38c2a87b70c7c1b286d90a06394428f83ea83af044406a8057001a0f6c0e183c08223035403586150b3a0194103805706ca00344b98291022259fc0eb8403097a25ac8988a7502ba30046368c1d0a9e314a201c36518920e9c53a832d23ce0a9cac243a78402394428183a683af015c00683db09990446088805706ca01ac006897303ad044606a806b0b3a01941038057001a23241ed891b0a4a080419683b70d0239443db86b5271e21043c38c2281ab01ac032805706ca00344b9811124ce379409e923d0b6a15d420180d525aa1a6c829411180d60194103805706ca00344b981111bca04f491e85b5271e059c2bb857501fa12ac170848f275a4ebc43a84d7830a44b2088c06b00ae0d9400689730222075e453818f8caa4b52088c06500fe00344b9805706ca048c103891b0a4a133c9bc88f480d7015c1b2800d00d6075c2c4831f0222063c1f541118b120c7c26b81d700d60194103805706ca0a4400684bd0222063c1d5813b18220d9c615930702fa19bc39c927901ae03f4a0a96448b13252c035454f84321e1c342924a8a6b0194148807f116e101a11ec23f2c59075e0328207001a135c6f2937900ca01ac26b800d1bca252c1038973052201cc03c81d725163c4411e41d780d6135c006894b063e0a4455581d689af01ac0328207052201fc2038f111d3e252c931406b80ae003403583db1236070c1e084cd001a232402b8525065a08041db87b30f121edc4208e510a0601941038973052201fc8988409238e101c64a854f079a45dc1f088ec863f0c7c196826a83bf39d499a415986ca077a035c057001a01ac48d81c3099a135c0ac452596160e1463a44d780ca015c1b2800d052201fc20484071e22591474f853306663ac426b803924b6031c2908e2f01361b74a1684c386d64fe2035c06500ae0d94006897300d6379409e840392d646da035c06b00c90f6e032805706ca00340efc9730245044625e805706ca0a440068111031e0c7c1898c0682230d9460883671856269493c811083af31245ff8c1b188645b410c81d682b3305c097c38515ed048e0918915236d048e10381010ed50356627837f181901ae03f800d12e616fa032c12f0c2a015c1b2800d12e601ac61d8065188230cc53781fb0b3a229c5908c3f0db24b5426a871926fd0196006806b186600340358c3b0a4a0a445fe812f0c2a184c4b985af0b5a01941ed8e77067630d41d5866b1b7e1c1c61288eb110e30e2035c12f0c2a167402b8365001a01ac0ac8b2103be291c09183a70a06394406a8d470c6e1a6c96a43a786ca1b6436d869b0c6e1a048f341df82b212f4097805706ca01ac2ce800d024629c40fc815d18da1a0431b94f282b30034590806b001a3124006806b024639442888c4e80d704bc30a859d00ae0d940068973164201ac45386d925aa140c31b80d50e82195419e40d59ca229e43ec8c6c80d7077c0068b2100d6056406a88c903f20edc3dd880b074e536451e8c7481ab04bc2d685af0c2a184c02b800d12e60354637833b06da19ac6df8c2a874f23240fc83b70f76202c13e84d511062f4213ec46b18ad05660068b2103be1e343ae876711063942035c1df001a04bc59085ad0b5e1854309805712e60a4453c815b02b236fc427866b00d5077e006812f1642184c02b8e150f1a1d748b68e510f6e1d6c42088110a6a09f447a412f801a04bc619812f00ae0d940068b210246077c097800d0985077e624818f83be39420aed2790ecd056653c87651ca104be097805706ca0a440068b21080630fc5378bfd187613540fd858915fa056462081df17a205744018e77074e1e249258c3482bb003461b8a6f187607ec61f84d505222ff45e8815d100e30d43f6948307a64ff20acc4d5052200345fe805702b226041bc818f1816201c6128c370f3e54dc1d3935718311626006840314de30ec0fd8c3f0e3213541488bfd025e015c1b283db188212f461a8589074e492c3c7880b03be14ea2c4c00d080604bc1ed8c41097a30d41488bfd00ae0d940ae81df8a061cf20aeca6f186e04cc61d81fb187e13545908bd103be201c401875b0f12057411a924a87b700345378c3b187e0a445fe8b21128e019473b8c35074e492c3c7880b07890e9e10b82191e263062032c00d14de30ec0fd8c3f0e320a445fe83a709aa23944708b2100ae180c0758c371172197403180650a220f142c481df100e200c405863b0c721ab42b5859f0fda1e2440a924b27fa17a41ed4403801a2c84097805706ca1d0406a8e510806140c2f5873d8e4612dc37e86d88dbb11ac58045eb801a2c848b687b30f121edc420875b1ca21c8402b82910a6a09f447a8e770dd6153e39e854f180a316436e8c228a9f) (ReplayFast.packedGroup 6 0x30041de8e190bea19544788da707de0c240f08bfc877b300437c800d05260fec14391610b320a4c140833d05b60b5c6e888151c5a0cec2a386570c9e2ffc1e184a72266062c1de89211fd24762600c33d0df20b6c16b800d00a2020401a833b07f630041f783091237076448d4c0180a200340408035067a1be416d81b707f62ffe1498281067a0b6c0288081006a0cec1728547093e452c4868b9f109e4d347c14bfd851e331420882e904b52e9e0d581a503d51be600682930bea014404080351ba2205419d85470df22e9c0a38bd0974f00342a384ab095a0a4c2fa8051010200d46e8881507f62e9c5e8cafb1de52e9e25f84b72bfd1be6149833d06761be40e881e105e6051c99a828f28421e3237cc4ad0a360a4c19e833b0df22e9c667878c974f0f7c79a46f9895a147c143940f0df206ac0f541d7966e075a5d0c035102a030a5c9c21511b92dce0d381a103d525c667a8f1091072b2c6b3897108da220c6ac4b5b8e06483a5a1c54924650466019923a822b045408c487191a621c419788bc965f30b466f9650962f05fc58b4a9395263efa590c34d034a0e6a58bc51b23612c565be8c4d0b4a312a586c5c508352bee25584ad1b5e13a4a2c4a5784d62e542d28ca68e8310842e2c5c5224d199e3338a570e823262527d431276e17ec45442a38546293c57d832f2b192bee7aa8bc895ef0e341c08ca095db12442554ae9888610a479e4a6b94d6150a572c51316a12b262668c32958b48e413e4ac1875646ba555d0a91e8a06447c04a8ba62e3ee253fcf4d03223e12514d1a3095526861958b8492d72684530896b178d268651489a094db25c456549239246348a535d3172275299e171924505bd26ae37e801f24350c3e5388c3318920c3c62249a98282213a3f3c5550fcd26961b68bb4930f3f644c0c5331fb925c62388cac92df2204233496b865e2fda277c4ef2d11259e153835f0df6066a4adc3e52515252e73d8c70928f36ec3a8493f89560b8408e89ab0935246e0e881ae903b134440e48af88da22ba48ac13b19d923de28588f691eb09cc34647958f2a2bea0e1d2cb038523be2ca91368f2b0dec3ca48e5817642c2400c0331001226e38d889a91c309cc48a469f8ab624fa156c69f0559237e38b926489c718a427148db875a366234ec13b1b2d18c616b89a886b318c41ac40718d3a01c2298c2170a610b4e1c182d291931c5c92848c783ea2e8245cc66b2885221610088848ebf080cad3474f8ebe1d3a45bcfe91e21221e2378479144e2b04441c4d31a9921a61988a109077453c112955e902b00448e44811964258322f4c5e908763a422f4d07d084a42122cfc5e90b3d0f6e0068e2d07b51f6616f93ad09551e4604f8ac88f1f434c863843f21a11e3625584ad0a36126a3c4ce431fb11dae0088d9a8ecb348c18d8cc68ebb536c3c8474186562a2a356c7a10e26348a342c6ad0d091ce693b85b48bd317a421c843f20e11b961978ae68dbb0cb41958ac48d5b4cc419583311a351a165e28bf3065e297a333ca57172913b629084ed095518ee8e98d1c8c731d7c46d45eb8a02127470245e9a10a41b422290808b1309d42c484411e1d16fe4b8906a8b3f423c837843b2101046608c81ea855b0ab41ae453796ca1efa29ac5370a69162613a906e8a9f153c2c48c9d06e233722c4ce4706fa324a2a7cb3d1c8e2cba29bd3b1070a0dac5dd453595ea2b945734525974e2fd45cd8bf3055e2ed225ed5630ac90ece38a83b288eb4ccc7f744038ca215921f5c55b0b964b8c29143db8aca4a3218ac51106290ed6575838517d10e9e253811702990d9e97284ac868714442898b42862b1c4c90f85368523550453e958d187d09fe53c8c6d065e30ea13ec6670a4508f63c5912c825f305c0978c0a83bf30c4604415d872205720adc15b14dd070e0e19569188101965378a7902b601920ebcaff189e3124a938c32831f388c1038d831b32461a0b6c91b18750566193831f187d048e052841c822316bc1e140d5817602f4013406b8a223102032c76510761efa02bc27d09aa20ea006c00d00ae0d940328b7b00d6056406a8b8902220eac1b28973074e048c5ba817d2b250566006806516f6015c1b28a4d02b22e240888065001a05645c48b7b05222dcc02b84bd17062dfc0b68b7506ce0c845bc916d260e08f43d9416d801a01945bd8b8302da53d45c3416d80ca00340ac8b8917062dec0fc805706ca1eec4058b87076a09fa0acc06b001a01945bd829100ae0d941bf838506da2dd45708b79040a05f41538967035d01ae032800d00ae2dec03580d517120d940ac811082bb1a6c0c74159801a015c0ac806a81ab081c1b2897306fe0e141b68b7515c22de41d4817d122a077a035c065001a2ddc526813116f60c540fc805706ca2e0c8b687bb0f661e2403580d502232b841b58b790d360df40c78b7481ab0034148806516e6015c25e8b7f25da4f1c11f83432b2d01ae006806517062ddc5268b7b062a015c5c4838515c22df440883b5170d0196006829100ae019403580d5187630fc38c811102da1c8c605832706ca25cc6fe81d702ba167430983db15fa07d41b88c250d361bfc36c865b0a06517a1edc12310ce471a0ebcc3f18160c9c5fe8c19066e08643728227208905b661f8c0b064e2ff41038365188230c41c583a915fa)) (q (ReplayFast.packedGroup 6 0x325423589ba937f00344df8ea31fb203bc7778fe1018a10fc2ee8fdd0a3e2b6a655c00d165226bc52f8c9514b211cc7ec4ca788f241fa64ac00d1c5a4cbc2f983df08ce050420080e1079e009a615cc2b05223f6c6158c9514f6293453e85a505223f7c615884f192a29ec5348a79149a0c9465392110aea15dc3c4847108020f7c5394ca794f211dcb264a77969e122c53b850510c629ba64acc2b05222cb47ed4c2b854630aa649c5d926a530ae6158fdb15962b4456b832503ae3f64aef80d298570a8c6154c8992be09e2643c4a1080131d66158c679c762fda630c2852b692f467db82611fdd29c68d496728ccf4c442ab42d3a2da1ed4411838305a614cc9a844b581b6075a192c66716fa199c606866717a229c41928c61001a12d2630c3251892140c6259615186530e68ff806709aa28624dccb4f2529199e3338fdb165a2adc61c800d137211e47ec4c39957230ae2ec8fe0983717a47e94c0985223f6a5e8c6671fb6590c72c8ad115762adc1938986969f452c88c84c5098e165ca7b4b4585463f6a527c27103ad25a60068ea31fba3f642998ab700ce2862436c86d1d5d24de08a82bc9253088c06a45898bb2526213ac58904ea41b225ace1d1d4511fe23084630e064b121decbf308fa27821bcc35d06be09346ed430f88fe12aa149c93719c20de4691419b8336086e1d681d798120a4a0cdc3bd01122d3c006810101fa0a542db833b067a0b940eb866b028e4a2c90585471252066c7f48d8d2a2647dc1e1828f0b8a086ca3784ad0d9e2434044800d0b6e040460a8b9f1f062c5210dd40f0caa1c920ebc33b077a075ca3780890202086ca6e8bd10112041410d94dd169e00dc01385ab18722d120ebc33d06760ef4044800d052a03f408081d712d234d498b8ba11a49075e19e833b077a0224006829501fa537418581d712524edc5279295051e154c66282a71b4e10820ebc089001a0a540828101043653745a7805f061e00dc01385ab011204040068295262e34d461581d6861f003498b8c1b096a0c3a621ccc51fd130e62a593a89857464c4c44c1b951630820ebc1d71fdd2d167188089001a0a5407e8b4f190e4ac49704969803e432c52792952a46567a0cdc92921960224006829501fa5374a4a968d0aa6066cab3492999822d123aec41f1de5141e6818cfd0a0e33ea31fc4770a2235221dec9290c7e003419d833d05ae1d741de89290c7e25344b44ba1a06e30ac77e4969801a0a4ca37833b25162a2c4868c21109d25360068ba08ebb4eac01b83ef29b6020231fc929077a0a7407e810500f60cec19e946f05ae18fc14a895f1c3225a42bc875d198a0a5498b827300f6041408089891836213c32a894c8ebb09cc42e824d0eb925a614a810115151d76332875c8c7f0a7407e892928de09cc19e83bd052a18fc147896907fe15e432786de8c7f0ef414e8101125251bc61080fd020a01d403d833b04e60a5498b863f05e607ac0c38123131124a61de892910c34a2c19d462590c2189461c4a3588f657c2494c929174228d41fe89291ba220545e84b17854e36fc37d8665049e56942fc4a3592522c5c1494a0d946a11e42358a0c946b39245074a07946a0db45034887910e26f261cccab21aa110c7984c2f8c2e46acadf4b1792522e8458b83ef0bea0ef498b833b1252374440a8e2d185e00dc04084eb01c6013c0cd828f234233144c489bd109e221c6114c2f877a0ffa616c4791ca227a258bc29d12530cf44948c2d001a0ef414a9317001a0a54138812d067601ec03a810501fa040489d8c2f03d60bcc14786fd003e531c58b921a985f061c0914c2d867a0cec49482d502020ef4616898905ca0404006928b109e2b2c77985d9275636aa616c101001a03f41de846306764a2c441898884db1764136442b88564392494c929067930ae1328fee984740ac77c82651fd5300e9af8fc69253041407e892900f601d4139833b18060b82494c07b00ea041408088f5125130869a6905a92530cf4006829501fa0cec494801f184524a607e810512520ef403d807504e6009c0068101020a03f46104c23a81e0a3a610c33b052a308455f82ef05c1308605481851a4218fc4c44c1d8aa647b42fc4c1b91063faa5fecbfd053930260068294980f0bbc1a681ea92530454170455f822a157a163c2c7125124de67b8b40877b24dc60383bd052a0a7403d810501fa040419e833b07f6151c0288c0904e204b400f828f180633e2604c8f5052a09c4096833d06763024607828f1806306c27580a71de5306e138812d03d64db40c3959b1833504c7f44c09828e19acaff8e1905ae12b249bcc07077a0a54138812d053a041407e833d0676151c17981eb126e503c32a807b00a209c40968187020a03f40808521074e01ec028818707be048c7794c07877a0a7403d80fd02020a5419e833b0a8e014416a8c071c32303c1478c09072233147794c09853a03f414a833b067a0b5470c946f04e204b40828725132e07ac09f82f71811303e66095d898130d9c2914c07a8de0ef414a8271025a0a7403d810501fa0cec2a3805105123e9c17981eb132e301678c84ac98070bbc08a931303d530061538d6503352ffe0068bfda53e0a4a136c0b704d923c655284cf15591be62398cac877b01440068dd1102a0cf419d83fb0a8e0a4c37c82d705b6) (q (ReplayFast.packedGroup 6 0xb7c17d89352c9a59cc2e680b31c110f6e29e898086a70d4c03786130c2a086c006829107b624a469a8ea31482148ca3987d91e264a2c8a588f391e64ee425647d985c60b7c1a787d8948334d471688e30cd615dc69a9643052230e417184ab095a1f64240848b035a0e4455a8a41157a25e4afe492987b601bc309861504360034716892905210f6e1a9806f0c26185410d800d0522156c1ed852d0a4614f42e581bd05c612b43ec81ad14cd17a616f87d905520d9a0ded145018a4fd40bd809705c60b7c0eb95e9037a0afa1edd67f0ab6152c2a9800d05221bec42583db0136451420087e12586026c8a28b290bd22a82425c00d013a4514171800d087b52fc256435380de3f6456b82790c26185410d800d0522158c5219643087a148c1a9884b09b110f669a964304f238b4471866b0aee182c550843d1ddd290e30986150436003471689298b5e16b43d2c3c30dee0b7a2b1cfd904f2173498f44d99dde59342219672852b4eb425440d387060da454f406f94e20a443d286550ac601bc00a80d309b2086c74f8ad1052a1cec16e82a7055224a4521928b169e016c24f81b701aa0a72521c2911a6a102415484a3079e2aec0db4929a41a19ec2678929169e248424f8a45207524a6521838d159d0a56037856301a62b4474f8a7105221e9432a801509b20b644af81c71a6a2b2c3338409094612841e785d908ee53346e28b0f052a24a414e4b0fa67243ca538c84901a51e963d28a7091073a8475a460b8502182a3d2c7a511052b7629185910cd91f1600c801b161e002a3d2c0d30422086c1488849053a075c14487a505be0bec17c82a9054e23fc55d839d007230123d2c0d30ac601bc4af86668ac70a4403780d30f8a2b742ba9211107a59cc3d282311b4a158c4244add8aea16c42c5921105b20c0c42442319e1208c475047c58f8a220e069806f110625aa3ffc66506051f1614884d901a61f143ff82e29577212414e81d704460be40818e648fff0a44904883d0ffe0b7c55d81a703420a54424828703792aee14892110aee086c16f884905f6301453347c5a42215dc41e87c518422636a12828129191f16160836512be189c2ab81550fce19dc89a8add0f921f143ac873f103212b42a085030bae2c7c7b680010dc11e96b3987a504ca3a5c1188ee8930f075c14e80db051d1f9e782898d1f7d0a5e98b82968dc300bc03440d389b201bc59680d30dc22aec4c38c67080a1f9c7ef4c679d3e1cec7f087e104c23eaa615cd190b6d1b8655d857509b201bc2db92110b62163420084a30dc12aee0698a7185c60a42536c5731c251f9e55c85a51575034e0698b2d09b20a443f389871fc2102455c85d70caa2af24c3c4a3130d1f9e0698b2d18561f9c069829105be01bc26c8e9f12be29b469a8b4f093a261a536c039299a075c14e8289050e040c20381bd22311f9e069806f19123a7a069c29118ce1f9c069498196e6299a3f3c83d1b4a26048c140d398ce1f9c06985752aea21f2069c06f0fce16dc0698c6709b2086c14882df03ae0a7443e85ff003e1004b26925314da29c425547e7a4120a44908857505be1f9c2db80d318ce31d4649c291095a06b42008a67223131d610d82910722075c14e82870206045415f82fb180921f60eb829d01f60a3a069cc67165a136403785770b6e55d4908887d2c9a5a7c0694c6780de09e44af96731dde319c2248aa098cf01bc00a8b2d09b215dc41e87e70d7a4894b26896f01a530ae2048e35157525c64b8840695af4c6c7f04a71898239d24c0c5751cb616c245bc115057d21f61e7915f0dc11fd604d80c68dc32604b2644d98d0a13640378ad115ae21f456c44d989b215d437085b70b62163453884008dc3136432a829089b32b4456b8ad90dc22b6c2eb84d90cee410a26ccad115ae1b8456d85d714e20a4483888b70f8a1fd426c84af09560b7c25691a309d217a2604c28119792d166bf84d31ad129c60378577242229c24add4f709951b8614882e300de19243428291072216dc10d84010b1a1b844ad8f130fb1256e5a784bf095a482478c46e180de086c56586e111071764b3946e19e2247648ce8fe9053a1f8413c809d0206024c57d46498b6e0f3c2bb85b10b164844b26957507ee1e7414e81d71c06036c441828f24061b8404d93a28c87175c6a245418c92150432148b79d86425489a907091571004b268373916e4762037c291168a319c4ad8c0914c601bc32a85d9220901be6048a6312b62d146338291058229942eb84770a22441431b88ab185619ec1b98edf1f1a01bca258004985744148498ec3211e3dd42d084a3001241c24adcb4518ce0a446048a63185619dc4ad86550bb231d24adca630cee319c594964314ca175c4ad8c7588ee43ea4adc79d107a15d44ad8848985731d45a24c09968a319c604815502a6176474e4c09968a324c6334b458d0a2fc46498a5e937f05540a98e9a852326fc1488c0893db11ac4f64a779706329c4e9432593ea13544d84291985600344df8b45136229e41928539109e0a4464a8a7308e629dcb264cbd8dd647725a2c9bf0a722d1426a8291185600344f88067064a213c64a8ec1197711bc6294b45937e14e44278291185600341928a7d18da27d4033800d13ea3254760847318ad26fe5a282a315a230ac19289bf1fb226ee23c800d137a) (ReplayFast.packedGroup 6 0x277a471d30f0f8e135414947c78f8e292c557836b153d0a4e67b82928f2f446411281470f2e13aa455ca752cbd21f65c285d5171121b608a82ba8fb3026c43e42a196f62ddc5ba82a116f1192660789868b6304f4945968b045914e611181d686a727544f0432787ce017218fcb9704d6133c5cd405782d6015a148c58d237d08ae18f8d01064e32620acc31f02b2302a037c251051d015e037835300ae01bc47e884f0a72252c14e81d7045601bc4088e9f0512385424b8fd880af015c11587d900de003402b881114ed015e037800d052208ac47e884f07ae015c4088fd880af015c65d4563892e3d2a26cd31703ad08ae115806f06a720447ed432588ce039494e4291864a27c2115c06f11fa08ac1fb857700de213c29c89a9079e1924037897311d24a2c00686130b5a325440881d701c60a4426c82312cea53dc00c84cb083a1a0a148d49f0ac60a3a115c06f10222f741a985b700de252c29c884f080216341ef85b110da4464115866b0aea086c14882e3095a3c64649486d892e59321edc81117b90d4e037881117ba01bc408829100de213c29c88fd0b5e10044b9821b06a62c947889119050e453c17d82f907ca0f6c171435380de23f4200884f07be14e459283530ec5212e38583c28e7715dc9084295816e02cc4e1406f80de0a547ed896b0bb240da2ffc5ff0e7520ee4ec847917a51bae00983d0852b01bc14a82310dd622ea3ecd2f51fb51e9600680c48edf2f4481b46eb852a01bc1188fdb1092075c143800d1c5a37f481b90251f6e09847f795e90dd600e4a6981eb269e13aa375d5fb20490a5603782950dd51cee073828e8dd713bc7ed4667935e278419789d6852b01bc7ed884903ae17d43758295080e199c1478ba107de2624a0f83028dd71bac14a806f05223f6c01c81d7109217d40c180e3051e026c1f786388dd70a5420446679e2607848ce8669060d0a560378fdb10da003414a86bd204a075c3428c7d13b5167e28191f8852b16b42d786130c2a0a440378fdb001a38b420081d710923c4c58b919d051e33147f483f5121a003ca4f41bda4320f0a04ac4ab095a12fcaff406f812a06f45948e9f00de08c4202406f80de02540de8d3516523a7c204800d228a00642038e331f3d06f604a806f037a0a542cf84050ccd167e14086eb0c150a5604a8e9f1e2606f403782952c860f5c789913b0b3d199e0068b2d14be26bc05984791df1167e4249320880b199c13c4295909209e20dec06f012a06f414a8b4f0072086c0068e2d0522101437582231ef257a421ec4a105c51016148806f001a128417182df275a0e3c0624295807200341488e9f1e26590c1e69145018a527c04b840505c60b7c1c794bf052910160068e2d0c9e159414781d6837b0a440de8b4f0436025403784050dd619ac0a38287087a0b8c2bd8b73107614f4533443d8522071ca9b80950caa1024b218cd90e75101614881bd169e01bc0068405087a0b8a202c0952232127c2028849165a3f747ec8533156d06f604a8e9f0812590a0aac571246d02560aa857500de003410d86150c26214404a89bd037a167c11885572a0203bc781843b0c4e128c21f8dea8b3f34d42d68b29126a59348fb8928837b05542ba806f001a38b430a821b0c26214404a8d350b5a0f0c14881bd0ac6167c20084a3079e451400c809d2d3e221c27f8b131fb21a149b48ac71ac5167e8ec8f1101ce3fa42e282fb05fe03145b982dc8ac74464b3a840100324512118c28103ad06f60aa857500de003471686150436184c42880951a6a16b41e18b2905225934b3981bd1092158c11882d9060207842fc81d68ac700344de91f71482075a0dec095165201bcb3981550aea0034716821b0c260a440de85631f1e0b64181920f013a52fc8a2859e8ac72ca4b39964d0136451456a43eb9fd2075a0ded6732c9a15d40068e2d0c2a184c4288d350b5a0f0c97185c51719025604a806f02aa15d40068e2d2c8659fc27785b511c61634a718968812b0254037861502aa086c30988510aea003471682910b5a0f0c2b181bd181230840e38848837b02540aa857500de003471686150436184c42885ad07861f642b1409580de184c0aa8575001a06f4b2192170b6a0254b26858d03c2119c50a41bd82aa01bc30a821b0c2621442ba800d1c5a16b41e181bd1092452c33584a1093e1714a5741bd82aa06f45a784a106a7127c2cf41bd83ae05542ba806f001a38b430a821b0c2621442d683c30522195478981bd051e025c8a28b25165a32aa0dec21b001a026c12785cb228a1c1c20084bf094e06f40d693f50edd06f689f839d00261dba0aac35302aa06f469a967f1092452cae58f130d7a23ca0dec15500de0d4c0de89bb00de16b42d786130c2a086c0068e2d05221e94037835302aa06f4309800d1c5a0a4442588a703ae086c42481471e260a1c4c082e2837b16b42d786130c2a086c0068e2d05222ca44de82df0dee0f0c0de809b23ee0fac8a288ab054e0954520cfe90bd31be434241bd801a0a442ad884b0d4606f42f4484b9096173a0aac35302aa13ba4ddcc090fb33c4c424415580de184c30a821b001a38b414885af0b5a1e9403783530fb2172c2ab950102aa26ec34249298c26003477988870d7a11823ecc06f04360d4c14887070fb219ac42447d98ab6003459492e3137a)))) (q (q (ReplayFast.packedGroup 6 0xcec0cd85af0b5a12ac170869f2c020bc4153955f075614f42d78401018a00ec04a84ab09360c3c2484a9b9536102246cc8d920552aa63118cd115512eee1b48383177525b61d58b0d083a106c17a806e9213154c112936d04b62422293c5271e91164e2c9896c95ef01dc03e8cc89377058c0b0807d09db13b49a089ba92bb2e9c4a9803b2d0501aea5c806a84c3589c4ae826116212206758890b0896589a0a1cb5b061207840a18e291c41124625584ad1c5a08242489341012a1f144404663a516198a44bcaf7112d2a865508f0498d314146344cd183fe455a667c383076518b63168e3698232eac27d4c0b9816394460849fd93f239444fe4b418e06386418481431c652ce65a08b3d099e2ce2664c027197b00843c88d8e96d712ac28c869f2c02126a5b2c62b15b92b168dd85208cd3058c6f38c28845f19a4117462f84fa18bc5624b6180ee255258ecb1b16392bd62858d14948b29145cd455d8aba32f457a4a0994122d945b5850b16c12dc69518b710a2635fa663cbd1181209aa65ec51317e932ee71084008f8f1f1c03389d0995708cc8144ca7a61e11e44e842379fb23ab411b902887c30f844b740a1814225ba59dcb3d0a0a2cea618c27d2ad928262898a0895d310fc5744aab955630c24c0c51b1301171e38a964080df037c037428d8b8e0a3242dc50310b5326e2818624934738b400689a2931738b4006898a92fb38b4006897c91f338b400688f891a338b400688d099330d34926479986561e6264ac2111e75324e2ba8e3e8d071c0c34145eb91d617aa3e8c32d0fa12d261038b489923084c948445f8a1e117a645c1fb1b6d32267d0965a899b3ccc26645e18bc2178c3b64b2b97da14245f94881910238821f1c3e3163d065e6408197032a3b8a0dac8dd03690e1e1c3879506de2caa630cc610a452aae1bd836f0712338a473c8e71555320e0d9817902fe126a640cf7120ce064c7864b91895658049d793ad01c22e440134c77914a0c1263ac0b701662732633c50d160d316628c849a983330642ff481b8f2a323c40d8c0a851b0a34aa44c3985160a62614c16100fa3a02613c5bf08f226d2166cc27059a3a0c7af42cd859a0b2c7b74c279fa23f8c1688f5c981f01f44d9c077004d09f6379827c86430c8423c89b298133f6481682cd1fd530165b4850d1ae52f5e913854097a343bc84386770cf643e25c6cd1908112d8e0ff954a9403144c2828b6286370cb418d8a00856f045415b4a859fde55647b44a098a2e2a124e8d5f72be628241b589d096f346748ec828e96bb35b41c28b5c95372a6c19d4b7782f602a258dc5050a262c6a2fdc77308c617ec1f94b75809e24e259bc1db0ee2118a50dcaef15e6133c57540e59fd23c44072488181c222043b947ebaa1206c225dc4d30cba04cc3f584ba91cf286c4734b1999222c6464d48c3802a230a332c665066d2cb61d58336964b38b43c890691bc118be31784c496470bc41a78522963f0384233462d87520ada2cac5950c592a1e7bb81511d892a162868d7495072a1458f8a83150d2c7e5428c811905266e4cd82b8943706540cb8ee480bb01740134a19943611ec23b8a189507133c26a8a828cff1c6433f4aa395463fba587cbf517962fec4968a6495b735ec23b8d2a95b34a548a593c28ccb19944c740e588c611840729606924f447c49341af83b6074c0d74ad597f60e2c5794a35946a3fca495cb4f125528d67f786731fed0b161628f66944b06e42534a2394ee295c3e790ea924f28d4511846d1449237e46f87130e3a3602070c0e1124d2b4669a882e959f045444745a390f6168a4c7c98f066d2b266688cd70cc235aa038c071056d2b1e27583088fdf1fbc9fe41139db63af47638ebb02263b42022c66500892aee8a58336934b2fd44d28bc4956b0aec09b8166954740bc7db901902263f22550c6731e0109f637d87030e0a09f254fd317223217fa54dc33303352a3e2ff91191f6529de7f5902d05a23d9a191d24922320ffa0acc159064524d662c8c3506da30a236ec6dd1a120cc449a45a98352068c54d450191d614022c2cdb31c510e3602085850b5105b60b68a771a3a0e3459e4a7787060e045b54a758e462ffa538c30d04d6327418b8c8a93971064013432396f62e1c1918b748623032436a430d86220c341918cd480bb0f1c02e409f813e31da0dec6450379159e66c8c33184e0db46274417882e159a434cb37159119064e5864085570aac3ff466790d2199a533c65522b5292e6e581de948b2f141bf8bf4948731bc68e836919e5290684c90a1085e42b225ec00d1c5a12f251dca07141d284e4eb94b913bd276e4eb89df20ba278a18ed3a5267a3692057c0af14762c8c51f831d16811e3e3c78439087643fa452c1e1114927564f489f5065e26c24e0c1d3036126ee07181ea8643270419089bb15510c8619483211a3526de8058383136d05260a48cc8938309ac64e832f151d26ee1918ad8936f284c1b48a0893530ddc1c18cda9303124ca244973a7ba442a18ac5dd0d160c524b4cf8f1fc1256e5678adb099e2b7a069c0d3155e0ddc54c45a9a3c216a2325c64b0ca20f0a04ac4ab09820252434c95b065621a24adc9b7065a270249ac6dd154524a6945895a845708ac5de8b9506462f5a0e0d403038123ce5f98bc506462e6a474c9db1c7a) (q (ReplayFast.packedGroup 6 0x265c159c8db03ad08f611e827300d612a40b0830b066e2cb4159848d80fe01e4103848f0f1621d48968b49030a459445c8fe925ed0b4e81c8a57206908f603584a900f205841858337165a0acc246848f047a254c70c88db042221d40c28396847b081c10a82bd069a08f2159d3ab00d612a403f800d07ca0b4c159845f94ae1f3c81a42b387ca01fc00690392a56222c173834505650b4e9d5800d20661f3c5e7903b05ce34cc169905e889f23141a243e5842a0d148d143b58146261a1bcc37903ad0d16103849310be21d2035c57900d60d140b542c59f8e0b147f54243830a090a1c5cb4b18fe33f42f3925c85cf2f3c149cd410b4a350a035c06b05250ace1598d3c85a7169430388631a010ace2678b470a1234ba149c579040e451c9d486be80d7128c103807f238e059c09b813900d60a4c944896501a90a4e25185a900d6081c03f91c7079e0c2c250800d052645dc9bb84fb05660b6c139930f12aa027405384151a4246a46298c3b19ca31aa159c5790cb10a4e25185a900d600345048a3305b646a40b690b6831f2c742868cb480d7081c03f8167027204dc8e3830b094618dc15985a900d64a2406a8015116a234445e82d311ad01ae2d482b300d6128c25082e726ee01fc10391c726f207545b8818f05b60a4c7f842e78b520acc03584a3141201fc10391c726f207541858637031e0b6c504800d05ce2ce4b0a8b6c85cf003446f8a0903ea0b9c68f8d811aee0e14463845f088614da173c1f50792003423b82e7100a1f5441f8f8b216e0644227418f80fe18dc0068b4304d648d40c78eb114362b545fd889917ed0ace035807f238e128c25085a905660b6c8cb8b7120650ace03f8207238e059c09b8139001a40cc159928901aa084c108895906871bf44c342b394124ddc1cd8a4b1fdd01ae103807f02ce04e48e39379079e0c2c25184a10c6e00342d4806b099e0d0c16d919704e625541598d0f1ada2d742888ff0856709cc26782b30e02027405384151842314461b86c317010ace2678a0907161c6423b82b305ce0f941008b3885671694159438bacb22f045f48be1076a36121a1c5790942128c03f83cf0b5201ac26791c7040e4de40ea8637001a19645a1856122ee25542488a09246a063c7588be517d22e5c50d838b113101ae38c92ad040e471c6da9379061618dc006806b159219fc422880b0baa0b6c8cb83430a22144c5b74343a44614ec0fa8b3e80d74ab410391c71b6a059c09b84e302720c2c31b800d0baa0b6c8cb827312aa40cc50483431b4e1c04100809d082a1b5c5d0821d0a6a01aa2ead2ad040e471c6da83368b5301fc9568207238e36d470744ed8a2614145ac44bd8a262cea248c0bb25110f9628989328567201c4048841104a183c33e425d8c4633420fbc623155207dc507425382f6443c86c874084a32fc4104c5d517e9055e0f0811f01c101960328e2d095a12ac128872312c2057428f86d5067a0cdc1d58209072e075c0ab85f50e0e491c560866b0936093c4a8425180ca0cf425584ad1c5a0cdc1d5813b04a64a2c0eb8251073e46dc5d3807d2d050946128809484a7019419e833702760eac25584ad1c5a08240eb8253073e0e640d2851b174e468c14182871bf21992129c065067a0cdc09d825304a346dc03b825084a703142568e4d1de509468db820300fa19a447a42098b5e15ea0b2c1650801057645394d6828723647f5406580ca0ccc0a184ad0a360574104866900fa0fec19181d7075a17d465e8c7d1e69082610184ab255a471c0ea840109e6002c719820882bb019425681430a36080c19984090566075c191807d185217d465e8c191e69050e03284ab095a0ccc716814305aa055c2d7815d1cd2122c25e8521114e086c0eb8707097e10041918af682bb019425684ab0286055c2d785ad066638b40ae807700fa094439181d7075a17d478c924725c509465768ac526820e7412983c282bb019425684ab0286055c2d785ad066638b40ea840102ba1c8c453861316c905767168aed0e1214820abc3ef08120acc0eb816302c201f42fa8f1909d9050e03284ab095a38b40a185ad0b5e055c24585210e460c420abc065095a12ac0a183331c5a055c0b1816100ee01f41708b910d3e4ebc5b5893f09da2c920abc065095612b419981d508020b84b00859502ae1c1a0a1d4d708120acc0eb92d5137501967168a9b0b5e066c19d84010756057425684ab0a3e146c0a181472aa20f94734856500ca0b54a5f895c80cb066c20083e706762c9c0a38503031a0eac160830b05c20bb41538251127a16a48ca828300ca220c3b7825d1ebe3fdc7f2815114d909764db80d300ce26945dd968480cb019412e8fef150e3d7c0a8891e84bb24d412e8491141a11ac2378a0689233b2c7fe902b02a210bc7b2425da04a30b42378a3a84a338b401d802700de075a0a1c4ad0a3612ac19d83ab1c5a468c170838f034a06ac0058e211c66050c22e82098c2a12ca0a1c37302863fa412e415d89220b5454d833b0756066c20085af0b5a38b4062803b02ba19ac4a983e707ca39a429e8027073a265c128915482bb124425584ad15360cec1d5819b08022d0418782091c9a1c8c0ae87c51c4238cc22e84b296830b540cd8401067616bc2d6837316820dcc1d58e2d0412075c30a8fe9162e1f1471044919536) (ReplayFast.packedGroup 6 0x347a103c6cf24ad04be1328ea4821f13dc21040a3814604541aa914280ff0a248b1407981460d54a10893680d704bc0808079040e05a4097807f00d604ec6744079825e058403c820701fa086c0f581d7021e219a097c079092e4daa03cc079020204ba0ead5d116cd070e5a68477169504be9ba8079020204ba0b2d13303a904be0978056824f070c093412f80f203ec103806b025e086c204800d080216348c0809326f205940eb8cc11fd25a7c57d412f80d6081c9bc812f001a0cdc1a68c1510d23fd2097c079020204bc02b41e38dc200bc8cf412f80f203ec03c810100f204bc04d8099004201ac10393791bce090c16d84ad06ce078c255424380f204bc04c806b040e026c17387da825f0c2c1b2807900d6081c9bc8de702ce471c09b833705b612b4255836703c62bec0978207001a257c2088243081210042c68164848700342db8c152c4e2ef45ea8ce5179904be1c892a1105231641594127912e04ba03cc24300fe049c03c806b040e03f46da8ce8848701e402b41dd85262f4a093c07903b2049a087c271025901e69b58079001a01fc2db4079821e09cc9b5816100f20ccc0ee833307564dac03f816100d603f40eb887f048614841d5865110ee1b2c36285231582432c17a8a8b0bf1090e1d5806b040e129c24683a683bb0eac139807f00d60034255848d07ca0b1c22f407984360cdc9b5810f00f209cc32a86570c9e4dac0b080fd03ae21fc36f852102c203f443f820703d601ac00684a7074e045c1da407984e601e40b0806b040e0b84255869f2c020afc0ee93af0f16090c89643b5a20e0ed443a410fa6d601e40b08207089e0ccc1d580fd03ae07ac489810e889f4dac0b0806b066e0b6c25684ab091e14841ce83a9089d123e03582db095a007c36786c90a5e086c0b0806b040e003407e81d7130e024c0f5879b25f91146612837115f90e2e94a828f0bfe57221c3c5730e5d0d3632a82e116d612b2173c16702761a7c55a42b3a4ae0e9a0f1d21b13561b3c28c84b2821f0e5c1a88181030a0d3496f959c80e70e1c40d406b821e1144103810f056605ac03f93ab00f201cc47a806b02d204dc09d93a90a9215342a88e6303c60e3ca9641e3840e05a40f181e100fe01cc00682e685670acc08082b300fe0e2c087806b05c60d9416f93a90a9a00349d58207271e05a409b82bf2306075c54f8adb2a022f44247438b856603f410d810f040e0acc039807900fe4ea42a88b350a9a152400693ab00d60b9e010816903b204f409d91bf0576138c2fd8a6b07161e2481c952b05ce11dc69944e389c61f3c3c4952b26b619ec71a44e3a04a4d6c73f8fda8717295c4a78c0c8567015c087c38b02020e2c03c807302c2043c2718b930565138e1c58079040e043c039807f02c24ea42a888670e8a127408f878b09af086c0f544b5949e04b21c5c10f0716125e103816711c223940eb449184362dca1d6c41b11110e2e377810e8687086c8f542d398ce318a0c7cb1b031d0ab69bb8cc504b61a8427c4261969633f43fe8d3883ab0ab41e14139896a041a087c10f092e00e40ea8138847b14847f841d58aee0eb209cc23d00d6081c08791c7255a36d40b3849704e600e44aa809b05a604e49bc838b040e09cc01c89550136059c95691c71b6a07541e885490a9a388c43682c7181a09845ca42d3840e09cc01c89550136059c95691c726f20b8409c82071b6a0b4c1c5914685a704dc00685490a9a388c15f834306c108f611e82d3040e043c0b391c70922125c4d5800d228e15247118986892f043c9b54491840e084c9b5803901362552169c10f079a0f3c1d682d2891f30fc5858c71133231b21d6c20702ce00343ce92112aea4e8c3ec895485a7081c0b38139255a471c6da937905a60e2e006840722321922169c3cf040e4ab410982d312a90d662e98c0a868b125c62a42d38136041a11ec20724c6043e11e807f02c201ac087833305c24ea42a6807900e6081c07e81d70436236c1ac855e821f08f4139800d00fe4eac087849d00f201cc035820715764ea42a4854b07e60cdc07e8db5166e2b6c511423d80fe043c24e807900e60584103823d2396490c37986fb0e0a452473e93a90a9615443b88b5e847b08f4199807f021e0b4c367801f0d924ea42a4854d043642fa169c3451b8e2a2211ed3ab021e127455d8365021e140c03f830b00d6003411e82d30f9e2f3ca9582e71a66169423b87bf1a010d1603f88c2847b043c03f807902c2081c006823d07560bc41a28f1927521534a8488db1cfa18021a2c215040e0e6c59082b10f1636d211ec1612b6e081c5968df4821f01e40b0806b040e12a411e8333021e09cc1a2848f0f1621d417093af09ae4eb21a2c06b09520b840eed3af07c9043e03f823d066601ac25484810616081c087848b091e441c0ee801f1186086c03c878b10ea081c00683b5225907761a2807f117e38040ee4345802a228445e88cd12f2235a0eec0790f1601cc10389972259043e11e800d066601ac2548161021e007c10d81dd042608444c341dd868a01e4039820701fa075c08b81eb10ea126c0518555045a363a087c23d06ca003403f833300d612a424883ad1bb237f45e7888b1c0222fc0ee849310ea2dc420a810f1af60b9c1c58d40892301fc0b084911512005428a449180fe40cc445807900e6))) (q (ReplayFast.packedGroup 6 0x2fb457985d70a6d061652a8a6514ba28dc2eb850f121d060603582ab054621243078315054e06140138117030237120c2c06b05462124153800d12d60614408895f2a4a02a41ad920108160d941c781bb049a0cb45ab8adf14922b4c2eb8890849b2ab45578a3f154e060e38b818283770cac19885db1a46345c38881838bae143c4ff406f80d60aac1518849061601d403d8183004e09340dd806f062b0c54195833119c10c5654e832d153101be0dd807b061601ac42482a3030601d4155802700de3c4c006896b0c460e8c18a87170b4a0cc419690e312922a94345865d0b36204c41386090bae20422cdc32d066217942f386dd15023fa420a8c18862b06ec037806b124601ac006896b0d1620441bb83150d0a39ac23b92a48b03179423889a6862b0c2c03588491e2634445568811001a25ac342837708ee134418a41bb80d62124151807b0616060c03a82ab004e093403781bb17f616045dc424d849a075a2c0c06b14c62f240fc830b10923c4c5f38529001a25ac38882a305821a2c1b691170f6e1ecc3da87ed104620442eb899509720f54b0785df0bca261c2cd8bde87ab1c441ea85e30b024e2a25ccbe700d6298c099861d0c362ca425c41bb80f60c2c03588490546060c03a82ab004e01bc0dd8bcb061601ac4248f131782197429482a3001a25ac0eb88110bae16e41268baf06ee151a126c741049a0a9c38186fd2af916e600685df0bca261c5df859b814e22a22a3c68b0e2e4e2c413884d0c1219d435d41bb801a01ac4b5871700f60c2c42482a3030601d4155802700de3c4c1d0832f14ca296c294865d03ae20443e885d70376261c3a080a714a622a43458a590bca16e4238868483773c4c52d852907421c0c2ef8303053e0a9c529868b2716205c3d987a90b8e06ec1a342ab802a21c2037c06b0546003400f806f0426261a037c06b05462124185806f0ab61534155406f80d60a8c00f800d130e075c03582a3003e01ec1858849030601d4013862300de151ca8a87fe8a8f01ac080807b06162124151818300ea009c053801f11520414307809f0c460bf47dc95150a8e166c3b447bf977652923cecbc7178a2efc0fd87fa8ed30f0c36f806e8b27164c3b4479580d600344b5846d0dba2f7a114c6fb0de614c4114462d8de60bc4316478b83c23a0401a92ac8ee3289c506832d11d11d060108011049a363a397c19101951c2603582ed06751c1618580568ddf0654002408380a20fe404145b38b1a0fdc2d946e18c460a72043c04f28d10216042806b010d1b5e0a88e128dab465c0cd46cf9da62052365c0fd19991b0e01a94d30ed603fc3f9467d8de6263a334cd832ce918ae230877307f24ab2234c6f308d1178619e9525067514fe36586c510a2212a27bc71b0cf912fe716801300364fd43a244898d36542a242c7eb036d115e36f8298881f465409181b0838b043401685830e521f8c2f0876d2822122420780d108ad03b60e280ed03390df61be837b019511662a68549281910d60db84f701950f960068e2d0c2a15dc1fb858d0c560f0c2e284bf27b60fca032c00d00c90c5e33783e481ef01ac14e40cb8a7e28e4035829d0d862b8422c8afd062e14fc51c806b138a2c1c390891d01ee032c5808b0b160e10d457f8485160511663678afc88ab05046f780e0862f2c1c18b8b030cd22c2c21ac4cf0da90c5e29f8a39086a4a1c37d813d12ee4a2c18b8b09160e1b0c02f816b066e2bf418588630a06299c582443595fe14fc51c8b070d862c2c02f806b138a0f4c1ef8b0102d60c2c57e8ae1195e218c3dd874d0fba4d9c21a8454862f2c2c57f853f1472017c22c866b15f24de438b853f147204f403589c503a62bf4583831708fa218c4ce87bb0f721d3436b861116011b5e412853f147201ac4e29367089658aa22ccaff0a7e28e409e805f00d627148bd928716020f4c22c87df0f7a05ac185899d15f91b5657e8ae10ece1b3e1968b0a8a7f1b0c5858ae106622c1c38c86cf03f614fc40388410daa2c242d292690dda317a36acb0716161c6436781fb0a7e20243a58ae1066200344e2806703924b32367cb0709aa2c2a361c669160d1afe18586a180be015a34fc835278919a623b8479161200344e246659a82394467f46498c921c74a99464997e21c5c5f946359976102212cc2590a45188e08093ab1519183e1d588488c034aec63045d580d6066a2e9c65512c116a686690bd086643222c4d19921d915ce89080f28ad7022402b45618a460bc4561455f8592524a2a8cc4b13d611f4624415783b6055a114c2f5045114de28792d88a6b2f1c7288bf08a5f162443e4515879e00ea286cb7b170e29344968b828a131bcc31a42598b96096227dcb5b061113de27b8ee714fd13de7bd8f25032642ba271c06b001a2ae423b8ab6892f026c88943818702341a247ccfd07022d2a246cc4b08ee3122174c3e705d10bbe035800d068a0f7c427407985de01e40f5445faade30f2228c1931e9d113e5008c0485a7144c16942e9828a573a06cc0d901ba0ba471c40738f2a01cc228881a882300b42b543e5926e0c221dad3b318810c3e1879412874f552472f8892869b38649b683f48497578c7fe42438486346a0f2cb2b15e5043e0f28d5c814b0294087824a85cf310c54f42b3a4c24022149c21100b6009a121cd0908e2) (q (ReplayFast.packedGroup 6 0x2420b9c67116310346006806b14c1024611a8cf0807f15bc30f802d070e32cc8e086af0d561f043e487c30eb200fa019c033070d00fe40085d103de1e4c2af81731946187c085820f00660ee443980d1069217043b6803f0b7215fc4a0403f807e024439340d18cbe0e94098810b041e00cc1dc87ab0f5e1ea43cf8841039a205ca32951701a215fc30285bd04ee17b2285c151005a142a2ebc2e703ad16e66c588472a2d07ce0f993fa810301bc04045a78baa0a721c3c38728f1167e24e86da8b371af40324597998a150c6d3914c8b03504c6d38cc48a8f01441fc80848a6f040436791528a533d9c0168eac86332a4c3f3831904c6575a097ce97025e3ad2293d0cb06110eae1d5866b0a79149640f85a68193032436c4345868a003411d45179b0e253a287c09b22bd142e085861f287d02d605a842920510b4608682d127ae4542094c10d005a05442588947025102d605a90de87c705444a1402380461da200ec01d07c513c6381862c810700dc041425d826e522a029c0531b5107de12e81f689cf188c04444e58402291c0358b6289bf1a8c64c44d384221e5a1d4c5f5162d05261d481488973165c49541bd84e606f2231c20524290f8e00783e2838316340e0431184e60c420f1c5711762078a0e4c06703924cda21dc525099e2e945f482af17650a5614a80cb0162274a050c4210142106a0eac1d508ee11ac5aa4197887610e421290e48323065c6408f1703223dca1f6c2030e890f561ea87190e3633f21eacd430e4234021c5d17711d90dde01a8e4080e306e44cd8e4f00e10dd61ba85170a222d2a1bacae51a890dae00b805685a70b4c065434783b62702195c1b70195015694a85ff00aa0e2a0adc9b713ed034e069815a85ff2d6c95e42cd853a075c2fa828e8557080c0358e2d00fa01dc0b08ba70e890936101806b1c5a415c98c8c0f238d077e55581df04990a36101806b1c5a06cc0db91c7013205e401a89b2849b328460b8369192d077e35481df06ee0e0c647424380d600d4a4f423b847627b44f8423b88de11e462941eb8506075a0f2c5050a162fd20e5c461051a118a0dfc4f11fa506ee035833c836b01bc02b418595423bf2037c5d500dd060e47380ca83030b3413540fd801a2e12037c06f00f704041f64075845a155445b406f80d620440c181b506620614035807b00ea03f4082810100de0604151800d12d62124307830b0396176c0df81bb229619ac0a384810e9e217c68b869309ca1a120dfc183036a0cc40df8794837706140c181b5066234440da81830396176c035807b00ea03f4082810100de060400681bb12d5072e035884900de00344af8183037e1b740da8331030a01ec03a80fd020a0404155860f11ba07ac0a38d1100d60a8c006896b0d0a090c0fd84d12582175c29383951a4506fe0c181b506620614035807501fa01bca33800d12d6119c70a83d31a2204cc408868503f6134464584770dda4a120ddc6850e3a13440e541b5830a060c035810100de00344b58623155a16940eb881112be06d4aef8aa50d0a133c82a8f4f04c644020dac06f00d600340c1896b030a2ab410b805f0dba11b42d288c910561dd411d4185830601ac03d807501fa0414080806f03020cfc155800d12d62124307832d0656061452488dd03d613ac11880a9081606d456984150f2a1b742f2881123fa22bc6ca81bf0f9506d626f806b00f6041407e807503060cb4195810100de060419f800d12d61a149e691fd1139061603d807501fa0414080806f03020dac006806b12d62664342418380d601ec03a80fd020a0404037818105560a8c006896b1092183c185818314aa061452d866b229e051c3a7829f03d6217c0b888dd14ba28dc349836b1bae49c41a34185801a01ac4b5818314c61c5c52a807b00ea03f4082810100de060415588490c1e12bc294865d03ae0a041128811030a009c2758c95196e06ec51b418594aa0da45318185146e2ddc20581b514ca175c2a385e514b210546c48a5c836b0a8c1ca86851652167c0da418594c61c5c52a81f3030a29647f4841503771ff452e418594aa0da4457418380d620440c1806b00f601d407e8105020201bc0c082ab030a0d941ba868d15cd0616035818503f61a120c2c183179201ac4248185028e2f04269806f001a257c155807b0202229420584eb00ea03f4082818112d617640dd8bc3082a1e720ddcbc90e2e05dc349868508ee1414273418580d6060c5e4807b00ea03f408282ab0c1e07ac0c388dd17862b9c05b93590d09060e035807b00ea0aac006896b065e1c7c0c1818711ba2fb457987fd1021060e035800d12d6060c2ec8810830701ac03d807500de20440358849020a03f430781eb028e0be417f82ab09d600344b5832f02020604151830b06d2257c63b818317f607940dd8395030907960358b290f3106ee006806b12d6040428181b7030b1a140f28581082a2f7a0c1c00d00d625ac38f81f906d2445c3da88230f6e1fb43d9832f1092041407e860f03d6051c5f38529067e0a8c16081010c461aa434592d9132a140c25c83d51c5642e20c0c06b0302060c5dc8baf065e294a0c1c06b05560a8c006896b1092183c18582a71bba07aca9282ff1022257c9008c7706c60d6c205868706ca0e3c0c281bb17922f2c5e1818315cd06ee1978b5717f6) (ReplayFast.packedGroup 6 0x161c0244117822e126a1c3c5731c490dae2888bea867306dc16d84a885fb122c26087690a410be616a89828577514c61b42b98ab618ba158c3870b510a2e04d92f084ab3c247d2422f80d60b5c19e40c9974210d2009c22f002601aca374013845e0b64368801301922892117c22f00ad0326117865101920b64314821505e20cf440b806b0aca004c5c6422f8da20b64064806f002628947bf82b10696194412a86cd0d8e18a410a81d7045e1b7c32588170f3a0bec2fc8d8f1bde0a8c13a427d8d7222ea064c62905b20324a2095090da22894009806b06720a2a064c27d102e0bf4178862905b25424064828b0025032613e862905b2205c17e82f12a120324145c6cb00ad032612a86d105b23dfc1a5827d102e0bc40648637045609e44f58c45186631346f295ee84fb075c10a887681930b648a586290d9a1b1c94585910cd6205c10a81472a121b4443b84a10c1e0a6435c862480270b6400980c9072d004e2bc8629042a0a2c15880130aca12dc70b82bc80270ae440b862905b25424368828b023a4504158802100260d2c2bc8255019208541e882bb028209f41ef84de85771654336855308421184493950105a643cc86e84371e890ae63148579042a115a145c62905b20aec14582d9069615e431495090da21b34363821505720be414c822f0bfe1b7c1e185cf09422eaa17cc5790d9a18a410a85650f3a12dc15ed3ab00ad0a2e2bc828b05730bb417d82f909110a2e31485790d8e1b340eb822f0045095614e82550d9a085414588170a5a17c4325428b81921b1c3668255277e4fc41f7862905b20aec1a582150aea184c334879d06d62d6a12ac62905b203249f882bc81d314c48c340c98c52032436383950d9a0e4c15e82b90042006c09f8255092203a42b08057256e120a12ac0c9072609546628629072a0af401082b90da2440c24281d32912205c17d82cc84ab03241ca83930d9a1b1c12a8561053a18a410a840281d30a2c0748c3884ab18a4064839507260ae415e813f04aa205c183828903ad095606483930c520e5415e8021057204fc304849104aa08543288b5a84ab0a0c12a460981920e4c31483950da20af4009801b042a0fb46e88056891318a410a8817060e15943e540c98ca20322074c5f301d1032614e87230a3e1224064942b273d032628f829d0e46122477f91fb0c52085497f80c9104a1db4101833d0c11209616b86098c120c1a401c80303ad118e07d8462904301ac0db91fb051a3584a3491b6903f00347168564903b040402b46df84e204b436f481b850a4d1201ed61911e2134401e403f928a00fa409c9451025205e36686c70a45202e92492b28c4304ec2bf412b8c4204aa402c47712f9200e03f833a90031bc4391947e8fff27c40358a788ff75a7c8a947f38aea19d41e147eb8166032a3efc14b03351f7617b80568fb301f473147d78cde1db23eac075059912fe101806b097d151637e85450ee51f46007801916c11b660fe95988cf3415c0bd824c889300d40d18e0c837f11240df4091939202444fc465d827a4562193c223064d1686102891705c2045401341c58db21c0a099c1fb0266197438b951d250a4b344038803008621043eb81330cba07ec94286790e2e4d1ca29881d259a18742d0802d038a53920f9c71b1b3a07ca2cbc59718411f3e1a585608f970a2414c46d38da61b6a057c0af1369098e77082631eb11b4e1cb869b0da5027e04f92ba8f932f243b38bf28f8b1f147ec423384663bba0dfc1bf20091f166558f9c88931f1411984490deb1bd481f42339e0208cc77447c59fc21124777421b84363b3a03ac21b00e91f0e10d95288557086c15546cf84361b3a1f2c21b07c9027e10d809e8f17086c3c5453f843614fa365c21b0d950c5e10d83168c03086c30045618436158203cc21b00f11ea610d8c06874f086c1d340a38436028a03fc21b00fd0ade10d82b68f3b086c59142538436094a3ccc21b159d1e5e10d893c8f2b086c740479184362b723b6c21b126d0a4610d82908127086c0494115843604523b4c21b174d118e10d84628b8b086c2e2474184362c3239ac21b25a51c7610d88fe8e33086c78c470b84364582383c21b23e11c0e10d91668def086c78346d98436360a361c21b19291ae610d8e748967086c259400b8436002a357c21b1599164610d85908d57086c3c846a38436223a349c21b10d51a3610d88588ceb086c428467184361c2a334c21b0e0d191e10d86f68c8b086c35c41178436045a2d5c21b0b5514f610d853c8a47086c291462d8512191a23ec47d2c25186e10d87230d321c2a307c21b001a38b48ad853d0c950da64d48cef06d2342a304c22503ad0ed643283b48c0b170439a44c383f2374a1dac0cb09860ed22f6c9bf1da91796b3c8bd90a222f4a0dec5f50c8a16bc2d6911d0379176e56d800d1429174610d86cf25e1078e0a881e28b7b086cb3a94d50cd116e619795dc8b67192c36d457f8436080c73c455f827645622a3c21b0d8514de01b854688f72cc423d89d0885b23746e743b9840623d21c3d4ad21c210b487941cba62e150c0e543258be64c5c192425980723902114c21b284a0a0400c822904b10c7637f831c869315dc2d94277843614da0e6cf051fee0994821406d896201b2048c371140901b69e893968083010403686731042))))) (q (q (q (ReplayFast.packedGroup 6 0x2962e280a487c315241f0454780221aaa296c3f90a59004e00990e68a7f07e42dc40a382021b3a00ec1db0145006e00d801c88770b0421d44d380b2134a174c00f05d10e9e1d384d68a77531c4b6425382fe094a24cc6f51fc111c60e9878a83e315d429f40ed83e203b20b2c27302c9116e2fe890887c315541f0436986d224d21f4c1010e0d0ef608085468147073c051437b854e0c020fac37b001a07d428981c283eb0dec28185db03ea0ef470180dd001a201483c896f2b8618fa1dec1f50bb6140c1bd817f0f86081400583e90d32446c4c084990ab20ef21f4c37b001a18fa1dec0d523610dee0fa85db0a0628641bd86990be632a48ad84131c5a192c30d86dc86f711e42888a1e864f17cc24593610df61bc422d83e911d6367c25441f588f211dc2828a17001a34ea058c0b113ea02dc4e740f597e62e1c07a8af30a260dec5fb80f515e607d41de832683eb0dec3248bf701ea2bcc0fa806b0e06203c499853b08e2590c59486ef17bd1c0e3de94851791147635a91c486f700344f080f515e62e1c23c8513064f24945e440f5864e2fdc00689e108f20c9c5fb800d13c214745e48b8701ea2fec1c1886e864f180c14e8bc9170e0dec193890117f50c9e1bd806b179203d415281d70b4e0cf419d87c910c6036c1ca96431652140c2428147064d1296142825b0d2e148a1bdc00d08ee2fda07ac37b13c203d45f68b8717921c8402b805f0a0a448a1bdc06b054a1f240da964281eb03d403582a514c61f2493a952e81eb2f244f0829d08c20d9496780eb11a6144c2828af317da3cfc93a8bc908161c0c252826b170e02cc1bd80f52c262f7c5948bcf082a1f6402b4703853a1476185800d13c211e45e487c9147a218c5fd85030a0a2fb40bf8f3f24ea2ca4944851d0df33a4c49746ef81ba01bc1ef92810c22100492d93a28dbb132425b46cd9d0a015a365d2ad05991aae010809b1b1d1a8e6d880568d0319541ca82e08cff040406240e98d8e1b34381807f01d104462d68110829b0e2c0a645958d460b7a2c4c6130fe51546093839f018107ce32d83ef0b3a07ca1f8c00d0b3a1dc43408a2687a300342a3805707a20034a5f925f29ae0fbc30782db07e20e7a215c78f0b110fc616d892f28dd0f4600694bf04b212b21aad29d2c0e185a195c5cb0cd10b26574842b1ea50ab650c91b5142903fe00c800f01fe0404a6985aa807f0b2401f42a3987a00344f4423b94a219fa113c5512bbe158a08dc71b0e2e30f2082c50303260caa060c11b0946089c1aa80c10236128c08282270baa06dc25093ab124e535c1a2932d18421aac1568a091fe1089e13b80c0823703042ea811a839b0bb4113411b818204149d582771fd608ec5d081cd144e19cc7f940c18a6e4eac01b80c107a215e40c040c181824eac7f58fef0302128425181b700de04149d5803704e6249c15194d700ee4cb472a86ca818304149d5859500de3fac0c084a10946249c47494d707e2046c0608733051a1b2e504877120cd16569c181808547249c44383ef0989041608283f909b104169d4854b0af20a8c7f58037143204142464355a15a42a42258f22854700dc006859483030b8c0c0422780ee058c113828704361ad403a4181a01e0602082c10118420414035808529ba16ac12d835505c2066c1518ad68d874a5c6f244db82d609cc48c80351cc512be25784da8103020404246b580ee01f46ee40b181621faa357c4e511962cf2338cc1905022a7a273c4e7001a389c89e81d103b2015c15e86af17b9139e89e86e100ad1076273805681eb07f406780f52571048e4068123083a531c74584d68c5f128c5c64609827a4b9a2f8d1bd0ce117a633885b484c7098c7b645cf801a0d222d4c6ef0d6a2f5a27cc1010d5d10ae574842a818313e4a2480c086d702ec275849083cb07941b58bee8b2b17ccabc4591a93e0b321a7c523069e1a4a2b2c0a7055a504a296d3a90a924eda1a9cf2f291d0d0e2888c6886370d4c18d852c842b51cc1a1856501f6040c1fe83f7042a09cc17082e30e12045406a91cf0ae701ac19d42158686159405d80fb007212440d6838f0952085416f856b83ae09c40968eaa842b085427593ac868751cc01c856502060d0c3fa800d07fa15dc02b913d2aea261a2b2d4730072527c29c83fd228a358402b809705c2509c1664539818a14e4716947307fa00e40eb80e309220a742d6805714623aac2b0c09b059914e601091448a631efca4b94a4874b0e941d083a3197d14b64f08a110626280a26fc6370951118e1cf88690c82031477840d98b32016c36140c38072027402d85990422496c061846302060364361415382a6384a260c00d1c5a193c32b8564875343cc35990f4862b0c2c26084df0c2a0a8c4248f13001a199c71682a503ee1a140eb88110ad6015c2d6805f07f60ea498b852d007a2ca465686f90e420c548ba91252c6914b6342852d0dba11cc812452d8d0a14b423990028a5b43b42ee8b0e89bf00342d7856a89830c2c006856b1092075c111881104620034333870509060fec94588bb18fa17a4a80449b834602f405d84eb0d710a9628f82a5054504fe38e813f01a9122600780190a7218e2242c205260209cc06a81b688c31c8c8be44578e4601941e68e66886b033c36c4403839e241a036c58300d9010611a80408093) (q (ReplayFast.packedGroup 6 0x48409981ef0a22079441d843f0333011c52f8bc50e2a06640f98bc484a307bc2888a45026614444ef82510bba2e0a128cbc50e2a07f45c180b324e507ce1c18b8283df04cc090850303ca278c5fa8479179607bc12b81f314ca2fd411dc4d501e907ce0ff872125d507be5fa88fb06ca4c0c3048be9099e03d2099c1210a06003403581e502fe07bc5fa8bf914ca11dc0998bcb298203d20f7c1e50242140c288800d17e21c440358a5f04a205fc5e28133033303d429f87b70f6a1fb4411825d26ee49b426f86ba8267081451541218aba08ec09985030b46048414e8723178a1a644678a670992456c07a88f30a4618dc0f9412180d6297c0f7800d17e22f145c1966124fa02dc3db87bb0fda1d841378171033204845cd865501ea0974254426f801a2fc493e87b70fda01ac52f914101ea0976240848b26c62f8a11dcaef0267140c289887b0d32097451b80f51ce208ec5788477051a1b9473880f5146e227c451813315d6122c8a5826e851b07ec11d8af108ee5474403884101ea0a3431b865515c60ca406591290dda495211dc0f5114200348ad932d14ce13244e18637102e2b8c23c865b065208eca6c425d8a0621ec289806b138611e434c825d0916286c14684a108550a3636d915b06ca2bc423e8ae684bb01ac4e1869904ba1b6c903915b06ca35445788ae7143611f212ec69909fa073c0ec8169061603d403589c303fe18dc32a94a715762baa126cdd1102a00dc027802684874a64a81926a81fb11e423b80fd13a509061b18df30fb5007600e806b048224bc67e804702ce527c356829c8483080c035801d0482058401a87948483080c0b4813b191201ac716801d0d46015c3ec809d04864adc61d8d1b053a38a450682af008e06b44b44217862206b473341778902446a09ac3330e9d00761268135003a0e5461d8c9d0406147c0d8817b251e0e4c1ca806b1c5a075c14e87230992481c25286930631007667e8d1d003a09341b2806b141e080c61d821719ba0e641d1868b271e0b5402381671986346c281851b0cbe1e8468a80b30bba05dc95787ad1b26215c426823f048212043d8881318f6097498289050bbe363c071840b26aa341210bcc3b1a3a04d4126806b141e0e3c31d80b30bba3d5a09ac01d049a0b6c191401d849a01ac5078203252e343400e897f0a06147c28d8d1d1a2a05a495b813b026a327468e830d187602cc2ee8f1a826b330c31b8365071e193c32b8c3b19ba02cc2ee87ad0d8208fc120885318f61e7c36f828f042e32249b2401d92fe0074281851f0a36347468a86891a3a3274126836500d6283c61d80b30bba346c14691d6803b080c9c7824d072a34741c78cdd1876080c94b8d0d06ca01ac5078cc3026a198416f829f05d606c400e8c8904f10bae28d8d1522d202cc2ee87ab0f5e1eb43cf87b1047e0904175890518f6085c2ff8d04849b415c0bd824d19f90c8e0358a0f06ca0c8c68e851f070d0abe61d806b141e02cc64e83ed055e0dbc1b283230a3e34721b7cc3b040648bc66e836f1de10abe1f6806b141e327461d8203034606b42388db50a3e34741c482ae87db30ec0358a0f01663274101882106ca0c8c68e839319ba0e1c0d084710dee36d46868a71198656cc3d1874d01e6017c4974387840606c43af897f03b60aac67e4323987602cc2ee91d306461aa41cf839902fa080c2818af503621be494142af987602cc03593290406474c6618c9d055e33740be81b30a0602cc2ee83238d820a368fa885484df212419d8fda845b154c20b4045907a01120f3c401042a101a051cb5b158d011e28a86ab008e028c28a806b1c5a080c367816707da00949c781e102c2090c3ea82de81470a3428a805f00d638b40b382030d9e0fb4055836511ba240c9c781e705b6078409b8243045a028c03583650156017c1168e2d002e0b6c166924920f610cc84940a381464232116c8ab063632242e88479224614440798bad0e961ee49378764814716f41664047814601ac116829d00d638b410186cf0a2a059c1f6828d03ce04dc00b824303c20b6416d805f01560d949c7818d0582052c714826f1eba00143a887e31fb60b3488c832320ea1284844804720b109be455831b0ee203cc3a3878304dd08b60358e2d02ce080c14681e70d9e14541f68137002e090c0f082db00be02ac9c7818d0582052c0eb82cd151e08b42be8387000a3d743b88f66870f075c54785690ea61cac91486cb063632243b8867b070d1b2e7ee843f1fb1028e28a806b1c5a059c10186cf07da028c1e386aa8147080c9c7868d0146027409e82df1bfe12a228ac203271e05ac28a880b152114560358e2d02ce080c36783ed12aa026c365416784061b3c9c7806b00fa13cc9568167004a1d7c01c912b059a206c66287730c69059e03e851504064e3c03e84f302ce1b3c01c81ad255a004428d86f10cae193c31a840108122e342a288ef0cd11bc651482e08d5b01ac71682030d9e237427992ad0d5a2552367c06b1c5a1f42356c09d1c5206b431a8dcf042a12744b882cc8d5701f403b820300d638b43ca83ec8c1305fc3044449804a112499a46498ab64b8c2e2463f8bea363a30dc2650e5d17f6244874e8ba31c8435643e987d2015a18ec723063916e691083ab1862192c1e68064820b02ac082455982021742238c06b08e1) (ReplayFast.packedGroup 6 0x16342c5946f033212849c184a3098a34d40644199833215d42da858b029a16dc00680c50cd23bcc0188624833315d42da858d09b1053619e857505b60534b3f85b5242e162c2c681cf001a074c24f851b098a34d4649891b22f20ab40cc41d3829a15d490b82db23f6324a0e7c5b7029b0b6c0a681af036e15d40e785ad06020cec30a815f0946075c0cd85ef0ab6100411681d31f722de20e9c00d1c5215148fb8304839f15d4370862e829b0b5c16d8575029a1b845c684a30619053632a82db029a073c17583df190e267a0e7c14d0c2a0b5c19d8953251624848a5853b07ee127ca5741a984e600e4216414d85b60034055830b0c6e08640f681cf03a606a436a814d23be095414c902484ab003444389bd162600f406786d90ba257120a6c5750b5a0b6c00683f7029a358431a414d801a09cc9fa814c843315d42d682db04e6089c2ad800d05ae0b0418884a30346127c27c8401045a002c31a831303c211748ce8053074e13ec18c8b29109e26f4541963d04aa050c10c806708f22a5218cc76f15450c4e30986150a8a1e5c33487dd0f210c462d682db04e6089c2ad800d23f6320c3469145094d0c3613991fb008a0cea182c80305990c0616d82fb84e6089a175c3fb265e477c24181ae85bf172430a866905f61922157d0c108524352026d63d0f8e0132152c04d232a164a150ced71db10a661f88a0c851b163c711831509cd09d68b2898e84df1444891425d8e2614444ab425785b6205c1cd42538f3a06e2121c24329fe138496b420f841e3f1a0c1c1b703050946039869b024d08ee41d800d2219089e30a858884471a4c9e5802125760b320f9c07700fa0ee20f7c3ef0995079616b863283931a0c5ad92e281f345fc3dd40d1853a2f1c5f881ef01a2598c00891f881a3004403580f901a22ea45f881ef0a6903e603582a517e207bc0f240d181f22edc06881f917f21a2c1b68bf9002207220edc20503b606c20f7c23b01a1072629792d881f303d40be806b01f22fe428f83930bc24bfc0eb81c9090903e6068832f02fa07e435481ef2af60e3c07c86870a0604c42978cce83df03441978b9d0c7a0dfc3738bf083cb004472841d583f21fbc9fd41c9801e00641118638838b071450f8d451a0624b46a2800d08ee35220e2cd4508f224b46814199abce51cc4c4418b974236943b7417b81ea10ec18f417783161ae209fc34507020752099c06b001a4812098c131031a31ac2898132826331c40658c6b187a03dc09f8c73054a29ec0988c5d29ea05ec3db85050fda31940bb9362827f03dc53d81c5078904ce61e813118ba03dc53d84d123f204cc0bd413183320724098813e839304c44f98c7118d607eca6c88090e962e1419881c8826330f4075814b129631c463594f5125a1edc3ad879f1082312c0988c1f0cd6051c8bd834482630cbc09887871136130c9ab84111cdd071640787bd29ea30f20bdce5102f63174268819981ee29ea0bdce5111f2252c035813d1896218c2b183df08aa184209fc227053104ce61e837d18262cbc22f8c4b0266549460f8313170904ce18588f91342147453d4121a0563be42259026809b290484b90a5084a427a008c503024204cc0cc804d02f60e540f781c507260e540eb80db040a004415b800d036a4434161401180d60a94008866b03c900460eb820504e204b40cc8489027e07cc008874483e704fc1ca806b054a46c49ea83052a12156c2109320838b0e540dd417b824204cc0eb804d01b60814035800d04e204b428192ff090a47bc007801902f60cec1118987158e50ac03c417b809a207428181b70241013609081330a0605ec02681c5036d07be5cc8b9a838b0484281813302f601340e281ef054a09d425086cd27aa131c594908a83df075c14e804d068e0a942fa819903de075c138812d0dba0a720f7c72304ea1af4990920708ce1d020e2c12102660e540bd833c809b01341ca833d034e0fa2026d3f503ae0a742fa92ff0dfe1c8c18e804d0d260a9477f82cd038a0cd44b482a0838b14f4138812d044a16ca026c1d7053a17d439192ff0a461a5437f8681009a0afc77f82ed059905ee090813303ae0a742fa87230a06080c25f86e3038a1a041ca8903036e191c15f817b22a61a720e2c50302422084090820302660a7439181d70a0606640f781c52826103c07385ff03e64a249ea910f0d2e094c03f816883e745e424885531c45071609081330a0612fc10181d7053a17d43918271025a07cc0d0892f006a36e413b949f1b1e157c0ae81c483e704840998503033207bc25f81d7053a17d410186e30e461a4c3af850303ae09c4096834725120a743918251059a013c0f9807d11b90946281928902f64f541a382030dc64ac425282310aa6152c2ad885b0cda4ea4155830083df140c10181d7053a17d43919379252e09dc9448347055607bc0f9852b066d07ce5ba885a83df443ca0983ab1839066679f8199072a07bc0358da106ee24ba0f7c199072a0a9493a833d03cb2ca47ed41998332118414e419982fe03e2099c1ef0a222f4c2818121026638b40f7851103ca2f144ef829d03e6095c0678bdb03320c9c5f1419983de144409989df0a0604845e281e5053a09440f980470d0a095c0678bdb019a2e3c63e83d314be03d438a81990d6212ea12bc9df25f62e0a0f9c2510a06))) (q (ReplayFast.packedGroup 6 0x18747b383bf205615bc13882c12a6229dca148f9d04160cdc17282f100c617d430a81f10f3a008435e8399094a40347da85870c0a0122031cf9d069240946fb900c80c33ab429482712c8a0a040318061058240ac047919b08b2073a047d5310af2128c813822d044d01867da820d20563d9c77c95010492023c3be87430256408c1df810d0e62018402180b9201a37c48cd84a32a6104ae1608633094254c2031d64505023ed4106902b1ece14a4138821f02563be4124808f0efa018c811849d0241018e3ab8ead077e04343988063000104ae81496451ece14a4812822f1fd608f42bc84a3039e409c250919b223206548118fc705ca04aa11ecfeb1d5a3d9c0a8902b205a074c33985a903d908be81594bf04b2409c113c4332029087eb228281043e050ca8080390512533435c8a3109a615240e7421f801a59141408fb5205640a42b48ead04e204c42d2821f044e08b480a85c30efa1fdcb2281cf204a0dcc0a884ae845b030c0e7422780d60834756902b1df204e4124808f040a1dec3bc80cb0c3620646f88feb093a408c1df810d1d0e1cb4816806305b629a210fd02b06161524518821f1df2112c1e6967c843f1ae410f90270866405492d80c30bed088e32382d50696088c3e742198216187c2dd872681531af4815829d204a01ac2b9928b0151080611b8017205907c63098615069d07b624e902683d70af411b41d183a240920e9cf6720460b4481241d19ece142c7e341cf880e451a0e4d02d14ee4e6a0dac4a105c1066613584a10ce640b20c8cffd05ca44bc250902c82e7023c14d8248813f02aca808c231d5a169c0cd816302c207ac006821b013e0d44958854b02e62ff49d5803100ca17a20b9c1610e460e741cc82ab0ed20b6c218414d88de4c72094c1290886110484741299e3610fc78b41238b9a17e207fc1ad05b902a656585d9109d016606a82e900b2002c3cb897a809b306c04e8bdc802f005c02640a384f225a4048c0ff0905005e00b80911519028661083da802f00c402b80171299024601882bc809b00c402681b50539013600b80310839005e0358e2d0062005c026816b006a02143b58e63277d01362ba804d002e16342da404d8062015c01880170aea387c048806b0ed64eac0264091a56e119a026d67f0eb9005e018816b00fa0fec1fe807708064adc0358e2d009a185430985ad23be1fcc0488e232cea50942d8857f0142009c00b80c50151005ea128031002e172416f84190482165c169834505ba056416183588143184c0358e2d0c2a1fcc33a8031080615d401093f10142108c16f82411b8a165c16e849f019605640c840a180d638b4018857505fe0724154853d0cb10246309806b1c5a185433a80310aea02440508e63227e3ee2050c02303ad024601892b700d60b32026c0310dc205aa018c04d01ee024416d804d00622084026803101220b6c0358575014216d42c681d7018a4c5c0aa85db18450286048804d0062028c19982d705b601ac716830b0c6e1674327811103ae031442e82e702aa0ed46118c21141a289c2e587370cd21edc32d884109ed00c6026806b1c5a00c404880a30142193c29085ad0aea23ac260849f06661854334866d0972490c1fd91c7255a14044b982cc806302842ba804d00d616d4251858b0b1a075c0628669262e00c477940a1809a024416d80a30aea127c09188fb0b6a16342518dc32cfe0ccc101880b058201ac716814b03ae185460c80a10be2176c2249025025240aa091c3330406202c03581670cf211c42c840a38caa0246026806b1c5a15d419b80910c520bb431882f1103e14f437f811103e224543758f7e8123013419b813b00d638b42ba87390b5a024479b82268123013419b813b014646dc8e380910aea1ce42d6806b1c5a192c0eb8397049e1f6a051c04d066e0244368857502761ce42d6806b1c5a229c30782f50c9616e4264872300ee0ff41fd816300fa129c0a684b303d63a2c09180a282bf07f410089f08247048c63e81d6829b13fc24989ca812301342ba833702761ce42d6806b1c5a0c2c0e78227114e4cb40af85030a3e1464251849f01220fec0b1807d0ab205340918ef2829b055c8ef409180d6471c8f2814d012203142c940918a9e05cc1628479138e02420a6c4751fde27f481284790a9d013602681990aea0034aba9211045e188ca378273029a075c19d804503a204e400685470eaa2e32026c14d018a0134486946f009a059625180c882ab0d140c14129a99204a47fd8f6502aa405a094c42f1ffe3d840948ea6809b07b419d833d05ae01340b28e190caa193c0cc946f029a15d400685ad23ee03140eb8ef303a63fa425183b5110e411a0b2c64f28de09cc2ba858f24220bd419583c2809b0664a378273029a07b400685ad0676089c30a804d05ea17140b280c51de50596a378273033207b42d685750c2a184c19d804d05ea148c47582270b8a014c714833d0caa00340a683f7094624a44438a09204d01360f6833b067a0b5c2ba81990b5a51bc0b2865504e6089c006819b029a386459488e3043201347f583f708fe221a10cc8e31fea3fac443843f082608f20f6c29d045e15d4908819b033251bc139814d067655d40228219130e066c0f64219879e2e320f6c1d10fea04e20e9c27310ba089a0e7cf3716860bea0ccc5750b6a) (q (ReplayFast.packedGroup 6 0x30ec5c189f102be31242d685af1f5231b410b8365065a577407c80ca80c3075c0308c3b17060cb463640619876027c05585f5001a38b40478b8313e231bc0af8715075e1b6403087bb019e017c033917f18a659f453c80cb2d3e080c4aa8167125d023e1b281350c2a005c04f800d1c5a31bc0b6808f2cfa016c0d181bc826b027c0558003001a535c878929f0e1a31b461d8b8313e2057c19683b70f761d3407994bf2c7642ac06282812656023a030cc3b13e237a41d84009801a38b436e400381be3d9c006859d036a018409a8ffd000609dc06294bf031a409475683e300121b5c811964514ee07941624135a97e128c13b8a77047a4092030c1b50b3a003403081991ff9018603083c9001a0ddc12540619fb201840a78ffc80c306d40068039297e018409a414f8b3a08dc75686030a52000c7ec814f071a3e740da94d7001a0f2412580c5297e02746178d871fd64cac3918530836b409c815800d088a3ff412c8226833352fc25182e3198d061e0a8838c826b0c2c0b585ed036a29f206fc1d7013f027c54683c9000200440068ef9057a0a5418590270a3e066461180b306ca0642054c06500ad027e2fa84b701be0c2c77c80a900be027c0cc8a8c81bf3f6405485f5096e0fbc0c3800d1c5a06e44088159115601dc03e813b026a193406f857f0d1e0ed40608592837340a40ca80f5036b19ec81240a980ae17d425b8187061606d4140964501ea10240cc8c23205206e4339902d094602a20dccc2306ca0c2c0068ef90166284a0dac30b0bea12dc0c39501081206661e4800116f62e2451e8b82832b3be4a8082310329061e77c8187033200442238000833306645be8ef9156200020ccc00d1df2540461180b304620d940c881958f8a58ec04f419193ae4b3c4ef4187801a3be454683c9275600040088295204e147c02b830b0bc902a60eb8285002e0b6c0c384b70151061e16d8399073e05f4944946e830713bc035829d02df05bc097800d141611e467e416f974613bc115830b02de04ec006823125560dec1f7967f04b61dac02b416f82de0c2c0a1950102e70ef402b416fabb62df2097c4ef00d604bc0b784791a8505be196823a825f27641968a1c825b5a7ca4e412b8ba2448a092c75f073d047610186f70521046e1e4816f0ae215b400b90f6822f049c0be81de805f00bc1e541098c863122047ca430706261203cc95b1ade2d12039cf5f1742054409740638e3e046c61f40618286527c611405b8d6e0ea2024c04f00b6101a009c5770b69000e2b4902a8003075c138812d1ffa012429b93ab006e3d9c80690290776160c001801305020a1c0278fb5010201ac81280730002018c030902b1f8e300c81691f30d3d00067b38537201a4eac8148583006e013c040814b204a3f6433d8001204601ac04784dd00f21d5c41c84a1205a150424e80b98a22409a03cc037009e4094040814b275640a47ec867b00d614dc7b3900d0b06000403c9022811f3d9c3fc875900f300140c6849d018a37c2039c04f0a6e00dc040902502964eac814900d0b063d9c7f580731fb219ec03c9023000312c48e887f10ff21ca43ac800107b901e621e84a1198d01ce0278537006e02042d8806b275640a480685830776018c0b1821b20563f1c0c385690b82042c1a086531d1e186408b902280273ff40eb804900064eac29b900d0f8a3e74812801300e63f1c70d9023036a4eac8148537201a40947ce8fc71c36066481140738fbe409429b8003275640347b380730a6e40348128663205207240cc826b0af218a481185a50dbe196425884b7196101ce7f593ab20520b5c81686731bee16a40f6902280273ff429b900d1ece00dc0cd816300e63f1c16a801280e73ff49d590290a6e403481585690b063d9c70d90230322169c301833705b640b433985252789000e9d58537201a3d9c01b82c100e61f147ce90250006066c0b180131f8e54c470d84a12045004e0099023023a45940dc80e30f51004e6fb902d0af2004a001c0731ece00dc29b8a77058a15e40cd86290dbe40347ce82c10296058c00180e32baa01e46c740039fd640ac1388109023a045481182831c0e3ed40a187d30b821d643bf8003048e0dc409240739ece00dc138812d009e020403580731fd60b1416580631fb101ce138812d006e013c040808500e615e4035806100260b0a039c789039a54c2031c24d039a2dd2030c19b02c200dc138812d0c5a0a1c0278b7504363e9c2bf86b504ad01267fe81eb03ae3ff403080492046018c0398f670a52023c054c1bb0539023e2fa8615011e094c8b2407380c2012481180632056005c8168feb0d6629dc03980a90286167c60b407380e653cc0ef40a99d5a0184024902300c640ac00b902d1fd61acc53b856f03a204741ab84f10cd202a2031c0492046018400b8f670a5208540318c23093a060a031c2d51f8e042c1078017042a3be4160902b205a15bc75682710d7a40341dd804302e63ed41188f9d0b0e08643a888732049012603080171d5a40ac7b3852904e212041df810d00921af480680430172018c16a8215041e3f1c77c81731f6a08c47ce8e1b204902e68168ead03a63faa031c063011f3f1c00b902d066e0cf4172814b152d018e8158017205a15bca14833700c617d430a879d072e0e640c686a91a9d01260308017205a) (ReplayFast.packedGroup 6 0x14cc4d68fe7005a2b648a3828100523bc2016c0c11d4a00b47f98fef1f2a2c440c34041806601047f99473009901060218fed0b3a3fdc30e8fef01823a947af8041021a01b47f340438942010c24e8ff100663fdc51a86db0d62352a021c04d28e600ce01980c1080e010c251804080873fac21f8ff080833fdc7f98fef01823a947af818100824f647ca919b1f8500ce7f780c11d4a0fdc7f38feb008600cc7f884a3093a3d7c7fb8fed005a05444d6861d021a12c424387e90fca1cfc3e6806908e60f62026cfeb08863bc2019c43f1fd500a66108104800b00cc101800d005201340be85ab000a51a449c8bdc800b00a40438003001a38b4019807d040601340be85ab00524eac29b92b70fb205a431091df068a00149178279145a075a002c04d0066535c0be8005013602741b1807110860232026c029001a013402d85f32af2018401b8bdc809b0134045803300ee0034716807d11ba00a41018005256e05a46da82b7051a4e3488c8c7d0006185c305880112d20d12026c03300ee0034716807d11ba197401480050106022439192b70fb23f6c0bd8003009a4eac24c84430ac208ca044c0330052003471687d9009a4eac5ff40838066080c95b8db4805300cc1018005245a00a203ac345000500ce01981d70006003440a949d1ba238b4043931f006e020c1268a6b0c7d00ce002800d0642000a002c005000601d40198345011202044278fda8113003413f847913a90206aef81d680eb028410180050d8605bc7ed403598ae135453940058112001403a8f13001a38b432e80350b5e0fec18a81d71ba2185400b861301460ae4088824f0b2900d60068e2d00ea197440a8dd1000a3c4c42480350102051402881ee806b3d74160818d006a00dc7448fd304f22b5c1c7811904b6042c2ad82bf1f8101d604480750143080c002800d1c5a4adc3ec8047271e146c046c00d0006075c16686710136029c3b8931e80eb0224006807507f60c5400181d71fb631f44434075801a01d4046808300061364443408d80ea00144a681bf1651021e006804d293a2f7203ac089000a00347ed807523561bcc0018c27060e078402740759fb600343b88002809f00342f9812d23be0fe448640058142003402f855f000a22ac644831b0112011c28f8503025500160508203001a38b40278169051a075c11882870abe307488c865d029609c4160818d1eba02e401a949d010e023402394bf01fe0014171896900ea1d44216833f0eee3a241228e13209d02e67ed800d1c5a25fc13c8de500fa477c28d83ac814308c40068e2d0e660934050800d1c5a093439982310582063405c82b3019e02e41c78395001a38b4126873303ae0a1c11880bf095612b417e928b1c8902e60068e2d049a1ccc11882c1031a005c74480b927aa033c05f81c71181033e40888bb04c6054c31340b9802e00cc1ca800d1c5a0934399823100be140c1ff915d07be02e405fcfdb04f2213a05cc8110cce04ac34240a99c52016a047c05b064a039c08e817f084102260b78089001a00d4019876b077a136c05f40899fb60224047409fa3be016a047c05b039609e2044c033256e100c29b82790462022408e86f7037e2f3a044c00d0c823bba030c5f3001a04b202dc5db0005014e00191ab0bb500ce00680888007000c81480df00b6003404781430136451404780df002e29dc7fe8053205640b47f58f670d660184019861d20464ee4125405380b6023c0a1809f0506014c30a86130452048c125409f80b6023c0a185430495023e06f805304ee023a048c7c10f26328c7e3408f811e037c00685391ff9023e02980df002e003404782d5066e0bc49fa81f0811f0d9401fd02b205a3ab47b3803f1f8d0186222902680a70184029809100ad014e02d8061019e027c2c78053011e54040068e230922031204fc08f00c2015c048800d256e0b32047c061001a38b402b80df006a024404d83c7193e05a2030c0032052015c02d80610286308c006828b062a3f62030c05b1846050c04d800d1c5a015c01a8e630515016e00680cf002e027c06f80ab011e016c60482e313c9016e06f80ab011e016c2818061001a0c2c43189e8811f016c281808f00c207fc96e88090e96027c07c936701e6017c054830b00b6140c03088630006075cb3e8c352bbe0aec61f40a99fd60804359902a811f027c067805b0a06023c03080171882218c18582e302b1027e02d800d03ae52fc04f405b819e005c0068e2d00b6023c8ad8699114e31242828c4680b702e402f805b01f200041e480cf002e02a462740b981f2000406f83c9001a0ac41bb82a080b702e402d40918122037a02dc0cf002e03e400083c900b6017c0548c4880b700344f880cf002e016c06f80ab01e61d2c3dc8c6d0e1e4c2461d40f9970603e47fe800d019e274c00b81d716f6027c39080ab04b208547f48159086a2dfa07cc0cf03ae027c00689d316f602ac07a871b01f20f240fe83b70f761d3407986a1002e01945be40f9819e2dec07a871b03ae027c055800d13a6005c18581590d7e03cc3a587b926120d9417140cf800640a2047ca7503ae023c00b800d1c5a033c8ad9081114e05ba067c09f002e1e940d694f2811f027c00b8723001a38b4185967d0b5a16bc7d494bf1ccd018600680610e46075c5fe809f002e02ac391800d1c5a)))) (q (q (ReplayFast.packedGroup 6 0x2f145fa88330dd215741d9404d807e011400c830b16f62e0c5c4804d2a4e032a022c061002a02742bb803f00664e8c035800d067a0cec02282d500c5027601f8061006212b425580190002394c4164091824e00a2034c03308120102030c033007e024403182d500324a4c0308211046201042038599073a54548aa4061808200cc203803f0122018c03582f90616000400683d3006a034407a847717c62f140ea8a5e803300640318090803301a401993a3007e01ac00681d7235a0e5c06d879b05aa018466282311fd20cec17c809d0b6e20f4022825b0aee006431a409d80c208c40eb8069198a3fa4000800d006a0872030c03f03ae01a41cb82d505b6036c8d6800100d60034147833b05ca0bd438c84ad0e76027402086ef014204c403080cb0146181c87e84511f0d028e7c48f51032643fa050c03325264e8c000806b001a09f46f58263129e1f9c565912f0c0e1104785409d801a12b439d803325264e8c000800d068a043c13e808f929e19cc3f3406980664a4c01f806b0bc10106006804100d102368dd81890136180417b86b8811750b46d382a70291020e16d8f36808300042ed803f061600cc03580831c22291c0448ab719fa2d2c38f961b0f761ed43b087b10f06023404780411a8a04241218d3904da0dd405b823f01150106048808f011200cc0418e11001a007c45481dd008102460dd803e811f0224624408d891e3122044c47700010106006803f0b6e0104185806b129e145c05385cd04b60be4044839121ad0226006803f0b6e00cc03582f915a1020e46180ab007e0c2c0008033001a11dc2719631112a1c7c3dd87b50ec21e0c0448083007202f424681c3091e09842ec826d047e022c21c8ecd1efa0544869408b833e587465290512859022606e8001001a006404c809d01765a7c24685fb04c21bf495f4083807e0004b18830b09c622543d987a708ee003424680c701120514041408981ba081435c866f02fe05e4488930b05263062041c00108ee34c40638205001a12342ec803f2c620c2c27188950f6e1e7c3d980dd03b213ac665866119720a7c04193171fd2015432285810a1e1592041c71f074202ac24b8c7f0bce09ec409899119cd01f607d80bd09360dac79c4077894604842bc84a1094601f40358e2d025200c4041808b00ee286449383cf02ae0f8404691c7071606dc8e3806b00ee249c50c8e2d005a11ec04491550dfa504c315408d80d60fe414b4077836e01ac71694d701124ea401b80c100ee0de4653408980d6471c044408b85ae51c2044c1b706be329c3c2408389460b6c092857900d638b40b193a9006e01dc3a281e880fb128c03e946f025101f625184a100fa2ba499f407d819215946108155109e020447e407b8ca2195434d86fb00f64a1c8e5888d04e901ee36286c710421a6403e865504a2113c0c7806b0c6e1a6c16980c500f631d4794843318423314790407d8d8e1954362882104a201ac0628f27216e110c854407380e60034a5e407380e647bc03e86da80f712f444284ec80e70034062800d00e6075c0d381a1072a4fd419b833d1b6a039c0718def00b501ce03d807302e61b6a03ec017096d01ee0068e2d02ba456c039c017001101be0378a1e80e31c8c2f987192356005cb3f86d303ae080c7f480e7062e2afc047406f82de00340378d3f1a8a01c49e4406f80e6352c0b7800d1a8a01bc038876710c634dc281860880e70dd40fe816f076e1eec5a8800d099a24c4038ca1f08f23512037cd4b038a2af2036c06f186631e4066806c80df07fc67e406d81660972034c29d000235040998cff025e07d43324063807e0106020857280c30004019806b11fa0bbc203404d801a0004035822129661bbc5be4041806601ac9d180412526259ca4d8001001a0134610881b198a22a46b3813f00e50136019806b2746010494989670002013440d8cc511520d12026c1d7000217fc1a2404180664a4ca4d8001001a010488c803f05da1f841ad8c210262013400b940e809b013423b8d46809b3fcc3038ff4808703f45c140418462075c98b800118420d1201ac033000200beb1384431215001e0008033080e176a000c007089a40940eb806b1022010c0008a6f11fa0034098806b01d6213c3ff95df12c600d2000c06b0066015c19d82e5008601340eb8811001a04c40318001008230ea000c001023609c40068131115a18342f187b70eea00040198ead047200bc9fb91d4809b01ac2864043801a2c542ce803300d610241e480010a19010661f8a6f0b4a1354a6c81fb18be201c3769450807f015c019c5d500f601bc0c14007800e0034098806b01a225ac000806b00663f6419e814305b60102019c1d7050200cc00083c917165932019c1d7050200041e4800d0b4e30acb224007801a04c403580d112d60004003819518463f64311801706ca0cf416a803e800f003409880d100d625ac08081d70002152c0358033002e01044c68da52c9a40ac19e857305820b9415380431fd640b47e38c030d66001a021cda50202593404d800d25620e4435c82f70e4a1802020c06b02863f64816833d0ae60b547b382e5012232ca019c001079201ac11b96450af60a04a378142805b3fc47f5802908723f92014cff50082128c7f880330082005c7f985691ebe15e40218fed1fde03047528feb0c0e) (q (ReplayFast.packedGroup 6 0xc2c00180770162110c3399042807b0f3c08292ad1b4203f4a09911901f100564178efd009a035a008c01101960fbc2f984b7002a1024002803d1fb600fc4088fdb000a22ec5d082311cba0e7c16c8303015e3bf201fd69f290d00f600880cb002a1024002805f01d617cc30b870d07ae12dc001803d017a01e442785c707061eec3b0874d0ff6021c64d8b9f04de00fc33d8b68807f03b407840158022032c1eb83ef0be612dc0018015006e00141fc855101ba4e440e58021017e17f404584790b7d005602b80118196066c20383d308120c2c1eb85f3096e006c0018603067a0cec03e80150fc2016445d8eaf018600fc021801103aa0a8a02cc0bd00f2213c05985dd1e05005600a802f1651005641780f51dfa0054026c0ef08863b7200ac015009a075402c40c381de3bf203ec3ef0be65a7c01c802700fa0aa418480c301c9032e09082bd0be6006c001805709062f7434284790195048e00b80648243005c0eb859b18f90476391929f06a904560fe800c80df09dc034806303ae17d408a833d06760e3c03783ef0236124417980f90a8e331408684090151046e0f08287234101be08a806303ae0cf416a833b28de035413b80690c2a085403781e1050e039c02d834d0801045603181d704ee01a40d081ad034e04546da892f071e011c08cc2e700b504560f091b680df018c0eb85f509220bcc17b80f90a8e1802000c00100dd04460008190821f0004111410d8002451202ec4b500b9042e00082ac816300040584109896a0442083c0010d5d04160008258820712d415c41018002118a07fc4b508ad02be00080ae81fb12d431040fb80021dc207cc001059903ce000815a81d700040fb40e3896a0572070c4b50e01037e000888681bb12d458f40db896a038206cc0010c81035e00089da81ab00046b040d18002289a067c00111d1033600091fe8197000433340c9896a1a0a063c4b50bd503160008a0c818312d45ad40bd800226f205dc0010e1502e60008fac816f00044db40a38002527a050c4b512a9027600088ca812712d4475408d8002554a045c001136902260008d2680fb12d4275406b896a0f1a034c0010189018e000829c80c300044fd4027896a009a02cc00113b9013600089d6808700044d84041800227a201fc00113e900d600089e680670004510401f8002282a00cc00113d5005600089ae802300044f7400d80022732003ca2f0003004400c8001006603ec1a2801f232a00542ec8007032e00d421390c4800f001c0008033068a0054236847701f6007c00c800d0a3e06b46ad82a50706341a00ac03301f6007c8ca800700020d1401f806b001a359c185801503f611ac6aa8505006a147c6af88f71a0d00d600c8001032e0aba00fc007006602ec05e801f0032081401a40158066001c05e80410a3e010c0bf80150d71010e0068d57006600640008d71232a10340cb90c1087e4312020c00d000235f46838007000200cc1a280fb017602f400f806b001a359c00c8205007e0c2c0fc88f71ae200d60bf851b1822191402140338032001c1028033020e189477980d712e900660038205006604e400c82130422007c2ff81d68033010400c8041000e081401f803300d6101c026849d094600d405d81ad034609cc00580fb00fa168419a4035808200cc203800700020034708821d0ec600d2026c007040a00cc02681db020d01360208033080e0f3c0088007040a03ec05d80010066003410e80d91275007e0008f2b131611ac4d140118082075c43c8010802b001c05d803f001a3aac00a80d0803303ec00380bb017a081401f8033006200642e780d90126016200cc03f006600c40f381ba8023001c102803308ca02ec01f80bd01ba01ac0eb8cc11fd24c5c00d80d901aa01f42ff8115066a0b9c1c78580800f0034008883d007e00c4035833d0032001c19d80451b4a013400f8eb3130d01360068011107a006401f806b067a0cec0038031008a36940eb82150582000401980eb076a3a947af8eb30bfe3f947fa834503c6062a022c2a705c100460038011005201a2008c001001a04fc00c8cc11152496c0344007807e01ac19e80110722007c16a833b003200340eb8007008a1ae417982f7130e151c3008cc5040d0116008803f00d60cf416a801f0722001c16d833b0032533401c804505ea1c64256404583b200fc035833d05b60cec8d086f312c1001e00c81032722001c3468176800f075c00c95af007e01ac19d800d05e6051c4c385471832096c22d83f5107a001a008c03f00d60cf416d833b00220064019804d0a4228240228039042a533475882f30d7101361ce800d0e4a00fc035833b011a0062022c03f00d613d419e40438066100402040118022010c022800d01a20064055800100d611dc5e28a5f15de2fd438f819f10622e6c1c88bb48087000402180192b5e003410e80dd04760344055806b08ee2f1452f8aef0e3e1ff40cf88310206075c5f58b9b176a577c04540458d5215740358a47008a08fc354800d01a20064055803f061600041a984770d522f145c182090f0220da022c6a9003202ac01f830b00d6291c0228bc515de0e1441b87bb0ec22acc0ce8bb502e205d45f586a5243650b2022c00d0112034200cc001001a01140688477003200fc0308045009a3cbc0358a47001a03442ce830b0412) (ReplayFast.packedGroup 6 0x2202016c46b08f2133c019401d802601d200bc00900ad004e0018005002e004c00e80a7227633146c38c2f002208ec74f890b2c4e0994588941f0cfa0e3c06c401d8026005c00180051842155c4a7801d002246ac11d8405046a075c4599317153e466c40082db066600f4066401d8026005c0018005003a1014067401d802600146108bff0e4600748dd802d1b4251ba016c003000a00fc068401d80260014610894f000603445ff8723006a106a009c01d00b600dc00e8005002600b461081d70c26185400b85af0b5a0cec19b880d001619a495691c7051e486c7d385d3015900de00e8005002600b40eb86130c2a005c001853b00b616bc2d680930cd201fc45d866b051e4ab406f401d800a004c0168c210c26075c2ff8a9f05e6039c30a8011262e015433580a509ae01fc018914b003a12b436481ab0129004e0168031227629ac008858d00260c3a016c057002f000c0028009002244ec01693ab002e22ec3f3803704f219dc068403780ca0022016c0050012004489d8c210006253c016819b02c6075c0b08bff157e1c8c068841f006b020c01e402d80120044001800501f609e2015c3eb00b500260048037004b00145464009810a012c046809e800b009400480050cfd009613b800880434eac03240098012008402b803100ca002402b8031042a009419e402180ae01bc01080570012009600580688043015c19e833b001200c4022800900ae00c419e8215067601cc010967f00620bc415486690d4e24841b3402180620b8419e4009a9ae015c0158231004a0bb40048021081200d41ae82f300e601a40eb82870ace1e5c016403584620bcca6b83ef000601cc055836503ae046c24891bb17fe089490d88bf0e1a0f440b88e292a864c8c599402b80ae01bc02b8009067a009417280211d12535c1f7840900e6300430185671fe62c44b218042804b015c004833a8043015c0378021002200240868025012e03e40148057008e043404c802501aa041403780eb00720c2c03980ab06760cf475982ed05821284251835b169e03840698369006a0534033874911061d6c089884f25360d0c62d40218082015c0048021007201bc98a805b1d66036c01280f8804305e4010803906760cf42b582a900561284170849107de046c0eb404d81b638a2020c0390fea015c00487550172025c05d80f88013015c0048040808f033c001400980ae01bc023806901aa080c00481a9081101060008068806b03cc05b803506da0102023c92f00d1010e75282cf209500f63f386731175009e05a89931e01009601c80a2803f25fc1a3875f055607ca00ec61307c9006e2a68102801303dc0048047003606b41b28011255a0ccc0058a910a0601d400f801d227603e200fc0f5019e04440598184803b589c48584371ded006e0048167040602849568047001619e42048105013612744b880f88017018c30a86130012006c279800b066600c400f87350212097c956801c803f075c004800b0006184c008801b06660c2c101836510164ab4147823f068a034406287370f6a1e0c133844304d1006e00480310035002e00480310016006e9d5806500c5002e8d983368013018c000c00900020e3c01e40018002080c00481a5066e36d4458805a80130024000805b0666075c28d867080130004101801b003e01cc0d1800b001204dc09e83f30a9215545a191470f190026004801f803600042818203263248bc0d7891b003e017c0288337219600940139165058e30341ea806122463292013c203157626e41f98555062d009624f94551372149a00fc1af20ae016c0008585123606bc00d82030ab659fc3eb805309e64a5433e401b866e016c2f9801b035e119a00dc13b0013016c00088b10f2d000600081b700e60092000c01b00020024013401b803600061ca806f0001006e018801b0732370c19b9207027601c402d401b840605f400d81b2803b080c199879905c100060018043036e080c0d8817d07320f5419991cd009a000400e801f1a06550c173806c800306dc1b2817106160ec400087bb0f6248c42408338809b175c0444043836e080c0d8817d07320f5419983a506ca47341a3830b0a0e0ec400087b3000607d43d38d4318924c2c6738d39199617d4173868b191a197c6948813047e114c14791191bd900fe04788ba804b009c1018025007b0ccc08c81d6804f009c1b28117232d009e101802d073205f400dc06f0361005604e84e5022a041a003c5030a321a4400340118022020400a4011802217cc00d8073096e1c8c071866903ae005c903846918fa3fa407383fb0d7a010c8e38fa7007630642ff841509d2043c035811f004d0056008803d007e05ac026803d007e00442048407255a38a408283ef0006075c02c804f02ca005202cd2ad238e080c4978db5266a0b9a00ac30b009e2e8454283c1002a0ccc88c404f86161a3c88c8014809b00f401f8011008600c4956859b23bd010e0b58010807f075c073804e807b00f42f987fb151a14b426c403d802205ac01e8123081100f600892ad190a38a48ef816b238e17cc00d86bd079e0f3430b94d7007a010c90d8361076a3fcc008816b255a477c35e94d70be6006c714803d238e32141e783cd0c2e010c90d8361076a041401f8ef08087029c662941323ee009c03582b509261254284403f820a))) (q (ReplayFast.packedGroup 4 0xe7c251801e801f000400c85f5002a00942bc8017002600143688817066e007c17a82f7018232441cb40018032009400a80170016001c0048001262a12840f484a3001e2aec0748033179d006600b801b00020064080401b804a001433c80910033005401280170e4601ec46a4015802600147798003002a033c008823a802b001c1f78017002a24bc19b8013005e039402d8049023a049c3478028802b0024008800301a2003600580070026001401386732086110c2148f408017004c0028988800f000c0108011000a004c00d80230042001c00b85ad006200742bb849d01fe00640018013238e002c0638a09000a0b22003c01b0042004400180d1003a16b42bb80190c26005c018859d0616004c25485030056471c00580c5018e005429093fb1f521c643dd83650cb61d84a76802d006a00340038344806b11bc5a996771aa500ae01080110006004c002802381be262200dc017004200741fb81410c26185400d83cf0b5a15dc00c801300564ab494380c90452075c011805c8057005c010801d07ee2182010c0130055007600c80030c26005c0188013000a00ec00e810b00b60704734804c803b048c00b4019802e00c40108008802f005c00880030026001407d931e8027007400880030026006423c8c48805f00140174033800a) (q (ReplayFast.packedGroup 2 0xa000c00500263bcc001801700020c2c00682db001e01da003c0170336005400880170016001c1858013000a000c7798407068a033c06880df07ce00bc08e823100ee00fa00ac0030016001c009805b2c860394017400180020cf400b40018002075a007c00709461cf2000c025002a001400c8001001e) (ReplayFast.packedGroup 0 0x31800700020024956801301510006008800101a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38930 : (runProg 6 (evenMask 217) (s38930,get4 s38930 0) p38930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h112 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4827 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5323 u86 86) u112 112),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2855,(R (R Z6218 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z188 u84 84),(R Z4078 u96 96),(R Z7669 u104 104),(R Z188 u84 84)⟩,⟨(R u88 Z1156 88),(R Z4955 u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z5495 u112 112),Z2083,Z2083⟩,⟨Z3095,(R Z6680 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z391 88),Z4314,(R (R Z7846 u108 108) u118 118),(R u88 Z391 88)⟩,⟨Z1388,(R Z5080 u86 86),Z1388,Z1388⟩,⟨Z2347,(R (R (R Z5715 u36 36) u96 96) u124 124),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4584 u36 36) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5202 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2596 49),(R Z5872 u124 124),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3527,(R (R Z7154 u74 74) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7271 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z943,Z4877,Z943,Z943⟩,⟨(R Z1922 u102 102),(R (R Z5350 u86 86) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6515 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u84 84),(R Z7705 u104 104),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z5002 u36 36) u96 96),Z1236,Z1236⟩,⟨(R u106 Z2170 106),(R Z5541 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z471,(R Z4414 u124 124),Z471,Z471⟩,⟨Z1406,Z5114,Z1406,Z1406⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5751 u96 96),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z6984,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z705,(R Z4696 u112 112),Z705,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5236 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2658,(R Z6012 u108 108),Z2658,Z2658⟩,⟨Z3577,(R (R Z7184 u18 18) u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7291 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1025,(R Z4911 u36 36),Z1025,Z1025⟩,⟨(R u38 Z1939 38),(R (R Z5372 u86 86) u96 96),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2986 u42 42),Z6599,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4212 u84 84) u96 96),Z7744,(R Z295 u102 102)⟩,⟨Z1288,(R Z5032 u112 112),Z1288,Z1288⟩,⟨Z2230,(R (R Z5598 u36 36) u96 96),Z2230,Z2230⟩,⟨Z3202,(R Z6822 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z551 79),Z4490,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5146 u96 96) u124 124),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R (R Z5783 u36 36) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3370,Z7015,Z3370,Z3370⟩⟩,⟨⟨(R u15 Z730 15),(R Z4749 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5262 u84 84) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6096 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R (R Z7215 u18 18) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3885,Z7633,Z147⟩,⟨Z1085,(R Z4934 u84 84),Z1085,Z1085⟩,⟨(R Z2024 u104 104),(R Z5407 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6643 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4269 u86 86) u96 96),(R (R Z7801 u104 104) u118 118),(R u79 Z341 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5057 u84 84) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2300,(R (R Z5661 u96 96) u124 124),Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R (R (R Z6884 u18 18) u74 74) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z599,(R Z4542 u96 96),Z599,Z599⟩,⟨Z1497,(R Z5183 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2538 113),(R Z5853 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R (R (R Z7043 u18 18) u74 74) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4782 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5298 u84 84),Z1797,Z1797⟩,⟨(R u63 Z2808 63),(R (R Z6188 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3690,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R (R Z7256 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z4848,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5328 u86 86),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R (R (R Z6226 u18 18) u82 82) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z192 u84 84),Z4090,(R Z7676 u118 118),(R Z192 u84 84)⟩,⟨(R u88 Z1162 88),(R Z4968 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R Z5510 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R Z6695 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4330 u36 36),Z406,Z406⟩,⟨Z1393,(R Z5085 u86 86),Z1393,Z1393⟩,⟨Z2352,(R (R Z5730 u96 96) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6939 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4636 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R (R Z5207 u84 84) u86 86),Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z5934 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R (R (R Z7275 u18 18) u82 82) u104 104),Z35⟩,⟨(R Z965 u84 84),(R Z4890 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1927 38),(R Z5355 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z244,Z4142,(R Z7714 u104 104),Z244⟩,⟨Z1264,(R (R Z5008 u96 96) u112 112),Z1264,Z1264⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R Z5549 u36 36) u124 124),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3177,(R (R Z6755 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),(R Z4430 u36 36),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,(R Z5125 u124 124),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5764 u36 36) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z6990 u118 118),Z3318,Z3318⟩⟩,⟨⟨Z712,(R Z4718 u112 112),Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5244 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R Z6031 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,(R (R Z7189 u18 18) u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R Z7346 u104 104),(R u1 Z104 1)⟩,⟨Z1046,(R Z4919 u124 124),Z1046,Z1046⟩,⟨(R u38 Z1943 38),(R (R (R Z5378 u36 36) u86 86) u112 112),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2991 u42 42),(R Z6611 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4230 u84 84),(R Z7750 u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨Z1298,(R Z5043 u112 112),Z1298,Z1298⟩,⟨(R Z2238 u108 108),(R Z5611 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3213,(R Z6837 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z562,Z4502,Z562,Z562⟩,⟨Z1471,(R Z5152 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z5787 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R (R Z7020 u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z735 15),(R Z4757 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R Z6132 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3990,Z7640,(R Z163 u36 36)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4938 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2029,(R Z5411 u86 86),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z6655 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R (R Z4274 u36 36) u86 86),(R (R Z7823 u104 104) u108 108),Z349⟩,⟨Z1366,(R (R Z5063 u36 36) u84 84),Z1366,Z1366⟩,⟨Z2326,(R Z5669 u36 36),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z6901 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4550 u96 96),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1502,(R (R Z5188 u112 112) u124 124),Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R Z5859 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,(R (R (R (R Z7048 u18 18) u74 74) u82 82) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4788 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5302 u84 84),Z1808,Z1808⟩,⟨(R u63 Z2821 63),(R (R Z6195 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3706,(R (R Z7240 u18 18) u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R (R Z7262 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4857 u96 96) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R (R Z5336 u86 86) u112 112),Z1886,Z1886⟩,⟨(R Z2885 u24 24),Z6255,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4106 u112 112),Z7684,(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R Z4977 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z5526,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3139 63),Z6707,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4354 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1398,(R Z5092 u36 36),Z1398,Z1398⟩,⟨(R u38 Z2362 38),(R (R Z5741 u96 96) u124 124),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,Z4676,Z688,Z688⟩,⟨Z1533,(R Z5222 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2632 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,(R (R Z7175 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u1 Z40 1)⟩,⟨Z978,(R Z4898 u112 112),Z978,Z978⟩,⟨(R u38 Z1931 38),(R Z5362 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2956 113),Z6560,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4168,(R Z7724 u108 108),(R u38 Z262 38)⟩,⟨Z1273,(R Z5013 u36 36),Z1273,Z1273⟩,⟨Z2191,Z5574,Z2191,Z2191⟩,⟨Z3194,(R (R Z6760 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4454 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5775 u36 36) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩,⟨⟨(R Z719 u74 74),(R Z4735 u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1628 u24 24),(R (R Z5248 u36 36) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6076 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3613,(R (R Z7193 u18 18) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R Z7437 u104 104),(R u65 Z118 65)⟩,⟨Z1065,(R Z4924 u84 84),Z1065,Z1065⟩,⟨Z1978,(R Z5391 u86 86),Z1978,Z1978⟩,⟨(R u106 Z3008 106),Z6620,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4242 u84 84),(R Z7759 u108 108),(R u15 Z315 15)⟩,⟨Z1307,(R Z5047 u112 112),Z1307,Z1307⟩,⟨Z2249,Z5640,Z2249,Z2249⟩,⟨Z3222,Z6859,Z3222,Z3222⟩⟩,⟨⟨Z580,(R Z4522 u96 96),Z580,Z580⟩,⟨Z1481,(R Z5156 u36 36),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z5826 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R (R Z7029 u108 108) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),Z4767,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1761 u102 102),(R (R Z5272 u36 36) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,(R Z6160 u74 74),Z2755,Z2755⟩,⟨Z3649,(R (R Z7227 u18 18) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4054 u84 84),(R Z7650 u118 118),(R Z167 u36 36)⟩,⟨Z1129,(R (R Z4942 u36 36) u86 86),Z1129,Z1129⟩,⟨Z2038,(R (R Z5415 u86 86) u124 124),Z2038,Z2038⟩,⟨Z3083,Z6663,Z3083,Z3083⟩⟩,⟨⟨(R Z374 u24 24),(R Z4292 u86 86),(R Z7827 u104 104),(R Z374 u24 24)⟩,⟨Z1371,(R Z5070 u84 84),Z1371,Z1371⟩,⟨Z2330,(R Z5700 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3248 127),(R (R Z6906 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R Z4565 u36 36),Z618,Z618⟩,⟨Z1506,(R Z5192 u124 124),Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z5863 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z7107 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4795 u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,(R (R Z5307 u84 84) u112 112),Z1814,Z1814⟩,⟨(R u127 Z2837 127),(R (R Z6204 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3725,(R (R Z7244 u18 18) u82 82),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R (R (R Z7267 u18 18) u82 82) u108 108),(R u65 Z24 65)⟩,⟨Z922,(R (R Z4864 u36 36) u112 112),Z922,Z922⟩,⟨Z1917,(R (R Z5341 u86 86) u96 96),Z1917,Z1917⟩,⟨Z2912,Z6455,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z225 65),(R Z4114 u124 124),(R Z7690 u104 104),(R u65 Z225 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4991 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2128,(R (R Z5532 u36 36) u96 96),Z2128,Z2128⟩,⟨(R u127 Z3153 127),(R (R (R Z6731 u18 18) u74 74) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4384 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,Z5109,Z1402,Z1402⟩,⟨(R u106 Z2380 106),(R (R Z5747 u96 96) u112 112),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3270 63),Z6979,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,(R Z4688 u124 124),Z692,Z692⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5230 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z5999,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3561,(R (R Z7179 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4905 u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u38 Z1935 38),(R (R Z5368 u86 86) u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2966,Z6579,Z2966,Z2966⟩⟩,⟨⟨Z268,(R Z4206 u84 84),(R Z7730 u118 118),Z268⟩,⟨Z1283,(R Z5018 u36 36),Z1283,Z1283⟩,⟨Z2212,(R (R Z5582 u112 112) u124 124),Z2212,Z2212⟩,⟨Z3198,Z6785,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z543 79),(R Z4472 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5142 u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2476,(R (R Z5779 u36 36) u112 112),Z2476,Z2476⟩,⟨Z3352,(R Z7009 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z723 u74 74),(R Z4741 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5256 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6088,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3617,(R (R Z7198 u18 18) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R Z7576 u118 118),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z4929 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2002,(R Z5396 u86 86),Z2002,Z2002⟩,⟨(R Z3013 u124 124),Z6628,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u86 86),(R Z7768 u118 118),(R u79 Z331 79)⟩,⟨Z1321,(R (R Z5052 u112 112) u124 124),Z1321,Z1321⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5653 u36 36) u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3227 u118 118),(R (R Z6867 u104 104) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z588,(R Z4534 u96 96),Z588,Z588⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R (R (R Z7038 u18 18) u74 74) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4774 u36 36) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R (R Z5276 u36 36) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2769 38),(R (R Z6170 u18 18) u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3682,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z178,Z4062,(R Z7662 u108 108),Z178⟩,⟨(R Z1151 u24 24),(R (R Z4948 u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u38 Z2045 38),(R (R Z5454 u36 36) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3088,Z6672,Z3088,Z3088⟩⟩,⟨⟨(R Z379 u24 24),(R Z4302 u86 86),(R Z7831 u104 104),(R Z379 u24 24)⟩,⟨Z1381,(R Z5075 u86 86),Z1381,Z1381⟩,⟨Z2342,(R (R Z5709 u36 36) u96 96),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R (R Z6910 u18 18) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4574 u36 36) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5196 u84 84) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z5868 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R (R Z7121 u74 74) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z764 15),(R Z4815 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R Z5311 u84 84),Z1848,Z1848⟩,⟨(R u127 Z2847 127),(R (R Z6211 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3732,(R (R Z7248 u18 18) u82 82),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R Z7253 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),(R Z4836 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1867 u104 104),(R (R Z5325 u86 86) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2859,(R (R Z6219 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨Z189,(R Z4080 u96 96),(R Z7670 u104 104),Z189⟩,⟨(R u88 Z1158 88),Z4960,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),(R Z5497 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3096,(R (R Z6684 u108 108) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),Z4322,(R Z7851 u118 118),(R u88 Z393 88)⟩,⟨Z1389,(R Z5082 u86 86),Z1389,Z1389⟩,⟨Z2348,(R (R Z5716 u36 36) u96 96),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4586 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R (R (R Z7156 u74 74) u104 104) u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,(R (R (R Z7272 u18 18) u82 82) u104 104),(R u65 Z29 65)⟩,⟨Z960,(R Z4879 u112 112),Z960,Z960⟩,⟨Z1923,(R Z5351 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6519,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4123 u84 84),(R Z7707 u108 108),(R u65 Z237 65)⟩,⟨Z1259,(R Z5004 u96 96),Z1259,Z1259⟩,⟨(R u106 Z2179 106),(R Z5545 u36 36),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3165 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z473,(R Z4416 u124 124),Z473,Z473⟩,⟨Z1407,(R Z5116 u96 96),Z1407,Z1407⟩,⟨Z2401,(R (R Z5752 u96 96) u124 124),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z6985 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z706,(R Z4710 u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5237 u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2662,Z6019,Z2662,Z2662⟩,⟨Z3578,(R (R Z7185 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u1 Z92 1)⟩,⟨Z1027,Z4915,Z1027,Z1027⟩,⟨(R u38 Z1940 38),(R (R Z5374 u36 36) u86 86),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2988 u42 42),Z6600,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4214 u36 36) u84 84),Z7745,(R (R Z296 u86 86) u102 102)⟩,⟨Z1291,Z5033,Z1291,Z1291⟩,⟨Z2235,(R (R Z5604 u96 96) u112 112),Z2235,Z2235⟩,⟨Z3203,(R Z6827 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),Z4492,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1455,(R Z5147 u96 96),Z1455,Z1455⟩,⟨(R u49 Z2515 49),(R (R (R Z5784 u36 36) u112 112) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R (R Z7017 u104 104) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z4751 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5263 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7216 u18 18) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z149,Z3886,(R Z7636 u104 104),Z149⟩,⟨Z1086,(R (R Z4935 u84 84) u124 124),Z1086,Z1086⟩,⟨(R Z2025 u104 104),(R (R Z5408 u86 86) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z6644 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4270 u86 86) u96 96),(R (R Z7810 u108 108) u118 118),(R u79 Z343 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R Z5059 u84 84),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2317,(R Z5662 u96 96),Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R Z6889 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z608,(R Z4544 u96 96),Z608,Z608⟩,⟨Z1499,(R Z5185 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2539 113),(R Z5855 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,(R (R (R Z7044 u18 18) u74 74) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R Z4783 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R (R Z5299 u84 84) u112 112),Z1798,Z1798⟩,⟨(R u63 Z2811 63),(R (R Z6190 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3697,(R (R Z7237 u18 18) u82 82),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7257 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4849 u36 36) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R (R Z5329 u86 86) u96 96),Z1871,Z1871⟩,⟨(R Z2882 u24 24),(R (R (R Z6227 u18 18) u82 82) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z193 u84 84),Z4098,(R (R Z7680 u108 108) u118 118),(R Z193 u84 84)⟩,⟨(R u88 Z1165 88),(R Z4969 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2110 106),(R Z5517 u112 112),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R Z6696 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4338,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R (R Z5086 u86 86) u124 124),Z1394,Z1394⟩,⟨(R u38 Z2356 38),(R Z5731 u96 96),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3263 127),(R Z6969 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨Z1519,(R (R Z5211 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2622 113),(R Z5947 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,(R (R Z7168 u74 74) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4891,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1928 38),(R (R Z5359 u86 86) u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2952 113),(R Z6551 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,(R Z4146 u96 96),(R Z7715 u104 104),Z247⟩,⟨Z1265,(R Z5009 u96 96),Z1265,Z1265⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5562 u112 112),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3182,(R (R Z6756 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z484 u42 42),Z4438,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1411,(R Z5127 u96 96),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5765 u36 36),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨Z713,Z4726,Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5245 u84 84) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z6035 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3593,(R (R Z7190 u18 18) u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R Z7348 u108 108),(R u65 Z115 65)⟩,⟨Z1048,Z4920,Z1048,Z1048⟩,⟨(R u38 Z1944 38),(R (R Z5379 u36 36) u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u106 Z2997 106),(R Z6612 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,(R Z4232 u84 84),(R Z7751 u104 104),Z300⟩,⟨Z1300,Z5044,Z1300,Z1300⟩,⟨(R Z2240 u108 108),(R (R Z5613 u36 36) u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3215,(R Z6841 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z565,(R Z4506 u124 124),Z565,Z565⟩,⟨Z1478,(R (R Z5153 u36 36) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R (R Z5788 u36 36) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7021 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R Z4758 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5267 u84 84) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2744 113),(R Z6147 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R (R Z7224 u18 18) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4008 u96 96),Z7642,(R Z164 u36 36)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4939 u86 86),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R u38 Z2032 38),(R (R Z5412 u86 86) u112 112),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3063 127),(R Z6656 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,(R (R Z4276 u36 36) u86 86),(R (R Z7824 u104 104) u108 108),Z353⟩,⟨Z1367,(R Z5067 u84 84),Z1367,Z1367⟩,⟨Z2327,(R Z5671 u36 36),Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4552 u96 96),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1503,(R Z5189 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z5860 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R (R (R Z7050 u18 18) u74 74) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4789 u36 36) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R (R Z5303 u84 84) u112 112),Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R (R Z6196 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3716,(R (R (R Z7241 u18 18) u82 82) u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4858 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5337 u86 86),Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z6283,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4107 u112 112),(R Z7685 u118 118),(R u1 Z213 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4980 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),(R Z5528 u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),(R Z6711 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4366,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1399,(R Z5098 u112 112),Z1399,Z1399⟩,⟨(R u38 Z2363 38),(R Z5742 u96 96),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3267 63),(R Z6975 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R Z4678 u112 112),Z689,Z689⟩,⟨Z1536,(R (R Z5224 u84 84) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,(R (R Z7176 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R (R (R Z7283 u18 18) u82 82) u108 108),(R u1 Z44 1)⟩,⟨Z979,(R (R Z4899 u112 112) u124 124),Z979,Z979⟩,⟨(R u38 Z1932 38),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2958 113),(R Z6563 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4186,(R (R Z7725 u108 108) u118 118),(R u38 Z263 38)⟩,⟨Z1274,(R Z5015 u36 36),Z1274,Z1274⟩,⟨Z2198,(R Z5575 u124 124),Z2198,Z2198⟩,⟨Z3195,(R (R Z6761 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R Z4462 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1423,(R Z5136 u124 124),Z1423,Z1423⟩,⟨Z2465,(R Z5776 u36 36),Z2465,Z2465⟩,⟨Z3327,Z6998,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u74 74),Z4737,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1629,(R Z5252 u84 84),Z1629,Z1629⟩,⟨(R Z2696 u84 84),Z6080,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3614,(R (R Z7194 u18 18) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R (R Z7472 u104 104) u118 118),(R u65 Z126 65)⟩,⟨Z1069,(R Z4925 u84 84),Z1069,Z1069⟩,⟨Z1983,(R (R Z5393 u86 86) u112 112),Z1983,Z1983⟩,⟨Z3009,(R Z6623 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4246 u84 84) u124 124),(R (R Z7761 u108 108) u118 118),(R u15 Z318 15)⟩,⟨(R Z1310 u18 18),(R Z5049 u124 124),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2252,(R Z5643 u112 112),Z2252,Z2252⟩,⟨(R Z3224 u118 118),(R Z6861 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z581,(R Z4524 u96 96),Z581,Z581⟩,⟨Z1482,(R Z5168 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z5828 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R Z7032 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4768 u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R (R Z5273 u36 36) u84 84) u112 112),Z1765,Z1765⟩,⟨(R u38 Z2763 38),(R (R Z6163 u74 74) u118 118),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3651,(R (R Z7228 u18 18) u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z172,(R Z4056 u84 84),(R Z7655 u108 108),Z172⟩,⟨Z1141,(R Z4944 u86 86),Z1141,Z1141⟩,⟨Z2039,(R Z5416 u86 86),Z2039,Z2039⟩,⟨Z3085,Z6664,Z3085,Z3085⟩⟩,⟨⟨(R Z376 u24 24),(R Z4294 u86 86),(R (R Z7828 u104 104) u118 118),(R Z376 u24 24)⟩,⟨Z1375,(R (R Z5071 u84 84) u124 124),Z1375,Z1375⟩,⟨Z2338,(R Z5704 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R (R Z6907 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4566 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,(R (R Z5193 u84 84) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,(R Z7114 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),(R Z4796 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1815,Z1815⟩,⟨(R u127 Z2840 127),(R (R (R Z6206 u18 18) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3726,(R (R Z7245 u18 18) u82 82),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R (R Z7268 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z935,(R Z4865 u36 36),Z935,Z935⟩,⟨(R Z1918 u102 102),(R (R Z5342 u36 36) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2914 49),(R Z6467 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4116 u124 124),(R Z7692 u108 108),(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4998 u112 112),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2135,(R Z5536 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3154 127),(R (R Z6741 u74 74) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4390,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,Z5110,Z1403,Z1403⟩,⟨(R u106 Z2381 106),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3271 63),(R Z6980 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,Z4690,Z694,Z694⟩,⟨(R Z1549 u96 96),(R (R Z5231 u84 84) u112 112),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2645,Z6000,Z2645,Z2645⟩,⟨Z3563,(R (R Z7180 u18 18) u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3854,(R (R Z7287 u18 18) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R Z993 u18 18) u24 24),Z4908,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u38 Z1936 38),(R (R (R Z5369 u86 86) u96 96) u112 112),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2976,(R Z6583 u108 108),Z2976,Z2976⟩⟩,⟨⟨Z275,(R (R Z4209 u84 84) u96 96),Z7731,Z275⟩,⟨Z1285,(R (R Z5019 u36 36) u124 124),Z1285,Z1285⟩,⟨Z2214,(R Z5584 u124 124),Z2214,Z2214⟩,⟨Z3199,Z6789,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z544 79),(R Z4474 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5143 u96 96),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2477,(R Z5780 u36 36),Z2477,Z2477⟩,⟨Z3355,(R Z7011 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z726 15),Z4743,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6092,Z2700,Z2700⟩,⟨Z3618,(R (R Z7199 u18 18) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,Z7591,(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z4931 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R (R Z5404 u86 86) u112 112),Z2015,Z2015⟩,⟨Z3018,(R Z6632 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R Z4258 u86 86),(R (R Z7798 u104 104) u108 108),(R u79 Z334 79)⟩,⟨Z1327,(R Z5053 u112 112),Z1327,Z1327⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5655 u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3228 u118 118),Z6870,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z589,(R Z4536 u96 96),Z589,Z589⟩,⟨Z1494,(R Z5179 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z5834 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R (R (R Z7040 u18 18) u74 74) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4776 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R (R Z5288 u84 84) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u38 Z2772 38),(R (R Z6172 u18 18) u82 82),(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3684,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z180,Z4066,Z7664,Z180⟩,⟨(R Z1153 u24 24),(R Z4949 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2046 38),(R (R Z5460 u96 96) u112 112),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3091,(R Z6675 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4306 u86 86) u124 124),(R (R Z7832 u104 104) u118 118),(R u88 Z382 88)⟩,⟨Z1382,(R Z5076 u86 86),Z1382,Z1382⟩,⟨Z2343,(R (R Z5712 u36 36) u96 96),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4576 u36 36) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1511,Z1511⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z5869 u112 112) u124 124),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3522,(R (R Z7123 u74 74) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z765 15),(R Z4816 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,(R (R Z5312 u84 84) u124 124),Z1854,Z1854⟩,⟨(R u127 Z2849 127),(R (R Z6212 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7249 u18 18) u82 82),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R (R Z7254 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4838 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1868 u108 108),(R Z5326 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2860,(R (R Z6220 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z190 u84 84),(R Z4081 u36 36),(R (R Z7671 u104 104) u118 118),(R Z190 u84 84)⟩,⟨(R u88 Z1159 88),(R Z4962 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),(R Z5499 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3097,(R Z6687 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z396 88),(R Z4326 u96 96),(R Z7852 u118 118),(R u88 Z396 88)⟩,⟨Z1390,(R Z5083 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2350 38),(R (R Z5728 u96 96) u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3259 127),(R (R Z6916 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4630,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5205 u84 84) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z5915,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3531,(R (R Z7163 u74 74) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),(R u65 Z30 65)⟩,⟨Z961,Z4880,Z961,Z961⟩,⟨(R u38 Z1925 38),(R (R Z5352 u86 86) u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2943 113),(R Z6527 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4126 u86 86),(R Z7710 u118 118),(R u65 Z238 65)⟩,⟨Z1260,(R Z5006 u96 96),Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5547 u36 36) u112 112),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z6753 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4422,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1408,(R Z5117 u36 36),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5762 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z6987 u108 108),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z707,(R (R Z4714 u112 112) u124 124),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5241 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,Z6020,Z2665,Z2665⟩,⟨Z3579,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R Z7338 u108 108),(R u1 Z101 1)⟩,⟨Z1044,Z4916,Z1044,Z1044⟩,⟨(R u38 Z1941 38),(R (R Z5376 u36 36) u86 86),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2989 u42 42),(R Z6604 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4216 u36 36) u84 84),(R Z7746 u118 118),(R (R Z297 u86 86) u102 102)⟩,⟨Z1294,(R Z5034 u124 124),Z1294,Z1294⟩,⟨(R Z2236 u108 108),(R (R Z5606 u96 96) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,Z6829,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4494,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,(R Z5149 u36 36),Z1465,Z1465⟩,⟨(R u49 Z2522 49),(R (R Z5785 u36 36) u112 112),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3392,(R Z7018 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z732 15),(R Z4752 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5264 u84 84) u96 96) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R (R Z7219 u18 18) u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z155,(R Z3982 u84 84),(R Z7638 u108 108),Z155⟩,⟨Z1096,(R Z4936 u84 84),Z1096,Z1096⟩,⟨(R Z2027 u104 104),(R Z5409 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R (R Z6648 u104 104) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4271 u86 86) u96 96),(R Z7813 u118 118),(R u79 Z344 79)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨Z2318,(R Z5667 u36 36),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4546 u96 96) u124 124),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u113 Z2540 113),(R Z5857 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R (R (R Z7045 u18 18) u74 74) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R Z4785 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5300 u84 84),Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R (R Z6192 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,(R (R Z7238 u18 18) u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R (R Z7258 u18 18) u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4851 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1873 38),(R (R Z5330 u36 36) u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2883 u24 24),(R (R (R Z6228 u18 18) u82 82) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z194,Z4100,Z7682,Z194⟩,⟨Z1171,Z4973,Z1171,Z1171⟩,⟨(R u106 Z2112 106),(R Z5519 u124 124),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3136 63),Z6699,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4346,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1395,(R Z5087 u86 86),Z1395,Z1395⟩,⟨(R u38 Z2357 38),(R (R Z5739 u96 96) u112 112),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3264,Z6971,Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4642 u124 124),Z671,Z671⟩,⟨Z1520,(R (R Z5212 u36 36) u84 84),Z1520,Z1520⟩,⟨(R u113 Z2623 113),Z5955,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,(R (R Z7170 u74 74) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R (R (R Z7277 u18 18) u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4892 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1929 38),(R Z5360 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,(R Z4148 u96 96),(R (R Z7716 u104 104) u118 118),Z249⟩,⟨Z1268,(R (R Z5010 u96 96) u124 124),Z1268,Z1268⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5564 u124 124),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3184,(R (R (R Z6757 u18 18) u82 82) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R Z485 u42 42),Z4446,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1412,(R Z5128 u36 36),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5766 u36 36) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,(R Z6994 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z717,(R Z4730 u124 124),Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5246 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2679,(R (R Z6036 u18 18) u82 82),Z2679,Z2679⟩,⟨Z3594,(R (R Z7191 u18 18) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R Z7351 u118 118),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z4921 u84 84) u86 86),Z1063,Z1063⟩,⟨(R u38 Z1948 38),(R (R (R Z5380 u36 36) u86 86) u124 124),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2998,Z6616,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),(R Z4234 u84 84),(R (R Z7752 u104 104) u118 118),(R u15 Z308 15)⟩,⟨Z1301,(R Z5045 u124 124),Z1301,Z1301⟩,⟨Z2241,(R (R Z5615 u36 36) u124 124),Z2241,Z2241⟩,⟨Z3216,(R Z6846 u118 118),Z3216,Z3216⟩⟩,⟨⟨Z578,Z4510,Z578,Z578⟩,⟨Z1479,(R Z5154 u36 36),Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z5824 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7027 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z741 15),(R Z4764 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1752 106),(R (R Z5269 u36 36) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2745 113),(R (R Z6151 u74 74) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4018,(R Z7645 u104 104),(R Z165 u36 36)⟩,⟨(R Z1100 u24 24),(R Z4940 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2033 38),(R (R (R Z5413 u86 86) u112 112) u124 124),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z3068 u124 124),Z6659,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z357,(R Z4282 u86 86),(R (R (R Z7825 u104 104) u108 108) u118 118),Z357⟩,⟨Z1369,(R Z5068 u84 84),Z1369,Z1369⟩,⟨Z2328,(R Z5683 u112 112),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4558 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1504,(R Z5190 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z5861,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4791 u86 86),Z758,Z758⟩,⟨Z1812,(R (R Z5305 u84 84) u124 124),Z1812,Z1812⟩,⟨Z2829,(R (R Z6200 u18 18) u82 82),Z2829,Z2829⟩,⟨Z3719,(R (R Z7242 u18 18) u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R (R (R Z7265 u18 18) u82 82) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4860 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R (R Z5338 u86 86) u124 124),Z1912,Z1912⟩,⟨(R u88 Z2903 88),(R Z6287 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z218,(R Z4108 u112 112),(R Z7687 u118 118),Z218⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4987 u112 112),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2119 106),(R Z5530 u124 124),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3151 127),(R Z6712 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5103,Z1400,Z1400⟩,⟨Z2364,(R (R Z5743 u96 96) u112 112),Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R Z6977 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,(R Z4680 u112 112),Z690,Z690⟩,⟨Z1545,(R (R Z5225 u36 36) u84 84),Z1545,Z1545⟩,⟨(R u113 Z2634 113),Z5991,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,(R (R Z7177 u18 18) u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R (R (R Z7284 u18 18) u82 82) u108 108),(R u65 Z62 65)⟩,⟨Z980,(R Z4900 u112 112),Z980,Z980⟩,⟨(R u38 Z1933 38),(R (R Z5365 u86 86) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2961,Z6567,Z2961,Z2961⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4190 u84 84) u86 86),(R Z7726 u108 108),(R u38 Z266 38)⟩,⟨Z1280,(R Z5016 u36 36),Z1280,Z1280⟩,⟨Z2204,(R Z5577 u112 112),Z2204,Z2204⟩,⟨Z3196,(R (R (R Z6762 u18 18) u82 82) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5137,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2471,(R (R Z5777 u36 36) u124 124),Z2471,Z2471⟩,⟨Z3328,(R Z6999 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z721,Z4738,Z721,Z721⟩,⟨(R Z1630 u24 24),(R (R Z5254 u84 84) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6083 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3615,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R Z7480 u108 108),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R (R Z4926 u84 84) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1999,(R Z5394 u86 86),Z1999,Z1999⟩,⟨(R u106 Z3010 106),(R Z6624 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4248 u84 84) u124 124),(R Z7764 u118 118),(R u15 Z320 15)⟩,⟨Z1315,Z5050,Z1315,Z1315⟩,⟨Z2261,(R (R Z5648 u112 112) u124 124),Z2261,Z2261⟩,⟨(R Z3225 u118 118),(R (R Z6864 u104 104) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z585,(R Z4530 u96 96),Z585,Z585⟩,⟨Z1490,Z5169,Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z5829,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7034 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R Z4771 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R (R Z5274 u36 36) u84 84),Z1783,Z1783⟩,⟨(R u38 Z2767 38),(R (R Z6164 u74 74) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3672,(R (R Z7229 u18 18) u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z174,(R Z4058 u86 86),(R Z7658 u118 118),Z174⟩,⟨Z1142,(R Z4946 u86 86),Z1142,Z1142⟩,⟨Z2040,(R (R Z5417 u86 86) u124 124),Z2040,Z2040⟩,⟨Z3086,(R Z6667 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4298 u86 86) u112 112),(R Z7829 u104 104),(R Z377 u24 24)⟩,⟨Z1376,(R Z5072 u84 84),Z1376,Z1376⟩,⟨Z2339,Z5706,Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R (R Z6908 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4568 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,(R (R Z5194 u84 84) u86 86),Z1508,Z1508⟩,⟨(R u113 Z2569 113),(R Z5865 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3510,(R (R Z7116 u74 74) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4797 u86 86) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,(R (R Z5309 u84 84) u112 112),Z1817,Z1817⟩,⟨(R u127 Z2841 127),(R (R (R Z6207 u18 18) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3729,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R (R Z7269 u18 18) u82 82),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4866 u36 36) u124 124),Z940,Z940⟩,⟨(R Z1919 u102 102),(R (R Z5348 u86 86) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6487 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4118,Z7694,(R u65 Z227 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5000 u124 124),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2167 106),(R (R Z5538 u96 96) u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3162 127),(R (R Z6746 u74 74) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4400,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R Z5111 u112 112),Z1404,Z1404⟩,⟨Z2384,(R (R Z5749 u96 96) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z6981,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,Z4692,Z695,Z695⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5232 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2647,Z6007,Z2647,Z2647⟩,⟨Z3572,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3858,(R (R (R Z7288 u18 18) u82 82) u118 118),Z88⟩,⟨(R (R Z996 u18 18) u24 24),Z4909,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u38 Z1937 38),(R (R Z5370 u86 86) u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2978,Z6591,Z2978,Z2978⟩⟩,⟨⟨Z284,(R (R Z4210 u84 84) u96 96),(R Z7741 u104 104),Z284⟩,⟨Z1286,(R Z5020 u36 36),Z1286,Z1286⟩,⟨Z2215,(R Z5586 u124 124),Z2215,Z2215⟩,⟨Z3200,Z6814,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z545 79),(R Z4476 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5144 u96 96) u112 112),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨Z2478,(R (R Z5781 u36 36) u124 124),Z2478,Z2478⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),Z4745,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6094 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3881,(R (R Z7616 u104 104) u118 118),Z139⟩,⟨Z1075,(R Z4932 u84 84),Z1075,Z1075⟩,⟨Z2016,(R Z5405 u86 86),Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R (R Z6636 u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4262 u86 86),(R Z7799 u104 104),(R u79 Z335 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5054 u124 124),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R Z2268 u36 36) u42 42),(R (R Z5659 u96 96) u112 112),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3229 u118 118),(R (R Z6876 u108 108) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z590,(R (R Z4538 u96 96) u112 112),Z590,Z590⟩,⟨Z1495,Z5180,Z1495,Z1495⟩,⟨(R u113 Z2536 113),(R Z5835 u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R (R (R Z7041 u18 18) u74 74) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R Z4778 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R Z5289 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2773 38),(R (R Z6184 u18 18) u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3686,(R (R Z7234 u18 18) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z182,Z4070,(R Z7665 u118 118),Z182⟩,⟨(R Z1154 u24 24),(R (R Z4950 u86 86) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2050,(R Z5467 u36 36),Z2050,Z2050⟩,⟨Z3093,(R Z6676 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4308 u86 86) u124 124),(R Z7843 u108 108),(R u88 Z385 88)⟩,⟨Z1383,(R (R Z5077 u86 86) u96 96),Z1383,Z1383⟩,⟨Z2344,(R (R (R Z5713 u36 36) u96 96) u112 112),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4578 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1512,Z1512⟩,⟨Z2594,(R Z5870 u112 112),Z2594,Z2594⟩,⟨Z3524,(R (R Z7135 u74 74) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R Z4822 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,(R (R Z5316 u86 86) u96 96),Z1860,Z1860⟩,⟨(R u127 Z2850 127),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,(R (R (R Z7250 u18 18) u82 82) u104 104),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),(R Z4845 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5327 u86 86),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2871,(R (R Z6222 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z191 u84 84),(R Z4084 u36 36),(R Z7672 u104 104),(R Z191 u84 84)⟩,⟨(R u88 Z1161 88),(R Z4964 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),(R (R Z5504 u112 112) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3124,Z6692,Z3124,Z3124⟩⟩,⟨⟨(R Z401 u104 104),(R Z4328 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1392,(R (R Z5084 u86 86) u112 112),Z1392,Z1392⟩,⟨Z2351,(R Z5729 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3260 127),Z6935,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4634 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1517,Z1517⟩,⟨(R u49 Z2610 49),Z5930,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3534,(R (R Z7164 u74 74) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R (R Z7274 u18 18) u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4881 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1926 38),(R (R Z5353 u36 36) u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2946 113),Z6539,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4138,(R (R Z7713 u104 104) u108 108),(R u65 Z239 65)⟩,⟨Z1262,(R Z5007 u96 96),Z1262,Z1262⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5548 u36 36),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3175,(R (R Z6754 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u42 42),(R Z4426 u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1409,(R Z5123 u112 112),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5763 u36 36),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6988,Z3317,Z3317⟩⟩,⟨⟨Z711,(R (R Z4716 u112 112) u124 124),Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5243 u84 84) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),Z6027,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3589,(R (R Z7187 u18 18) u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,Z7343,(R u1 Z103 1)⟩,⟨Z1045,(R Z4917 u112 112),Z1045,Z1045⟩,⟨(R u38 Z1942 38),(R (R Z5377 u36 36) u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2990 u42 42),Z6608,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4222 u84 84),(R (R Z7749 u104 104) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1295,Z5042,Z1295,Z1295⟩,⟨(R Z2237 u108 108),(R Z5607 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,Z6835,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R Z4498 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,(R Z5151 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R (R Z5786 u36 36) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7019 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z734 15),Z4756,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5265 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6131 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R (R (R Z7220 u18 18) u82 82) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,(R Z3986 u86 86),Z7639,Z158⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4937 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5410 u86 86) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R Z6652 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4272 u86 86) u96 96),(R Z7815 u118 118),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z5062 u84 84) u96 96),Z1364,Z1364⟩,⟨Z2319,(R (R Z5668 u36 36) u112 112),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4548 u96 96) u124 124),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1501,(R Z5187 u112 112),Z1501,Z1501⟩,⟨Z2541,(R (R Z5858 u112 112) u124 124),Z2541,Z2541⟩,⟨Z3462,(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R Z4787 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,(R (R Z5301 u84 84) u124 124),Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R (R Z6194 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7239 u18 18) u82 82),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R (R (R Z7260 u18 18) u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4855 u96 96) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R Z5334 u86 86),Z1885,Z1885⟩,⟨(R Z2884 u24 24),(R (R Z6232 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4105 u112 112),(R Z7683 u118 118),(R u1 Z200 1)⟩,⟨Z1181,(R Z4975 u112 112),Z1181,Z1181⟩,⟨(R u106 Z2113 106),(R Z5521 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3137 63),(R Z6704 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4350,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1396,(R Z5091 u96 96),Z1396,Z1396⟩,⟨Z2358,(R Z5740 u96 96),Z2358,Z2358⟩,⟨(R u63 Z3265 63),Z6972,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z677,Z4646,Z677,Z677⟩,⟨Z1532,(R (R Z5218 u84 84) u112 112),Z1532,Z1532⟩,⟨(R u113 Z2624 113),(R Z5960 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,(R (R Z7173 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R (R (R Z7278 u18 18) u82 82) u108 108),(R u1 Z39 1)⟩,⟨Z969,(R Z4894 u112 112),Z969,Z969⟩,⟨(R u38 Z1930 38),(R (R Z5361 u86 86) u124 124),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4158,(R Z7723 u108 108),Z261⟩,⟨Z1271,(R Z5011 u96 96),Z1271,Z1271⟩,⟨Z2189,(R Z5573 u112 112),Z2189,Z2189⟩,⟨Z3188,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨Z1413,(R Z5134 u112 112),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5774 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z6996 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u74 74),(R Z4734 u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1627 u24 24),(R (R Z5247 u84 84) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2685,Z6063,Z2685,Z2685⟩,⟨Z3595,(R (R Z7192 u18 18) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7424,(R u65 Z117 65)⟩,⟨Z1064,(R Z4923 u84 84),Z1064,Z1064⟩,⟨(R u38 Z1950 38),(R (R Z5381 u36 36) u86 86),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u106 Z3001 106),Z6619,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4238 u84 84) u112 112),(R Z7753 u104 104),(R u15 Z309 15)⟩,⟨Z1304,Z5046,Z1304,Z1304⟩,⟨Z2248,(R Z5628 u112 112),Z2248,Z2248⟩,⟨Z3219,(R Z6856 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z579,(R (R Z4514 u36 36) u96 96),Z579,Z579⟩,⟨Z1480,(R (R Z5155 u36 36) u124 124),Z1480,Z1480⟩,⟨(R u113 Z2528 113),Z5825,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z7028 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z742 79),(R Z4766 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1753 106),(R (R Z5271 u36 36) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2750 u118 118),(R Z6159 u74 74),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3647,(R (R Z7226 u18 18) u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4034 u112 112),Z7648,(R Z166 u36 36)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z4941 u86 86) u96 96),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u38 Z2034 38),(R (R Z5414 u86 86) u112 112),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3079,Z6660,Z3079,Z3079⟩⟩,⟨⟨Z366,(R Z4290 u86 86),(R (R Z7826 u104 104) u108 108),Z366⟩,⟨Z1370,(R (R Z5069 u84 84) u112 112),Z1370,Z1370⟩,⟨Z2329,Z5686,Z2329,Z2329⟩,⟨(R u63 Z3247 63),(R (R Z6905 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4560 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨(R u49 Z2546 49),(R Z5862 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R (R (R Z7052 u18 18) u74 74) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z759 15),(R Z4793 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1813,(R Z5306 u84 84),Z1813,Z1813⟩,⟨(R u127 Z2834 127),(R (R Z6203 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,(R (R (R Z7243 u18 18) u82 82) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R (R Z7266 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z917,(R Z4863 u36 36),Z917,Z917⟩,⟨Z1913,(R Z5339 u86 86),Z1913,Z1913⟩,⟨(R (R Z2906 u104 104) u118 118),Z6428,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4113 u124 124),Z7689,(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4989 u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2121,Z5531,Z2121,Z2121⟩,⟨(R u127 Z3152 127),(R (R Z6714 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4378 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5104 u96 96),Z1401,Z1401⟩,⟨(R u38 Z2368 38),(R (R Z5745 u96 96) u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3269 63),Z6978,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,(R Z4686 u124 124),Z691,Z691⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5229 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z5992,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3560,(R (R Z7178 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R u65 Z65 65)⟩,⟨Z990,(R Z4904 u84 84),Z990,Z990⟩,⟨(R u38 Z1934 38),(R (R Z5367 u86 86) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2965,(R Z6576 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),(R Z4202 u84 84),(R Z7728 u118 118),(R u38 Z267 38)⟩,⟨Z1282,(R (R Z5017 u36 36) u112 112),Z1282,Z1282⟩,⟨Z2211,(R Z5579 u124 124),Z2211,Z2211⟩,⟨Z3197,Z6767,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z539 79),(R Z4470 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5138 u36 36) u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2475,(R Z5778 u36 36),Z2475,Z2475⟩,⟨Z3351,Z7000,Z3351,Z3351⟩⟩,⟨⟨(R Z722 u74 74),(R Z4740 u96 96),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1631 u24 24),(R Z5255 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6084 u108 108),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3616,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,Z7567,(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R (R Z4927 u36 36) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2001,(R (R Z5395 u86 86) u124 124),Z2001,Z2001⟩,⟨(R u106 Z3011 106),Z6627,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4250 u84 84),(R Z7766 u118 118),(R u79 Z328 79)⟩,⟨Z1318,(R Z5051 u112 112),Z1318,Z1318⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5650 u124 124),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3226,(R Z6865 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z586,(R Z4532 u96 96),Z586,Z586⟩,⟨Z1491,(R Z5170 u124 124),Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z5832 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7036 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4773 u84 84) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5275 u36 36) u84 84) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2768,(R Z6167 u74 74),Z2768,Z2768⟩,⟨Z3680,(R (R Z7230 u18 18) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z176,(R Z4060 u86 86),(R Z7660 u104 104),Z176⟩,⟨Z1148,(R Z4947 u86 86),Z1148,Z1148⟩,⟨(R u38 Z2044 38),(R Z5429 u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3087,Z6671,Z3087,Z3087⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4300 u86 86) u112 112),(R (R Z7830 u104 104) u118 118),(R Z378 u24 24)⟩,⟨Z1377,(R Z5074 u86 86),Z1377,Z1377⟩,⟨Z2341,(R Z5707 u124 124),Z2341,Z2341⟩,⟨(R u127 Z3251 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4572 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z5195 u84 84) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2570 113),(R Z5866 u124 124),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3517,(R Z7118 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z763 15),(R Z4798 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,(R (R Z5310 u84 84) u124 124),Z1847,Z1847⟩,⟨(R u127 Z2846 127),(R (R (R Z6208 u18 18) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3730,(R (R Z7247 u18 18) u82 82),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u65 Z27 65)⟩,⟨Z941,(R Z4867 u36 36),Z941,Z941⟩,⟨(R Z1920 u102 102),(R Z5349 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6508 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4121 u84 84),(R Z7695 u118 118),(R u65 Z232 65)⟩,⟨Z1235,Z5001,Z1235,Z1235⟩,⟨(R u106 Z2168 106),(R (R Z5540 u96 96) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3163 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4406 u112 112),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1405,(R Z5113 u124 124),Z1405,Z1405⟩,⟨(R u106 Z2393 106),(R (R Z5750 u96 96) u124 124),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3273 63),Z6982,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R Z4694 u112 112),Z697,Z697⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5233 u84 84) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2656,(R Z6011 u108 108),Z2656,Z2656⟩,⟨Z3575,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u1 Z89 1)⟩,⟨Z1023,(R Z4910 u96 96),Z1023,Z1023⟩,⟨(R u38 Z1938 38),(R (R (R Z5371 u86 86) u96 96) u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2980,Z6592,Z2980,Z2980⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4211 u84 84) u96 96),(R Z7743 u108 108),(R Z294 u86 86)⟩,⟨Z1287,Z5030,Z1287,Z1287⟩,⟨Z2229,(R Z5587 u96 96),Z2229,Z2229⟩,⟨Z3201,Z6819,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4482,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R Z5145 u96 96),Z1447,Z1447⟩,⟨Z2479,(R Z5782 u36 36),Z2479,Z2479⟩,⟨Z3359,(R Z7014 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4747 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6095 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7201 u18 18) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3882,(R Z7628 u118 118),Z141⟩,⟨Z1084,(R (R Z4933 u84 84) u112 112),Z1084,Z1084⟩,⟨Z2019,(R (R Z5406 u86 86) u124 124),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6640 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4266 u86 86),(R Z7800 u104 104),(R u79 Z340 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5056 u124 124),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2295,(R Z5660 u96 96),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6881 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z591,(R (R Z4540 u96 96) u112 112),Z591,Z591⟩,⟨Z1496,(R Z5181 u124 124),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z5836,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R (R Z7042 u18 18) u74 74) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4780 u84 84) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R (R Z5290 u84 84) u124 124),Z1796,Z1796⟩,⟨Z2806,(R (R Z6186 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3688,(R (R Z7235 u18 18) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z185,Z4074,(R (R Z7668 u104 104) u108 108),Z185⟩,⟨Z1155,(R Z4951 u86 86),Z1155,Z1155⟩,⟨(R Z2055 u36 36),(R (R Z5469 u36 36) u112 112),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3094,(R Z6679 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z390,(R Z4310 u86 86),(R (R Z7844 u108 108) u118 118),Z390⟩,⟨Z1387,(R (R Z5078 u36 36) u86 86),Z1387,Z1387⟩,⟨Z2345,(R (R Z5714 u36 36) u96 96),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R Z6913 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4582 u36 36) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5200 u84 84) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3525,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z767 15),(R Z4824 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5317 u36 36) u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R Z7251 u18 18) u82 82),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38930 ok38930)
