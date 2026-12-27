import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018081) (lf 891817740720455718) (lf 57349)) (node (lf 33537319477269) (lf 94568939110444) (lf 9002956938666584981512) (lf 33537319477269)) (node (lf 66524279021593) (lf 9298140881439586730008) (lf 990899677409542212) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 16107044928) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 13745036271623) (lf 3457327) (lf 891817741928415288) (lf 13745036271623)) (node (lf 15100813457) (lf 14362894422) (lf 7231925398996240449556) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 774711497971826728) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 1135026961187029076) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154239499) (lf 3424597) (lf 909835982755938374) (lf 3154239499)) (node (lf 101166412513444) (lf 94567664025616) (lf 7748515306650433257508) (lf 101166412513444)) (node (lf 62127843434513) (lf 8264961094718503436332) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577896691) (lf 105012488142856) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876947) (lf 3359103) (lf 134148204068959) (lf 10268876947)) (node (lf 3020234769) (lf 756688304577249304) (lf 882803390479368242) (lf 3020234769)) (node (lf 1843353) (lf 15033172014) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 891817739512496148) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204359) (lf 3227913) (lf 860288695306485802) (lf 1204359)) (node (lf 121506572181645) (lf 1080958479508570156) (lf 738667308729532428) (lf 121506572181645)) (node (lf 67623924949035) (lf 7600833263271384809500) (lf 1098989367538286666) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 1135026961187029056) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3391803) (lf 1098983324787834936) (lf 92919001391241)) (node (lf 11611218085) (lf 123156241842260) (lf 81370840268820) (lf 11611218085)) (node (lf 1630405) (lf 1134999473395974184) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 122605479125012) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 3375457) (lf 1098987168514957382) (lf 44531361882121)) (node (lf 8633913990596238000266) (lf 819734301314039824) (lf 7231925408891845099558) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 981879282807078956) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13724918087124272316500) (lf 860285394758287372) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 878301992559493136) (lf 7453151213295266594824) (lf 10268893319)) (node (lf 11289920813158002606098) (lf 837753097467314200) (lf 909828284765143096) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 1135039055815114798) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 105013293449236) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 122606955855914) (lf 4630683653)) (node (lf 778263) (lf 123158389325870) (lf 7674728317161321299980) (lf 778263)) (node (lf 68723570860077) (lf 819740899725983772) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 16107044948) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3227973) (lf 14966128700) (lf 11476770955)) (node (lf 127004935774343) (lf 6346364587667236257808) (lf 9002920916466635718676) (lf 127004935774343)) (node (lf 12175256455500754599946) (lf 92364614402088) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 1004384089891045384) (lf 7449960527) (lf 7449960527))) (node (node (lf 936836693155233928) (lf 3260777) (lf 1004418179583852624) (lf 936836693155233928)) (node (lf 4094009357) (lf 113259361976336) (lf 801734199140040746) (lf 4094009357)) (node (lf 1089988771729391762) (lf 1116987273641623596) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 945860934504169484) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 13087473688) (lf 765686710691774472) (lf 10330428900450345582600)) (node (lf 16443187349) (lf 102264782405656) (lf 945863679390810172) (lf 16443187349)) (node (lf 51133398294557) (lf 136351656640566) (lf 51133398294557) (lf 51133398294557)) (node (lf 974959) (lf 882810541331480612) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 1004417078058942514) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 1080971125435793466) (lf 6567788569145960087572) (lf 8191210140627507527822)) (node (lf 4362575929) (lf 123155772080156) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 981897974504915022) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 3359055) (lf 945863680263340100) (lf 86321394720907)) (node (lf 57727112241161) (lf 8043483056850111528976) (lf 6789149506826970382372) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 9150666016837537234984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657969257) (lf 1004410478170505224) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161207443) (lf 3309941) (lf 122609640243282) (lf 14161207443)) (node (lf 7449468971) (lf 8265123208911926280208) (lf 9002893906963499352106) (lf 7449468971)) (node (lf 65426781003847) (lf 12482723886) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199416) (lf 1004393986301149204) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 774711505823563816) (lf 74774038937608) (lf 6107144219)) (node (lf 100617327796375) (lf 123155503644696) (lf 134148204101692) (lf 100617327796375)) (node (lf 138553499295900) (lf 12482936890) (lf 138553499295900) (lf 138553499295900)) (node (lf 1958079) (lf 90166933577764) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 936853736994242598) (lf 548869)) (node (lf 51129237020685) (lf 837764099630121004) (lf 74774039298056) (lf 51129237020685)) (node (lf 12416639145) (lf 756690502392545308) (lf 1098986069003436100) (lf 12416639145)) (node (lf 15101304993) (lf 963883575726948416) (lf 15101304993) (lf 15101304993))) (node (node (lf 9740061023700435124228) (lf 3227955) (lf 936853738202202168) (lf 9740061023700435124228)) (node (lf 352291) (lf 16107044931) (lf 8117369114535909539860) (lf 352291)) (node (lf 47834057990151) (lf 94569274638376) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044840) (lf 1135039055815114836) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301985295) (lf 3424599) (lf 945864786217418822) (lf 5301985295)) (node (lf 101166412497032) (lf 9150359758868735950864) (lf 8117504231320823922724) (lf 101166412497032)) (node (lf 1513271052884099088) (lf 837764092986343468) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577880275) (lf 1098983321566609416) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876933) (lf 3473791) (lf 134155384815724) (lf 10268876933)) (node (lf 7583670289) (lf 9150341748868272947224) (lf 9002902918560800620594) (lf 7583670289)) (node (lf 51133398278219) (lf 1008919572671741998) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 909808494965243924) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3178765) (lf 882810541734133802) (lf 1335443)) (node (lf 990879889489084556) (lf 1135001675037114412) (lf 747674511205515276) (lf 990879889489084556)) (node (lf 94905178124558541550600218) (lf 8855211860285916020764) (lf 1098992666073170000) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1117024657037197376) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3178813) (lf 122608700391484) (lf 6198790635083801870468)) (node (lf 15369347237) (lf 981902379597906006) (lf 7674728321559367811092) (lf 15369347237)) (node (lf 1630345) (lf 8264961092519480180776) (lf 1630345) (lf 1630345)) (node (lf 68727060930605) (lf 105014501302310) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957257) (lf 3490145) (lf 1004418179181199434) (lf 5435957257)) (node (lf 4094009387) (lf 837748699823554576) (lf 7674674288259443916838) (lf 4094009387)) (node (lf 63228026200147) (lf 1135001672419377196) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549875) (lf 105012756185100) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 9002677715489687502856) (lf 12282159239)) (node (lf 16308953267) (lf 963853888912736280) (lf 1098979471933276216) (lf 16308953267)) (node (lf 138003407855819) (lf 837769591886659638) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672121417788) (lf 1098959680724262932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 1099000916034355242) (lf 11074084997)) (node (lf 1319055) (lf 136352529055790) (lf 882782500026875916) (lf 1319055)) (node (lf 68723839311901) (lf 8264979100320919928860) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 131955757547606) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3162439) (lf 14966161468) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 83572547584016) (lf 936830093601931284) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 1116985074618204200) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 860278797419986952) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3195245) (lf 114362027966544) (lf 3422724115)) (node (lf 59927477723173) (lf 131951059927056) (lf 882798990016872490) (lf 59927477723173)) (node (lf 64327672045651) (lf 9150593961442522431532) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 105012756545548) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1135014318682636312) (lf 7674647250169005228040) (lf 88520954912905)) (node (lf 134152768077972) (lf 10201071640) (lf 1098986069003108412) (lf 134152768077972)) (node (lf 68725987057693) (lf 1116992771199762486) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 891802892548751396) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 105015306682418) (lf 4765048839)) (node (lf 4362346525) (lf 548928) (lf 9002758786880050085908) (lf 4362346525)) (node (lf 581699) (lf 7896134290838605381660) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 8043744299713359953998) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3178833) (lf 1004423676336767044) (lf 95117487743109)) (node (lf 31338833158153) (lf 6862945479326081286160) (lf 9002758795676143108132) (lf 31338833158153)) (node (lf 131405666967755) (lf 94562295332908) (lf 131405666967755) (lf 131405666967755)) (node (lf 17181843694) (lf 909801897895477256) (lf 17181843694) (lf 17181843694))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 1099000918718709842) (lf 7748434236364146507923)) (node (lf 91277957943849737030778894) (lf 9150666003643397701648) (lf 1098971775352274986) (lf 91277957943849737030778894)) (node (lf 12618104422856248573974) (lf 524334) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 860285395295158292) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 878304193193394216) (lf 8117450172732132589576) (lf 85232590957988797898440714)) (node (lf 9076653869361651826838) (lf 927825091759816728) (lf 7748542345840383574084) (lf 9076653869361651826838)) (node (lf 778327) (lf 131953878499386) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 122606553235492) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 1004423674323501094) (lf 548875)) (node (lf 85837127663781805736280084) (lf 11544059948) (lf 6567707499954620760076) (lf 85837127663781805736280084)) (node (lf 12416524441) (lf 92369446043676) (lf 9002956972751445442630) (lf 12416524441)) (node (lf 843877) (lf 123151745450048) (lf 843877) (lf 843877))) (node (node (lf 84122371432583) (lf 3359031) (lf 990896933730746424) (lf 84122371432583)) (node (lf 1400995) (lf 16913031292) (lf 828743702276407316) (lf 1400995)) (node (lf 12027736546106338197510) (lf 9297933724652820332584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 9298140915524447191126) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706443) (lf 3359067) (lf 1004423676470984774) (lf 13892706443)) (node (lf 90067113590792198824411146) (lf 79169132544016) (lf 990882084955062308) (lf 90067113590792198824411146)) (node (lf 14027448465) (lf 8264979109117012951084) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 666609717040283660) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 123158389325859) (lf 7231754255613330292744) (lf 1677910035)) (node (lf 7583834129) (lf 6862963498122637312024) (lf 945853785531105330) (lf 7583834129)) (node (lf 67626072694859) (lf 1008923970718318638) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084797) (lf 945837291984273428) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 872488965) (lf 3326221) (lf 1004411579963850794) (lf 872488965)) (node (lf 270359) (lf 107214866432046) (lf 7231925394598193938444) (lf 270359)) (node (lf 1126004372998078634) (lf 85766202310684) (lf 1098993765584797778) (lf 1126004372998078634)) (node (lf 1892547) (lf 117661569302606) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3350935) (lf 122609103093820) (lf 5033271307)) (node (lf 56628003282983) (lf 1008926176385433690) (lf 882786898073387028) (lf 56628003282983)) (node (lf 1712265) (lf 837761893963087912) (lf 1712265) (lf 1712265)) (node (lf 13429788193594314407980) (lf 122609640030271) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 88520417976457) (lf 3195235) (lf 111057654505546) (lf 88520417976457)) (node (lf 24741897609229) (lf 927820693310537744) (lf 936839987327369254) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 131952938975276) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 882782499154460684) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13745439023113) (lf 1080971122617221136) (lf 738665112927502344) (lf 13745439023113)) (node (lf 12416606373) (lf 1134990677302951960) (lf 936849884811231288) (lf 12416606373)) (node (lf 9224371956933029675162) (lf 100061195796534) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 860280998322323492) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 122607492366386) (lf 13221601413)) (node (lf 1269903) (lf 927848737836482614) (lf 9003001976861882023948) (lf 1269903)) (node (lf 11658900734477227884572) (lf 1008892084880932892) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7315693605) (lf 131956025983066) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 3293511) (lf 891820484734795844) (lf 15944059559947)) (node (lf 31338833174565) (lf 8855121781696298680336) (lf 945837292856688660) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 136350717116456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1004400582565707784) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 3342701) (lf 990907379560972370) (lf 3422773267)) (node (lf 95119165653132) (lf 7896134284241535614992) (lf 1098971775351881770) (lf 95119165653132)) (node (lf 64327135158293) (lf 9298276000423524368428) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 76973062479884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393365) (lf 107212853067804) (lf 9002812823478508863496) (lf 12416393365)) (node (lf 1499191) (lf 1008889885857677336) (lf 114356189265980) (lf 1499191)) (node (lf 123709890977949) (lf 8855446061760190873654) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056439) (lf 936853736860024868) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1098983324385181746) (lf 13355786375)) (node (lf 6509830169) (lf 123158389325888) (lf 7305676346494193844244) (lf 6509830169)) (node (lf 1630403) (lf 1080949679992766492) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 3293521) (lf 107759387836479) (lf 774698310208405636)) (node (lf 7046897705) (lf 7895963147455695224848) (lf 828752495416639524) (lf 7046897705)) (node (lf 8781650092566125297862) (lf 1008900880973807660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181843664) (lf 945860934235734024) (lf 17181843664) (lf 17181843664))) (node (node (lf 46730922074117) (lf 3539321) (lf 122610311331932) (lf 46730922074117)) (node (lf 7583686701) (lf 6862891440528599253016) (lf 990889780730888242) (lf 7583686701)) (node (lf 135804116164807) (lf 123151745286190) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 81368088805396) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 927848736896958504) (lf 7674737322161552801800) (lf 14698127515)) (node (lf 35737953558553) (lf 1008889885857841176) (lf 9002920942854914785348) (lf 35737953558553)) (node (lf 1827031) (lf 8043744288718243676218) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 860280998456541222) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 122606687453222) (lf 1138821)) (node (lf 121506572230797) (lf 1008900880973791267) (lf 7748299120674179547148) (lf 121506572230797)) (node (lf 1531963) (lf 6715389547731715719196) (lf 9002947967751213940810) (lf 1531963)) (node (lf 942183) (lf 981902372551442496) (lf 942183) (lf 942183))) (node (node (lf 84122371432581) (lf 3522871) (lf 122607895380024) (lf 84122371432581)) (node (lf 10773348923201055662114) (lf 1008919579315667022) (lf 909808493555843092) (lf 10773348923201055662114)) (node (lf 14430036103) (lf 11274666024) (lf 14430036103) (lf 14430036103)) (node (lf 7449960491) (lf 9298239996915272777818) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140973577) (lf 3539291) (lf 108864469827654) (lf 1140973577)) (node (lf 102815948431499) (lf 1008885487811018768) (lf 1098968476817358884) (lf 102815948431499)) (node (lf 16175079633) (lf 11543248940) (lf 16175079633) (lf 16175079633)) (node (lf 68727597867093) (lf 1004392886252634124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838659603) (lf 774708755769425936) (lf 6272559592575707807752) (lf 5838659603)) (node (lf 63225878470707) (lf 8264916047727113371672) (lf 97863783481394) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 1080987063388209198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 1004423673115541524) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 990896932791222314) (lf 1409392645)) (node (lf 221199) (lf 113262784528430) (lf 76972793757708) (lf 221199)) (node (lf 35738222026797) (lf 1134992876326207516) (lf 1098999263142969436) (lf 35738222026797)) (node (lf 1925283) (lf 136353267253326) (lf 1925283) (lf 1925283))) (node (node (lf 5033385995) (lf 3522881) (lf 120959097602108) (lf 5033385995)) (node (lf 88859811084653856798556166) (lf 1117015865977405536) (lf 9002902902068126203924) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 8855274917277769089064) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211051) (lf 860264503768612872) (lf 7584211051) (lf 7584211051))) (node (node (lf 720655664502898824) (lf 3342691) (lf 122609103372362) (lf 720655664502898824)) (node (lf 59926403964941) (lf 1008885487811166224) (lf 882796793678037030) (lf 59926403964941)) (node (lf 133605361377491) (lf 8855364991469339918380) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1004411577950584844) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330320810210796666888) (lf 878301993096364056) (lf 6567806576947399835656) (lf 10330320810210796666888)) (node (lf 16443138213) (lf 819738700702728216) (lf 1098979471933636664) (lf 16443138213)) (node (lf 53332555817045) (lf 1135007169977516086) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056887) (lf 860288694903832612) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3473695) (lf 891817741525762098) (lf 1105927)) (node (lf 1564823) (lf 13087752250) (lf 7231862348601457147924) (lf 1564823)) (node (lf 516151) (lf 113260167282716) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 138553498501216) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 1004413780731969604) (lf 9887652990688889487364)) (node (lf 2751782921) (lf 6862891436130552741904) (lf 9003001981259928535060) (lf 2751782921)) (node (lf 61028331806795) (lf 1080956277062533160) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926084186217) (lf 74773166522376) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3482023) (lf 115455701016658) (lf 10403094675)) (node (lf 95119165653132) (lf 1008885487811330064) (lf 7748515309948968140842) (lf 95119165653132)) (node (lf 64327135043605) (lf 1008906378532012078) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 1099000914021089292) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 107212853379100) (lf 882780298319200264) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 113259898847256) (lf 120953259130940) (lf 93694038668630720082395158)) (node (lf 123160135155868) (lf 1008908577555349562) (lf 123160135155868) (lf 123160135155868)) (node (lf 2023663) (lf 990896932388569124) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355901063) (lf 3260715) (lf 101161445589048) (lf 13355901063)) (node (lf 10805813393) (lf 136352529055808) (lf 765693307493105684) (lf 10805813393)) (node (lf 1459221260487139394) (lf 9298140883638609985564) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642343) (lf 1008923970718318676) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3227987) (lf 1098986074036666436) (lf 1171471)) (node (lf 92919941079177) (lf 774698303832293392) (lf 936838887815741476) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 6863008545114027376684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 1004423672310235144) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 12818677864) (lf 10182981044251920580612)) (node (lf 4362461201) (lf 8855139800492854706200) (lf 7305793456577180106802) (lf 4362461201)) (node (lf 15101255833) (lf 13825065006) (lf 15101255833) (lf 15101255833)) (node (lf 8255135803) (lf 882786895388991508) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1080971124227833896) (lf 8117504215927661133832) (lf 14698373275)) (node (lf 66524279136281) (lf 8265105198911463276568) (lf 945863680867319876) (lf 66524279136281)) (node (lf 53332555735073) (lf 688192) (lf 53332555735073) (lf 53332555735073)) (node (lf 17249050873) (lf 1004403883113906214) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17248952545) (lf 1004411579695415334) (lf 90117)) (node (lf 33537319477261) (lf 107213926809644) (lf 990866691792273416) (lf 33537319477261)) (node (lf 11511056563710617518104) (lf 9298167903037351002136) (lf 9003002007648207601732) (lf 11511056563710617518104)) (node (lf 12987084341976450596896) (lf 16643981376) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 22541666164741) (lf 3244337) (lf 1004411580903374904) (lf 22541666164741)) (node (lf 1008894837687255184) (lf 14631329882) (lf 7305712375291212873748) (lf 1008894837687255184)) (node (lf 125357547602052) (lf 6715389554328785485864) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807751488355205487820840) (lf 1080987063388209236) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723147) (lf 3490133) (lf 1004413780866187334) (lf 5301723147)) (node (lf 92919873962120) (lf 774698306382430224) (lf 9002893903664964468772) (lf 92919873962120)) (node (lf 62128917192721) (lf 8855256905078282829868) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 74774039224328) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 3383707) (lf 134155384815720) (lf 10537312403)) (node (lf 7583670313) (lf 92369177608216) (lf 882803390747803698) (lf 7583670313)) (node (lf 2039961) (lf 16107044910) (lf 2039961) (lf 2039961)) (node (lf 16846315739) (lf 891794096455729172) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1004403883382341674) (lf 1597575)) (node (lf 720662262378037388) (lf 1080971124496269356) (lf 738667311950757900) (lf 720662262378037388)) (node (lf 67623924949019) (lf 774704903452196892) (lf 1098989367538319434) (lf 67623924949019)) (node (lf 1892581) (lf 1080987063388209216) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3440955) (lf 1099000916973879352) (lf 10268844169)) (node (lf 125905692598437) (lf 123158389325908) (lf 81371108704276) (lf 125905692598437)) (node (lf 13356277897) (lf 6863008542915004121128) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 122606552866852) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957261) (lf 3408225) (lf 1099000917913403462) (lf 5435957261)) (node (lf 1053944578863022218) (lf 100065222246416) (lf 801732000385220646) (lf 1053944578863022218)) (node (lf 1728595) (lf 1008900880973955116) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 1004400582834143244) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 89619861864464) (lf 7748299118475156291592) (lf 12282175639)) (node (lf 11289920815357025861650) (lf 83567179055128) (lf 936849882932019256) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 1135043453861691438) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 81371108990996) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 105014769844266) (lf 4630814725)) (node (lf 86441664369572614215221262) (lf 131952334995502) (lf 7748515293456293724172) (lf 86441664369572614215221262)) (node (lf 68723570860061) (lf 8855256896282189807644) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 16912449620) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3260741) (lf 7248273468) (lf 13624254603)) (node (lf 819747502366670982) (lf 684626311284719632) (lf 7748569341049868779540) (lf 819747502366670982)) (node (lf 12175328513094792527882) (lf 963862685005905960) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 860277697908342792) (lf 7449960495) (lf 7449960495))) (node (node (lf 936836693155217544) (lf 3309929) (lf 1004423677142073424) (lf 936836693155217544)) (node (lf 7315365933) (lf 9664364560) (lf 9002812842170206535722) (lf 7315365933)) (node (lf 1089990970752647314) (lf 8265105209906579554348) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 945832893937762316) (lf 16712130775) (lf 16712130775))) (node (node (lf 84122774184073) (lf 927848735823216664) (lf 9002776794681489833992) (lf 84122774184073)) (node (lf 16443023509) (lf 837753099212242968) (lf 990899676335603772) (lf 16443023509)) (node (lf 68725718605853) (lf 927841584434233398) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 882795693293994020) (lf 974943) (lf 974943)))) (node (node (node (lf 2617368583) (lf 3227941) (lf 945860937054306354) (lf 2617368583)) (node (lf 1318945) (lf 1135014320964337722) (lf 747678906030800916) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 131951865233436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 1008919572671791182) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 3457359) (lf 1004418178778546244) (lf 95117487743115)) (node (lf 3825541157) (lf 9297861653864642740240) (lf 747687702123823140) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 9298239969427482083368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161873) (lf 891817738707189768) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 3342709) (lf 1098993765584617535) (lf 12013756563)) (node (lf 25841409253391) (lf 8855419019271705673744) (lf 936842188229836842) (lf 25841409253391)) (node (lf 47834326425623) (lf 102260219002926) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 860280997248581652) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644179) (lf 878296496611885096) (lf 1098953083654209544) (lf 3959644179)) (node (lf 7010591510958326464662) (lf 131951596797976) (lf 7453376426261984362564) (lf 7010591510958326464662)) (node (lf 1826911) (lf 117660227125306) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 122606553202724) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 1004417077253636134) (lf 90119)) (node (lf 51131384569877) (lf 878304193461829676) (lf 1098953083654602760) (lf 51131384569877)) (node (lf 12416639129) (lf 6715371533333206204444) (lf 8117504250012521594950) (lf 12416639129)) (node (lf 15101206689) (lf 1008919572671742016) (lf 15101206689) (lf 15101206689))) (node (node (lf 9740061028098481635332) (lf 3277107) (lf 1004417078461595704) (lf 9740061028098481635332)) (node (lf 417827) (lf 16107724912) (lf 801722104512135188) (lf 417827)) (node (lf 56630687883271) (lf 8264916056523206393896) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860028456) (lf 8265123247394833252438) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731956875) (lf 3473751) (lf 945864779774967878) (lf 9731956875)) (node (lf 1400875) (lf 9297933711458680799248) (lf 936838889426518052) (lf 1400875)) (node (lf 12396716473473078771728) (lf 102266124582956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315731) (lf 1098953083654496264) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 3506559) (lf 5460866824533992112136) (lf 10537312389)) (node (lf 4362412049) (lf 9297915701458217795608) (lf 936846586007912498) (lf 4362412049)) (node (lf 51133398278171) (lf 1117005965339246638) (lf 51133398278171) (lf 51133398278171)) (node (lf 9298289549712696230074) (lf 1004413777510744084) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597587) (lf 3195149) (lf 882798991828877354) (lf 1597587)) (node (lf 990878240020267148) (lf 1135014320024813612) (lf 765688906493804556) (lf 990878240020267148)) (node (lf 94905178124557991190806554) (lf 9150359765465805717532) (lf 1098992666073202768) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 1135039055815114816) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3244349) (lf 108864469516348) (lf 1138699)) (node (lf 8412490009117514285188) (lf 1008923977362178134) (lf 7748515297854340235284) (lf 8412490009117514285188)) (node (lf 1712325) (lf 8855256902879259574312) (lf 1712325) (lf 1712325)) (node (lf 13429788193594314408036) (lf 107764958093380) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 990902975072010314) (lf 82209907356971112272592904)) (node (lf 3020251149) (lf 102264245534736) (lf 828753598149492774) (lf 3020251149)) (node (lf 63228026216531) (lf 113261241024556) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 122604942229516) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 6789140484234552836104) (lf 14429642887)) (node (lf 12550824083) (lf 1008889885857529880) (lf 8117450199120411656248) (lf 12550824083)) (node (lf 120410684874907) (lf 9150422830154240180278) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 1099000914557960212) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 860288695843356722) (lf 13221568645)) (node (lf 1564833) (lf 138549404860462) (lf 9002893890470824935436) (lf 1564833)) (node (lf 68723570745373) (lf 8855274910680699322396) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 136353804124246) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624369291) (lf 3211591) (lf 134153237332028) (lf 13624369291)) (node (lf 1035927981061849222) (lf 7600743184681767469072) (lf 9002947938064399990804) (lf 1035927981061849222)) (node (lf 1053962173398212802) (lf 1134999473396121640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 1004393985495842824) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3244397) (lf 122609506025552) (lf 5570207763)) (node (lf 59926403915789) (lf 136349106503696) (lf 936842186350624810) (lf 59926403915789)) (node (lf 51132995624981) (lf 9298167914032467279916) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 76972794044428) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 756690503801831452) (lf 7748434226463977652232) (lf 10805780629)) (node (lf 1098979476094877844) (lf 83568521379864) (lf 936857579513495612) (lf 1098979476094877844)) (node (lf 68725718556701) (lf 1135007169977679926) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 1004411579561197604) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 122607492726834) (lf 9597689991)) (node (lf 6509830173) (lf 1597504) (lf 6567806583544469602324) (lf 6509830173)) (node (lf 614467) (lf 8265069172313467502620) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 8265105228598277226574) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 3211601) (lf 107764958167108) (lf 95118293082253)) (node (lf 57728185999397) (lf 756683906530738192) (lf 765702100633337892) (lf 57728185999397)) (node (lf 114912858300559) (lf 11543101484) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175186128) (lf 1004413776705437704) (lf 16175186128) (lf 16175186128))) (node (node (lf 1220629) (lf 3424633) (lf 120953259155548) (lf 1220629)) (node (lf 3154485289) (lf 9298239956233342550032) (lf 9002839868166017318962) (lf 3154485289)) (node (lf 14430134471) (lf 113254932676654) (lf 14430134471) (lf 14430134471)) (node (lf 17249018041) (lf 1004400583371014164) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361555) (lf 92369916002344) (lf 882780300735184904) (lf 10537361555)) (node (lf 9076653868811560468630) (lf 7896134288639582126104) (lf 8117477227315245695044) (lf 9076653868811560468630)) (node (lf 778319) (lf 136351925076026) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 1098983323445657636) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 105014501376038) (lf 286739)) (node (lf 85837127663781805736280076) (lf 13087637548) (lf 666609714691473420) (lf 85837127663781805736280076)) (node (lf 16711622825) (lf 8855193845887406506012) (lf 990900776921169990) (lf 16711622825)) (node (lf 876645) (lf 131948912214080) (lf 876645) (lf 876645))) (node (node (lf 92918464454791) (lf 3424567) (lf 1004423675531460664) (lf 92918464454791)) (node (lf 1466531) (lf 113255335444515) (lf 9002839851673342902292) (lf 1466531)) (node (lf 12027736550504384708614) (lf 819747494782418984) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 8855446081551400173658) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3391835) (lf 108864469794886) (lf 13892706439)) (node (lf 90068884532267570048622626) (lf 9664053264) (lf 990882085223497764) (lf 90068884532267570048622626)) (node (lf 132506252353743) (lf 8855274919476792344620) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867123) (lf 1004384090159480844) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 878285499884830736) (lf 630578721870413832) (lf 1677910023)) (node (lf 11216124825265393434640) (lf 774702703086764056) (lf 9002956961756329164850) (lf 11216124825265393434640)) (node (lf 50033349713947) (lf 1080981565829988398) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 1004418175557320724) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 909832139498405930) (lf 1409359877)) (node (lf 270351) (lf 10939269166) (lf 801717706465624076) (lf 270351)) (node (lf 1126004372998078618) (lf 10469359644) (lf 1098993765584830546) (lf 1126004372998078618)) (node (lf 1892515) (lf 119860592590926) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3375425) (lf 114355585286204) (lf 2885804043)) (node (lf 30239724199943) (lf 1080983770423492698) (lf 9002893894868871446548) (lf 30239724199943)) (node (lf 114362498449544) (lf 102265856147496) (lf 114362498449544) (lf 114362498449544)) (node (lf 13429788191944845590572) (lf 14966128703) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114908697043081) (lf 3228003) (lf 122609103339594) (lf 114908697043081)) (node (lf 59926403964965) (lf 79170474868752) (lf 91266713354278) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 136350985551916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 1004410478438940684) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1135014318145765392) (lf 9002749773083725561864) (lf 31337759301641)) (node (lf 12416606357) (lf 6863008534118911098904) (lf 8117513249515194957880) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 1008906378532094006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946140) (lf 1004396186398179364) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 882810542271004722) (lf 11074183301)) (node (lf 1564827) (lf 1008913531129298998) (lf 76973062553612) (lf 1564827)) (node (lf 1564735) (lf 1080949679992602652) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 138553095848026) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3342663) (lf 1004411581708681284) (lf 24740957921293)) (node (lf 22542605918217) (lf 9150269686876188377104) (lf 9002956945263654748180) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 138549740404776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913796814) (lf 860288693024784392) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5570256915) (lf 3211631) (lf 990907373118521426) (lf 5570256915)) (node (lf 11611226276) (lf 8043708236831480463376) (lf 7305793452179133595690) (lf 11611226276)) (node (lf 64327672045637) (lf 837769590141796398) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926621122665) (lf 122604942622732) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416458905) (lf 107212853215260) (lf 828737102253850632) (lf 12416458905)) (node (lf 31339772796967) (lf 1080947480969347096) (lf 114356457701436) (lf 31339772796967)) (node (lf 139103053766813) (lf 9298239977124063477814) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1004417077119418404) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 1098976173398679602) (lf 11208351879)) (node (lf 6509830161) (lf 131952334995520) (lf 7453250299084138692628) (lf 6509830161)) (node (lf 1663171) (lf 1134992876326518812) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 9298167932724164952142) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 3342673) (lf 107764958199876) (lf 774704907479523466)) (node (lf 7046766601) (lf 8043537100045640073232) (lf 828752498369429540) (lf 7046766601)) (node (lf 8191291231262545068174) (lf 1080958476085477420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 945830694914506760) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 1098999263142838335) (lf 10182728842672787832836)) (node (lf 4362461225) (lf 702645109048705048) (lf 97863514685490) (lf 4362461225)) (node (lf 9076798001593970114710) (lf 131948912050222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 105013293056020) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 107213658685480) (lf 891787499989942280) (lf 12550627475)) (node (lf 66524816023607) (lf 1080947480969510936) (lf 936856481880997956) (lf 66524816023607)) (node (lf 1827023) (lf 9298167921729048674362) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 860285396503117862) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1098983323579875366) (lf 1204357)) (node (lf 88521223348365) (lf 1008900885470511148) (lf 666609717644263436) (lf 88521223348365)) (node (lf 33539064487979) (lf 6862963500321660567580) (lf 8117513259410799607882) (lf 33539064487979)) (node (lf 843811) (lf 1080981565829988416) (lf 843811) (lf 843811))) (node (node (lf 92918464454789) (lf 3211577) (lf 105015709368376) (lf 92918464454789)) (node (lf 88255274378863047984037892) (lf 1080977173353726030) (lf 936830091722719252) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 92364614254632) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 9150666047623862812768) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361898505) (lf 3244381) (lf 108858899685446) (lf 44531361898505)) (node (lf 837764100167843978) (lf 1080943082922688528) (lf 1098968476817391652) (lf 837764100167843978)) (node (lf 15101206673) (lf 927836086473326636) (lf 15101206673) (lf 15101206673)) (node (lf 66528306045013) (lf 860278797688422412) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5838659591) (lf 878296495001272336) (lf 6567707497755597504520) (lf 5838659591)) (node (lf 63225610002451) (lf 8855211858086892765208) (lf 1098976173398753330) (lf 63225610002451)) (node (lf 104576584825608357357895706) (lf 1117015860944044078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 105013293416468) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 1004423674591936554) (lf 2483134469)) (node (lf 516123) (lf 13086916654) (lf 76973062193164) (lf 516123)) (node (lf 35738222026781) (lf 6863008536317934354460) (lf 134148204101736) (lf 35738222026781)) (node (lf 1990851) (lf 14362001492) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3547567) (lf 120952655151164) (lf 5033517067)) (node (lf 88859811120682653817520134) (lf 1135030264486920288) (lf 7748542319452104507412) (lf 88859811120682653817520134)) (node (lf 58829174300683) (lf 9150422822457658785832) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211047) (lf 630578720997998600) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674566190327676371080) (lf 3178857) (lf 1098989372571549770) (lf 7674566190327676371080)) (node (lf 4094009381) (lf 1080943082922835984) (lf 990883184466690086) (lf 4094009381)) (node (lf 120410953375891) (lf 963864884029325356) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 909832137485139980) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598996) (lf 878304192119652376) (lf 765686707470549000) (lf 10330428900450345598996)) (node (lf 16443138197) (lf 8855256894083166552088) (lf 891820483057057852) (lf 16443138197)) (node (lf 68725987057755) (lf 117659958689846) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 1004403882979688484) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1004411580500721714) (lf 1006706695)) (node (lf 1826967) (lf 927848738104918074) (lf 7748371182666264117268) (lf 1826967)) (node (lf 516143) (lf 10469670940) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 136355548954736) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605194) (lf 3260747) (lf 936856487451033668) (lf 9887652997286160605194)) (node (lf 7046766631) (lf 702640711002193936) (lf 81371109064724) (lf 7046766631)) (node (lf 44535523106831) (lf 1134999473396285480) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 122604673794056) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3178869) (lf 122609640210514) (lf 12013707411)) (node (lf 11611177100) (lf 1080943082922999824) (lf 8117450191423830261802) (lf 11611177100)) (node (lf 12544200348022960848916) (lf 1080963973643681838) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13872528070710259515448) (lf 860277698713649172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378259) (lf 981891931620196380) (lf 936823494652952584) (lf 1946378259)) (node (lf 93696104730989123407855638) (lf 10201235480) (lf 1098999263142838332) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 1080966172667019322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 990882084351082532) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 122607895019576) (lf 13356032135)) (node (lf 15100813469) (lf 13826023502) (lf 765693307761541140) (lf 15100813469)) (node (lf 1459212463387459588) (lf 9298167905236374257692) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 62129454243881) (lf 1080981565829988436) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973579) (lf 3277139) (lf 1098986069003329604) (lf 1140973579)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 90166933291044) (lf 101716168335497)) (node (lf 1712209) (lf 819749694476828716) (lf 1712209) (lf 1712209)) (node (lf 8255332435) (lf 105012488110088) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 7248609375) (lf 10182981046450943836164)) (node (lf 7583834159) (lf 6346436649659320827928) (lf 7674728338052042227762) (lf 7583834159)) (node (lf 2040023) (lf 688174) (lf 2040023) (lf 2040023)) (node (lf 16980599027) (lf 882810540257738772) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 936823496263729160) (lf 1286173)) (node (lf 35737953443865) (lf 8855401009271242670104) (lf 945863681135755332) (lf 35737953443865)) (node (lf 12987084341976450695248) (lf 14362001472) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050865) (lf 105014501015590) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 1157563659344281824) (lf 909832139229970470) (lf 155653)) (node (lf 51129505521677) (lf 819749701120606252) (lf 990866692060708872) (lf 51129505521677)) (node (lf 11511308769138242404392) (lf 9298239960631389061144) (lf 107759388131396) (lf 11511308769138242404392)) (node (lf 15101305041) (lf 16912449600) (lf 15101305041) (lf 15101305041))) (node (node (lf 22541666230281) (lf 3162419) (lf 909832140437930040) (lf 22541666230281)) (node (lf 303139) (lf 15033720928) (lf 7453286327881157722132) (lf 303139)) (node (lf 1630279) (lf 6862963506918730334248) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 1117015860944044116) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154239495) (lf 3359063) (lf 936857586962661446) (lf 3154239495)) (node (lf 828755251310133384) (lf 8264916043329066860560) (lf 7674737337554715590692) (lf 828755251310133384)) (node (lf 1513271053890756686) (lf 9150404810258172526636) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662547) (lf 122604674187272) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 3408255) (lf 134153237332076) (lf 86321931657349)) (node (lf 4362444817) (lf 756688305919426584) (lf 9002893911361545863218) (lf 4362444817)) (node (lf 136354475983000) (lf 16643981358) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250203) (lf 1004411578487455764) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3293449) (lf 105014769451050) (lf 1204363)) (node (lf 8117288054694580748428) (lf 1116987276527599660) (lf 747674507984289804) (lf 8117288054694580748428)) (node (lf 94905178124558541550665770) (lf 7895981168451274506268) (lf 9002956978249003581520) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 1117015860944044096) (lf 1925349) (lf 1925349))) (node (node (lf 11342585993) (lf 3506491) (lf 107764957872188) (lf 11342585993)) (node (lf 11342749829) (lf 131954482479188) (lf 7305793440084505690132) (lf 11342749829)) (node (lf 1712327) (lf 819747495453573160) (lf 1712327) (lf 1712327)) (node (lf 16846250155) (lf 105014367084580) (lf 16846250155) (lf 16846250155))) (node (node (lf 2214731785) (lf 3440993) (lf 1004417079669555274) (lf 2214731785)) (node (lf 1417261) (lf 8264961079325340647440) (lf 9002812839971183280166) (lf 1417261)) (node (lf 50033618231379) (lf 1080958476085624876) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 860288693293219852) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159251) (lf 107212047908880) (lf 8117233999950018412552) (lf 12282159251)) (node (lf 12550856883) (lf 10200924184) (lf 101162049568824) (lf 12550856883)) (node (lf 121510733373595) (lf 837769590544482358) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 122605479493652) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 122606955888682) (lf 9463472261)) (node (lf 1319067) (lf 131954482479150) (lf 8117450174931155845132) (lf 1319067)) (node (lf 35738221912093) (lf 102265050841116) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 119861129461846) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3293509) (lf 12818677820) (lf 11476787339)) (node (lf 1035927981128999074) (lf 6862873421732043227152) (lf 8117504222524730900500) (lf 1035927981128999074)) (node (lf 12175328519691862294538) (lf 981877083783823400) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 738665112055087112) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3342697) (lf 114362027933776) (lf 1204243)) (node (lf 7315234829) (lf 117657408552976) (lf 828755793951522858) (lf 7315234829)) (node (lf 8929206034056095482002) (lf 8265123224305089069100) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 1004418175020449804) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 1080971123154092056) (lf 801715504489578504) (lf 10268893333)) (node (lf 101167016476820) (lf 8043618169236979400728) (lf 107759119401020) (lf 101167016476820)) (node (lf 68725987057749) (lf 1008906378532257846) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 1004410480049553444) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764852231) (lf 3260709) (lf 1004418177570586674) (lf 4764852231)) (node (lf 2214830105) (lf 524323) (lf 7231871355800711905300) (lf 2214830105)) (node (lf 1597507) (lf 136349911810076) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 1080977167783460942) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3490127) (lf 990899682979577924) (lf 95118293049483)) (node (lf 2751766537) (lf 6346436645261274316816) (lf 8117315080136474017828) (lf 2751766537)) (node (lf 100949364644899552838074382) (lf 819749693805674540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225898279995991999184976) (lf 891787499385962504) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161240211) (lf 3252619) (lf 1098993770618060882) (lf 14161240211)) (node (lf 61026049810471) (lf 8855446040869469945872) (lf 93465736970282) (lf 61026049810471)) (node (lf 12618104422856248672326) (lf 1080966172666970158) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130745) (lf 765693306889125908) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107127819) (lf 107213658374184) (lf 7453367386077380771848) (lf 6107127819)) (node (lf 9076653869361651925158) (lf 136349643374616) (lf 891820485607211076) (lf 9076653869361651925158)) (node (lf 794719) (lf 119859250413626) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 105014367191076) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 945860936248999974) (lf 155655)) (node (lf 51131384569869) (lf 94568939257900) (lf 6051198665889813790732) (lf 51131384569869)) (node (lf 16711622839) (lf 6862945485923151052828) (lf 9002947965552190685254) (lf 16711622839)) (node (lf 17248821409) (lf 1080977167783411776) (lf 17248821409) (lf 17248821409))) (node (node (lf 9740061028098951421958) (lf 3309875) (lf 945860937456959544) (lf 9740061028098951421958)) (node (lf 1351843) (lf 16644595832) (lf 801722104780570644) (lf 1351843)) (node (lf 12027736550504854511682) (lf 8855211866882985787432) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 8855419057754612645974) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3490135) (lf 1004418178912763974) (lf 9731956871)) (node (lf 32438747504683) (lf 819734300642885648) (lf 936838889694953508) (lf 32438747504683)) (node (lf 15101206735) (lf 837764094328520748) (lf 15101206735) (lf 15101206735)) (node (lf 16309182643) (lf 1099000913752653832) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 3539327) (lf 6051162634893771505672) (lf 702645114753925252)) (node (lf 7583834153) (lf 774702701878804504) (lf 936846586276347954) (lf 7583834153)) (node (lf 67626206978123) (lf 123151745450030) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 1004417076045676564) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 1004410480452206634) (lf 7158066364012550996100)) (node (lf 990879889489035404) (lf 107214597963822) (lf 7231889365801174908940) (lf 990879889489035404)) (node (lf 102816351084699) (lf 9297933718055750565916) (lf 990907373722501202) (lf 102816351084699)) (node (lf 1925351) (lf 1135043453861691456) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3277117) (lf 122608834625596) (lf 1006739467)) (node (lf 1368103) (lf 1080981571400237142) (lf 8117450179329202356244) (lf 1368103)) (node (lf 14027366537) (lf 9150404808059149271080) (lf 14027366537) (lf 14027366537)) (node (lf 110016824881924623630630956) (lf 122608834625599) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 79724190736521) (lf 3539297) (lf 1004423676739420234) (lf 79724190736521)) (node (lf 7315234859) (lf 8855274904083629555728) (lf 9002839861568947552294) (lf 7315234859)) (node (lf 50033618214931) (lf 11543412780) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 882782497342480396) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 981891930814890000) (lf 738665109706276872) (lf 14429905047)) (node (lf 16308986035) (lf 1080947480969199640) (lf 882806689282687032) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 9297996782744185028662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 860278799299035172) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 1004403883919212594) (lf 10000375941)) (node (lf 1826977) (lf 138551552344110) (lf 8117513225325939146764) (lf 1826977)) (node (lf 11658630518499585654812) (lf 9150422815860589019164) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852630117) (lf 138552827412566) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3227975) (lf 134155384815676) (lf 13624500363)) (node (lf 1384489) (lf 684626313834856464) (lf 8117513229723985657876) (lf 1384489)) (node (lf 981897982089117834) (lf 123156577386536) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 860280996443275272) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422740499) (lf 3260781) (lf 1098992666072973375) (lf 3422740499)) (node (lf 59927477723149) (lf 138548129792016) (lf 93465468174378) (lf 59927477723149)) (node (lf 64327135158341) (lf 9150666019036560490540) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 122604942589964) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094446217) (lf 774708756574732316) (lf 8117369107938839773192) (lf 101715094446217)) (node (lf 134152365310100) (lf 963853888912883736) (lf 108858899480636) (lf 134152365310100)) (node (lf 12839492374438441861204) (lf 8043744286519220420662) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105567) (lf 909832139095752740) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 105015306715186) (lf 10134560903)) (node (lf 2214797329) (lf 113262784528448) (lf 765693304540315668) (lf 2214797329)) (node (lf 680003) (lf 981870486714220572) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 9298122896727891165262) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3244369) (lf 107759119622212) (lf 95118293049477)) (node (lf 57727112224777) (lf 92368640737296) (lf 765702103854563364) (lf 57727112224777)) (node (lf 113813078204559) (lf 927836086473179180) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541456) (lf 936853734980976648) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46730922074131) (lf 3449251) (lf 122610311299164) (lf 46730922074131)) (node (lf 4362461229) (lf 6198808653873847435288) (lf 882803388063383602) (lf 4362461229)) (node (lf 16577650899) (lf 5637668910) (lf 16577650899) (lf 16577650899)) (node (lf 1153058410315284664) (lf 860288693830090772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361547) (lf 107213658521640) (lf 882780301003620360) (lf 10537361547)) (node (lf 1515577) (lf 8043708241229526974488) (lf 909834883848290372) (lf 1515577)) (node (lf 1843423) (lf 138550948364346) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 1098968476817285156) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 122606687420454) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 94568939421740) (lf 7231790286609372577804) (lf 86322065875085)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 9003002008747719229510) (lf 16711622809)) (node (lf 942181) (lf 136347495596096) (lf 942181) (lf 942181))) (node (node (lf 9731907719) (lf 3473719) (lf 105015709335608) (lf 9731907719)) (node (lf 1351717) (lf 963883583041880142) (lf 882786895388966932) (lf 1351717)) (node (lf 14430101703) (lf 837761893560336424) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 9150593986731289870426) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3440987) (lf 108858631249990) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 79170474721296) (lf 9003001990056021557284) (lf 90068884478223274941366282)) (node (lf 123709085573265) (lf 9150422824656682041388) (lf 123709085573265) (lf 123709085573265)) (node (lf 66528306159701) (lf 860277698176778252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 9002641686692668473352) (lf 3691192343)) (node (lf 1466419) (lf 94568200896536) (lf 990889781804892210) (lf 1466419)) (node (lf 67626072694811) (lf 1008926169741606958) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019261) (lf 990896931314827284) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 945860936517435434) (lf 2483101701)) (node (lf 778273) (lf 13086752814) (lf 9002812825677532119052) (lf 778273)) (node (lf 1126004372998013082) (lf 1080949679992455196) (lf 120953527664732) (lf 1126004372998013082)) (node (lf 1990891) (lf 123159127523406) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3440961) (lf 115461539381308) (lf 5033287691)) (node (lf 56628540203047) (lf 1135026965952036954) (lf 7748524305053594992660) (lf 56628540203047)) (node (lf 1663051) (lf 837761895305265192) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 12818645087) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 114909770817677) (lf 3260771) (lf 111063493083210) (lf 114909770817677)) (node (lf 33538124898317) (lf 963849490866372624) (lf 1098969576328626214) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 138550008840236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147507) (lf 891817738975625228) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143619751945) (lf 878294296514854936) (lf 747672308961034248) (lf 18143619751945)) (node (lf 16443187379) (lf 819738699360550936) (lf 9003002001051137835064) (lf 16443187379)) (node (lf 9224371956382669815962) (lf 1080963973643763766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128732) (lf 860285396368900132) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 882803389875388466) (lf 13221666949)) (node (lf 1826971) (lf 1080971125167358006) (lf 1098955282677825548) (lf 1826971)) (node (lf 532543) (lf 1116978477548437532) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 131956428636256) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 909834889686761540) (lf 80999653353768227677749252)) (node (lf 57727112241189) (lf 9297843639466133225488) (lf 990873288862040084) (lf 57727112241189)) (node (lf 1695823) (lf 8855364989270316662824) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1004403881100640264) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3285391) (lf 1004423677276291154) (lf 5570453523)) (node (lf 95119165653132) (lf 8265069165716397735952) (lf 7453367404769078444074) (lf 95119165653132)) (node (lf 51132995510293) (lf 100059853537326) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1098983321835044876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393353) (lf 13087506460) (lf 828737105206640648) (lf 12416393353)) (node (lf 31339772698647) (lf 1116976278525181976) (lf 1098992666072973372) (lf 31339772698647)) (node (lf 139103322218653) (lf 12482773050) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 945860936114782244) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 1099000916571226162) (lf 13355835527)) (node (lf 6510092321) (lf 131954482479168) (lf 7748398204264028389396) (lf 6510092321)) (node (lf 1728707) (lf 8043744272225569259548) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 9150666037728258162766) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3162451) (lf 107759388057668) (lf 774704907278172292)) (node (lf 57728185999369) (lf 8855193839290336739344) (lf 828752498637864996) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 1116987273641312300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 1004418174752014344) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 1098999268176199772) (lf 83418980732527781374738436)) (node (lf 3154452497) (lf 85772107743256) (lf 97863783120946) (lf 3154452497)) (node (lf 1843415) (lf 136347495432238) (lf 1843415) (lf 1843415)) (node (lf 8389615675) (lf 81370236289044) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 963877533915988008) (lf 8117477194329896861704) (lf 14698111123)) (node (lf 31339772715033) (lf 1134990677303263256) (lf 9002947964452679057476) (lf 31339772715033)) (node (lf 1843297) (lf 9298239979323086733370) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 1004400584578973734) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1099000915765919782) (lf 1597573)) (node (lf 121506840682645) (lf 1008900880973979692) (lf 666609717912698892) (lf 121506840682645)) (node (lf 33539064487963) (lf 774704902110019612) (lf 9002956974950468698186) (lf 33539064487963)) (node (lf 942187) (lf 1008926169741606976) (lf 942187) (lf 942187))) (node (node (lf 9731907717) (lf 3277113) (lf 101162318291000) (lf 9731907717)) (node (lf 10773348921001831055364) (lf 1135020368882270286) (lf 945837291111677972) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 1008898681950552104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 9298240000213807661152) (lf 7181262891) (lf 7181262891))) (node (node (lf 18143082815497) (lf 3277149) (lf 122608834936902) (lf 18143082815497)) (node (lf 1053944578930204834) (lf 1116971880478523408) (lf 765703200144965670) (lf 1053944578930204834)) (node (lf 16174948497) (lf 94563637657644) (lf 16174948497) (lf 16174948497)) (node (lf 112434676557187077582389332) (lf 1004393985764278284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 89619861717008) (lf 666607515668217864) (lf 5838921751)) (node (lf 63225878437907) (lf 9150359763266782461976) (lf 1098976173398786098) (lf 63225878437907)) (node (lf 121510733439179) (lf 1135030259721961518) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 81370840555540) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 105014769811498) (lf 4630618117)) (node (lf 778267) (lf 117660831105070) (lf 7305793435686459179020) (lf 778267)) (node (lf 68723839311931) (lf 819740898383806492) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 14630469716) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3178821) (lf 122610311200828) (lf 9597722763)) (node (lf 100616656707719) (lf 1117024662070427760) (lf 909808495569223700) (lf 100616656707719)) (node (lf 58829979607051) (lf 9297996775047603634216) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211023) (lf 1004379691844468744) (lf 7584211023) (lf 7584211023))) (node (node (lf 936828446616682632) (lf 3211625) (lf 1098989367538212938) (lf 936828446616682632)) (node (lf 3020201997) (lf 1116971880478670864) (lf 1098969576329019430) (lf 3020201997)) (node (lf 1089990970954113218) (lf 1008900880974118956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896983) (lf 909804096918732812) (lf 7986896983) (lf 7986896983))) (node (node (lf 10330428896601853558792) (lf 107212584779800) (lf 7231889363602151653384) (lf 10330428896601853558792)) (node (lf 12416491669) (lf 9150404799263056248856) (lf 909834881834975292) (lf 12416491669)) (node (lf 53332555816989) (lf 123157516910646) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 105014366797860) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 909832140035276850) (lf 1543577607)) (node (lf 1564815) (lf 963877535123947578) (lf 738671709997269012) (lf 1564815)) (node (lf 1564859) (lf 117658213859356) (lf 1564859) (lf 1564859)) (node (lf 15369543845) (lf 138554572243056) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 3293515) (lf 1004417079266902084) (lf 9887652997285959254020)) (node (lf 31338833174537) (lf 85771570872336) (lf 1098959680724336660) (lf 31338833174537)) (node (lf 61028197556295) (lf 8265123222106065813544) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194665) (lf 882810539452432392) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 3228021) (lf 115461539594322) (lf 14161191059)) (node (lf 3154468903) (lf 8265105194513416765456) (lf 882798992432857130) (lf 3154468903)) (node (lf 12544308438262509879316) (lf 1116992771199516718) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872496543863466164280) (lf 1004392886789505044) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378251) (lf 1008913529384468508) (lf 990866690986704904) (lf 1946378251)) (node (lf 93696104730989123407757334) (lf 117657945423896) (lf 7248609340) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 1116994970222854202) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023615) (lf 1004423674189283364) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 882810542673657912) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 688163) (lf 9002776801278559600660) (lf 10805780625)) (node (lf 1459221259480481796) (lf 9150666010240467468316) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 1135024762163740756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3154255887) (lf 3342675) (lf 1099000917779185732) (lf 3154255887)) (node (lf 101716168319113) (lf 6862963493724590800912) (lf 90167201726500) (lf 101716168319113)) (node (lf 62128917192783) (lf 100067101294636) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255332403) (lf 74773770788872) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046451145187332) (lf 3506557) (lf 14966161512) (lf 10182981046451145187332)) (node (lf 7583686673) (lf 6715371531134182948888) (lf 7748515314347014651954) (lf 7583686673)) (node (lf 1761433) (lf 14362001454) (lf 1761433) (lf 1761433)) (node (lf 16980599019) (lf 882786897200971796) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 1134999473396146216) (lf 936823496532164616) (lf 33537051025429)) (node (lf 66524816023593) (lf 8265123213309972791320) (lf 9002956971651933814852) (lf 66524816023593)) (node (lf 12986944728738600452128) (lf 14630469696) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 882810541465698342) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 1004413778718703654) (lf 286725)) (node (lf 33537050976269) (lf 878301994438541356) (lf 9003001974662858768392) (lf 33537050976269)) (node (lf 11511308769138242289688) (lf 6346436651858344083484) (lf 1098986069003403332) (lf 11511308769138242289688)) (node (lf 17248821469) (lf 113255335444544) (lf 17248821469) (lf 17248821469))) (node (node (lf 9739988966106397196292) (lf 3195187) (lf 1004413779926663224) (lf 9739988966106397196292)) (node (lf 319523) (lf 15033983072) (lf 7748434233061047418900) (lf 319523)) (node (lf 56630687948871) (lf 774711499179786280) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 1135030259721961556) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723143) (lf 3408215) (lf 1004417079401119814) (lf 5301723143)) (node (lf 101166412513416) (lf 8855211853688846254096) (lf 909817291930681380) (lf 101166412513416)) (node (lf 1513262256791076880) (lf 9297978762848117375020) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662515) (lf 1098953083654234120) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537345173) (lf 3441023) (lf 134148204101727) (lf 10537345173)) (node (lf 7583834157) (lf 8855193843688383250456) (lf 891810590002561074) (lf 7583834157)) (node (lf 1794139) (lf 16912449582) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 909832138022010900) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3326217) (lf 122606955495466) (lf 1597579)) (node (lf 990879889489084564) (lf 1116999921515298860) (lf 7231871351402665394188) (lf 990879889489084564)) (node (lf 94905178124558541550665754) (lf 8264916049926136627228) (lf 990906274210873424) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1135030259721961536) (lf 1990885) (lf 1990885))) (node (node (lf 11342651529) (lf 3522875) (lf 107758515421244) (lf 11342651529)) (node (lf 15369314469) (lf 138551552344148) (lf 7453367392674450538516) (lf 15369314469)) (node (lf 14027382921) (lf 819747496795750440) (lf 14027382921) (lf 14027382921)) (node (lf 15772246187) (lf 122606687084582) (lf 15772246187) (lf 15772246187))) (node (node (lf 44532435656713) (lf 3473761) (lf 945866978798223434) (lf 44532435656713)) (node (lf 3020251173) (lf 8855256889685120040976) (lf 828753594928267302) (lf 3020251173)) (node (lf 63227757764691) (lf 1116987273641459756) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 1004403881369075724) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 13087408144) (lf 666607518889443336) (lf 14429642899)) (node (lf 12282388627) (lf 927825091356901400) (lf 101162318004280) (lf 12282388627)) (node (lf 138003542139035) (lf 102266795671606) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658288700) (lf 1098983322371915796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3195163) (lf 1098983323848310826) (lf 10000343173)) (node (lf 1319063) (lf 136350381572142) (lf 882782499758440460) (lf 1319063)) (node (lf 68723839311917) (lf 837755298235498524) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 123159664394326) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3342661) (lf 7248535612) (lf 13624270987)) (node (lf 1035920284480454790) (lf 684626312492679184) (lf 936830093333495828) (lf 1035920284480454790)) (node (lf 129207314800843) (lf 1080956277062369320) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 1004392885984198664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 3178861) (lf 122609505992784) (lf 1812111379)) (node (lf 33538124849165) (lf 123154966773776) (lf 828755797172748330) (lf 33538124849165)) (node (lf 51132995625029) (lf 8855446056262632734764) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1004423672578670604) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393367) (lf 1116999920173121560) (lf 7231925392399170682888) (lf 12416393367)) (node (lf 134152768077988) (lf 9150422813661565763608) (lf 107759387836476) (lf 134152768077988)) (node (lf 53332555767837) (lf 1080963973643927606) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 891817740586237988) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 1004423675128807474) (lf 4764917767)) (node (lf 2214830097) (lf 1335360) (lf 747678909252026388) (lf 2214830097)) (node (lf 565315) (lf 138548935098396) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1135020364117213262) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 3539279) (lf 990899676537126980) (lf 86321394720901)) (node (lf 7046766629) (lf 756683905322778640) (lf 747687705345048612) (lf 7046766629)) (node (lf 114912858300615) (lf 837764092583591980) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541456) (lf 1004411577682149384) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 3375481) (lf 1098993765584724050) (lf 14161436819)) (node (lf 61026049777679) (lf 9150593946049359642640) (lf 1098971775352242218) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 1135009369000722478) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 1004396185324437524) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 878301994170105896) (lf 7748515291257270468616) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 138548666662936) (lf 9002902928456405270596) (lf 9076653869361651925142)) (node (lf 778331) (lf 123157785346106) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 90167202013220) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 1004418176765280294) (lf 155659)) (node (lf 85837127537679366701088780) (lf 107213926957100) (lf 6272559594774731063308) (lf 85837127537679366701088780)) (node (lf 101717107875993) (lf 756690503600504860) (lf 8117513257211776352326) (lf 101717107875993)) (node (lf 9445746397716005126304) (lf 1117005965339246656) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9740061028098951421956) (lf 3326259) (lf 1004418177973239864) (lf 9740061028098951421956)) (node (lf 1368227) (lf 16912449571) (lf 9002812830075578630164) (lf 1368227)) (node (lf 12027664488512300269574) (lf 9150359772062875484200) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 9150566962934502342742) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892722831) (lf 3539287) (lf 990900776048754758) (lf 13892722831)) (node (lf 32438747488267) (lf 837748699420803088) (lf 9002956954059747770404) (lf 32438747488267)) (node (lf 16174948559) (lf 7896044227642150830124) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 860268902083624972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1597475) (lf 6567671468958578475016) (lf 1237015)) (node (lf 7583637521) (lf 6715389545532692463640) (lf 9002947954557074407474) (lf 7583637521)) (node (lf 51133398212635) (lf 131948912214062) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084845) (lf 945860935041040404) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1089541) (lf 3293453) (lf 891817740988891178) (lf 1089541)) (node (lf 270363) (lf 102265520603182) (lf 765688909715030028) (lf 270363)) (node (lf 855786745484361882) (lf 837755296490569756) (lf 9003002015344788996178) (lf 855786745484361882)) (node (lf 1990887) (lf 13825114190) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3326269) (lf 111063492804668) (lf 2885787659)) (node (lf 30239724216359) (lf 1135024766928781398) (lf 882786897804951572) (lf 30239724216359)) (node (lf 1613961) (lf 9297978760649094119464) (lf 1613961) (lf 1613961)) (node (lf 13429734148749317144620) (lf 122609103093823) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059469) (lf 3162467) (lf 111063493050442) (lf 114908697059469)) (node (lf 33538124898341) (lf 9664200720) (lf 882796790993616934) (lf 33538124898341)) (node (lf 63227757748243) (lf 123156845821996) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 882810539720867852) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 1008913528579162128) (lf 8117306057544056471560) (lf 1253401)) (node (lf 8929061901273685835922) (lf 1116976278525034520) (lf 936849884542795832) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 12214337590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946164) (lf 1004393987374891044) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 105015306321970) (lf 11074117765)) (node (lf 1269911) (lf 13087719478) (lf 9002956940865608237068) (lf 1269911)) (node (lf 11658900736126696767532) (lf 10469507100) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693637) (lf 123159932829786) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3260743) (lf 891820491177246788) (lf 1155085)) (node (lf 2751782949) (lf 8264825971336519286800) (lf 945837292588253204) (lf 2751782949)) (node (lf 1053955576127045770) (lf 131952670539816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 860285394489851912) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570224147) (lf 3309933) (lf 1099000918584492112) (lf 5570224147)) (node (lf 95119232770189) (lf 927820693713305616) (lf 93465736609834) (lf 95119232770189)) (node (lf 46734814781461) (lf 9298239971626505338924) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 105012756578316) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 878296495806578716) (lf 801715507710803976) (lf 10268876937)) (node (lf 134152767963284) (lf 981868287690801176) (lf 1098987168514752572) (lf 134152767963284)) (node (lf 139103322218715) (lf 8265123229802647207990) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105535) (lf 1004413778584485924) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 122607492759602) (lf 11208302727)) (node (lf 4362346521) (lf 5637693504) (lf 7231889370199221420052) (lf 4362346521)) (node (lf 1614019) (lf 1008892084881096732) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8265123242996786741326) (lf 16040911047) (lf 16040911047))) (node (node (lf 702640716170477700) (lf 3260753) (lf 122608700686404) (lf 702640716170477700)) (node (lf 3825541129) (lf 756683907872915472) (lf 9002812838871671652388) (lf 3825541129)) (node (lf 131405532684431) (lf 94563637510188) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541456) (lf 1004417075240370184) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190542357) (lf 3506553) (lf 120953527591004) (lf 46731190542357)) (node (lf 3154485265) (lf 6346382606463792283672) (lf 891810587452342322) (lf 3154485265)) (node (lf 14430134423) (lf 117653516058670) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 1004403881905946644) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 13087604776) (lf 9002893888271801679880) (lf 12550643867)) (node (lf 35737953558569) (lf 8265069170114444247064) (lf 909834884116725828) (lf 35737953558569)) (node (lf 1827035) (lf 1080966172667183162) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 1099000915631702052) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 105014501408806) (lf 1106053)) (node (lf 121506572230805) (lf 107213927120940) (lf 7453151215494289850380) (lf 121506572230805)) (node (lf 1116994424628641944) (lf 774704900902060060) (lf 1098987168515063878) (lf 1116994424628641944)) (node (lf 876647) (lf 138546787287104) (lf 876647) (lf 876647))) (node (node (lf 92919001325703) (lf 3506487) (lf 101162049855544) (lf 92919001325703)) (node (lf 10773096719422698307588) (lf 981897981551394894) (lf 891794094777925652) (lf 10773096719422698307588)) (node (lf 13893165191) (lf 92363272077352) (lf 13893165191) (lf 13893165191)) (node (lf 7449960523) (lf 9298167939321234718810) (lf 7449960523) (lf 7449960523))) (node (node (lf 9346855575561) (lf 3490139) (lf 122608834904134) (lf 9346855575561)) (node (lf 90068884532266470469812234) (lf 963849490866225168) (lf 90167202086948) (lf 90068884532266470469812234)) (node (lf 132505178595473) (lf 9297996777246626889772) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 738667311078342668) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838675991) (lf 878294295977984016) (lf 6051198663690790535176) (lf 5838675991)) (node (lf 32439284424723) (lf 774702704428941336) (lf 9003001997752602951730) (lf 32439284424723)) (node (lf 67626072629275) (lf 1135026961187029038) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926889558125) (lf 990873288258060308) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3195157) (lf 1004418177033715754) (lf 4630585349)) (node (lf 221207) (lf 1597486) (lf 882782497342455820) (lf 221207)) (node (lf 9224227823600260169882) (lf 1116978477548290076) (lf 1098999263142936668) (lf 9224227823600260169882)) (node (lf 1925315) (lf 131955220676686) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3506497) (lf 122609640030268) (lf 2885902347)) (node (lf 56628003266567) (lf 1080987068958376032) (lf 891794097328144404) (lf 56628003266567)) (node (lf 58829979639883) (lf 8264979106917989695528) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 12818677855) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817673) (lf 3309923) (lf 111057922941002) (lf 114909770817673)) (node (lf 59927477723179) (lf 981863889644290064) (lf 7453367402570055188518) (lf 59927477723179)) (node (lf 102158438020456222074355730) (lf 8265069181109560524844) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 891789698409218060) (lf 8121147495) (lf 8121147495))) (node (node (lf 31337759285257) (lf 107212584632344) (lf 8117315064743311228936) (lf 31337759285257)) (node (lf 12013838485) (lf 100065759117336) (lf 101162318364728) (lf 12013838485)) (node (lf 1810525) (lf 1116992771199598646) (lf 1810525) (lf 1810525)) (node (lf 140754468896988) (lf 1004400584444756004) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 1004410480989077554) (lf 13221798021)) (node (lf 1237135) (lf 1135014320695902262) (lf 1098955282677858316) (lf 1237135)) (node (lf 516155) (lf 1134992876326354972) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 136354475212896) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 909834883244310596) (lf 9887580933094851559428)) (node (lf 3825541159) (lf 6346382602065745772560) (lf 990873289130475540) (lf 3825541159)) (node (lf 44535523139655) (lf 1008898681950863400) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 105012487749640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3457393) (lf 115461539561554) (lf 10134659219)) (node (lf 11611226252) (lf 9150512881256066826256) (lf 7674728333653995716650) (lf 11611226252)) (node (lf 64327672045589) (lf 12214255662) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621024313) (lf 1098955282677751820) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6789122479188201341064) (lf 927848736091652124) (lf 828737105475076104) (lf 6789122479188201341064)) (node (lf 30239992635415) (lf 1134990677303099416) (lf 990907372917112892) (lf 30239992635415)) (node (lf 138553499295962) (lf 102260219052090) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056383) (lf 1004418176631062564) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 105015708975160) (lf 11208417415)) (node (lf 10805813401) (lf 136350381572160) (lf 8117333085738890510356) (lf 10805813401)) (node (lf 1613893) (lf 8265123215508996046876) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 981902372551442516) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 774704907479523460) (lf 3195219) (lf 122608700719172) (lf 774704907479523460)) (node (lf 101716168335525) (lf 9297915697060171284496) (lf 9002839860469435924516) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 1135001672419229740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 990866691188293640) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 3375485) (lf 1099000919389798492) (lf 10182981046451145187346)) (node (lf 7583686697) (lf 8264843990133075312664) (lf 1098976173398392882) (lf 7583686697)) (node (lf 16711950551) (lf 138546787123246) (lf 16711950551) (lf 16711950551)) (node (lf 8255266907) (lf 122605479100436) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627467) (lf 1008913530189774888) (lf 9002920909869565952008) (lf 12550627467)) (node (lf 66524279136297) (lf 8043744270026546003992) (lf 8117513256112264724548) (lf 66524279136297)) (node (lf 70925010313297) (lf 13825065024) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657838145) (lf 860288695038050342) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 860285396771553322) (lf 1138823)) (node (lf 121506840682637) (lf 1008913530458210348) (lf 9002677717688710758412) (lf 121506840682637)) (node (lf 67624059232307) (lf 94568469331996) (lf 9003002010946742485066) (lf 67624059232307)) (node (lf 876579) (lf 1080983764853276736) (lf 876579) (lf 876579))) (node (node (lf 11342520453) (lf 3359035) (lf 122607895412792) (lf 11342520453)) (node (lf 10773348923200854310916) (lf 123151745450019) (lf 990873288056471572) (lf 10773348923200854310916)) (node (lf 14027382981) (lf 1080956277062221864) (lf 14027382981) (lf 14027382981)) (node (lf 16040943819) (lf 9298276037806919712880) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 3318163) (lf 1098987173548294214) (lf 1140957193)) (node (lf 1053936882281627786) (lf 1134986279256440848) (lf 765703203366191142) (lf 1053936882281627786)) (node (lf 132506252353681) (lf 963864884029161516) (lf 132506252353681) (lf 132506252353681)) (node (lf 13724936103172250681444) (lf 860280996711710732) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 107212047761424) (lf 7231790284410349322248) (lf 10268893331)) (node (lf 11289668611578869858322) (lf 9297933715856727310360) (lf 891813885987225656) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 1117024657037197358) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 122605479460884) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 93465468461098) (lf 2483200005)) (node (lf 188431) (lf 119859854393390) (lf 7453367388276404027404) (lf 188431)) (node (lf 33539064438813) (lf 100066027552796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 15033172052) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3195205) (lf 12818645052) (lf 10403029131)) (node (lf 127005875314855) (lf 5756068777307456864272) (lf 909808495837659156) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 11274813480) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 860268901815189512) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 3228009) (lf 1099000918181838922) (lf 936836693155233932)) (node (lf 7315234853) (lf 1134986279256588304) (lf 7231925411090868355114) (lf 7315234853)) (node (lf 981902380672499858) (lf 1080958476085788716) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798679) (lf 1004413776973873164) (lf 7986798679) (lf 7986798679))) (node (node (lf 10330428900450345598984) (lf 10939990040) (lf 8117333079141820743688) (lf 10330428900450345598984)) (node (lf 16443187365) (lf 837753097870065688) (lf 936856480001851452) (lf 16443187365)) (node (lf 68725718605909) (lf 131953610063926) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007711) (lf 122606552842276) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 1004413779524010034) (lf 2617319431)) (node (lf 1826959) (lf 1008913531397734458) (lf 9002749779680795328532) (lf 1826959)) (node (lf 1564855) (lf 119857237147676) (lf 1564855) (lf 1564855)) (node (lf 134155788124324) (lf 963883575726997582) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887652997286160605188) (lf 3342667) (lf 945863686705791044) (lf 9887652997286160605188)) (node (lf 57728185999399) (lf 702640712344371216) (lf 1098959680724369428) (lf 57728185999399)) (node (lf 43435743043599) (lf 8855446054063609479208) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194641) (lf 882780300131205128) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 3277173) (lf 115455969452114) (lf 12013723795)) (node (lf 3154468879) (lf 8855401004873196158992) (lf 882798992701292586) (lf 3154468879)) (node (lf 1761367) (lf 102258876825646) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259417144) (lf 860278798225293332) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 74773770502152) (lf 3959660571)) (node (lf 101717107957927) (lf 119856968712216) (lf 134148204068924) (lf 101717107957927)) (node (lf 138553297944732) (lf 1135009369000771642) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 105014367158308) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1004410481391730744) (lf 1122313)) (node (lf 15100813465) (lf 1597524) (lf 801722101559345172) (lf 15100813465)) (node (lf 11953940565910645915652) (lf 9298239962830412316700) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 1008926169741606996) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3391829) (lf 909835989198389318) (lf 5301739535)) (node (lf 828755251310133384) (lf 774698305040252944) (lf 1098968476816998436) (lf 828755251310133384)) (node (lf 53331750412305) (lf 819749695819005996) (lf 53331750412305) (lf 53331750412305)) (node (lf 7718199347) (lf 122604674154504) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 3539325) (lf 134153237332072) (lf 86321931657363)) (node (lf 4362444841) (lf 6862945483724127797272) (lf 8117450195821876772914) (lf 4362444841)) (node (lf 2040033) (lf 14630469678) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 1004410478975811604) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 1135014319756378152) (lf 8117513223126915891208) (lf 51129237069845)) (node (lf 66524816023577) (lf 8855419023669752184856) (lf 990899677141106756) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 15033172032) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 1004410480183771174) (lf 17249018097) (lf 17249018097)))))))
set_option maxRecDepth 524288 in
private def p34984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55de0bd9575a9f611faab9c897121b24ac486489392da224aab8c07304c155be28e956d84fa0502ab5c1ef044555a6390956788fe55964628960aac7052468a556190762582aafc07b0cea12723bdc2930f021dec1d7447f88ce11faaaec01d0c5203daaadc63100460b1aaacc5e50fee17faaabc38107062ceaaaac7f70b8e05bc5c094cf2aa1150623a8540aaa7188c07b555184d210ecaa7c1df042155362a893f6aa9715642a893f8aa93042c13055478fde17a4aa085251222244c4c1897b1242241c2ff82310acd55163f785c7170209ac496821110a322ec4285543aa862b941c38af4aa870e141c88c8caa83079c3bc85250b3154fe051953d84fa075aa9dc7810861180e2f28602aa731b2c3648640aa6f117c0d183e2976b24944b5c96d12d52e062f2826b0b8e17fa1fbc3f7176a2e041f98b7c976b0ffc1fc8ca487ef10041fb83fd1769331666289b507fe27b2662c40107fa26f2661ccc11986149466254f98cba53e26dbd2d92806153ca174d1588ce01040bc94fb08fd15063868540971336dc5c44c4d9a2a31546268439185554d63fd87aeaa373eac8b4854f21f915060b38540978f2f545e38439173927ee3fd822d2a4219024e3c9fb14f20fec4e34d15aa36349c21d8d14aa6718c401182c8886711742195531848a093c0eb552f809201bc054487d916221f26dbcdb707f60fc46564db799920fd46db552d849a096c0eb4bbd80ae120a5c4cbbd17120fbc5ea552b82ba150aa94d5212a49549e2f885ed0b09549603782c8aa4717bc2f8853caa4319cc33887e287430a2c1d0551f84ee075aa8ec37d1ae9546e21f84451bb9546623a815d0a81545e3c084329bd7380c632843b1bd508b63fd822caa2b11d42a055138cce0184343808b2a23250c412c91f104929b64f889c307f629b2a87d3e727e2135c9fa443588ba10d2a86c6a7019a0c82a85c27901d604fa915d22f24560cb491d522f86860ca491755098c921a1a23dc46708f5541e14480af062d5416324847eaa07394472e85bb1ca9540601e8480a9ff0a2405d83168903193c24048c5923e231241dc91f107553f62338209291252fca7dc8c7107b22c441e54f980ae03daa7bd1ff240e15348f4545f8cea517aa7ac7eb08c553ce2f287f30a06180210dc0eb01ca086c039802ca9e3119c327847ca95f193401a94aea9df02bca5154ed8c9a1e7c35954eb910a20d2a74c4710be617c424e54e781760c52442c9731109050e69786a91cb104f60a18249027953961bb838d1621538e0b3854487b711641ed54e1806e11f404394df903e22faa6ec03708f9531623885f3298a402aa6dc34f29b3013c07b54d781861332a6ac5f1034e00b40f582609683140c27e8b4090ff260c43f54d38496097409d54d18bca180410794cf9246212e4bd884aa99b1df43bd864085571a7c36940f7851a0aaa079c0f3003203da163c28f058d532e06184cea8bf0a3ca2f54c983c2166aa63c0c309a1531603d849ca98722dc494c92b125153060268157005908b636487e2845708ac122822ca93f1884a4f86b2a97f1564a5ec14902f552ee325829ca97319b40348492a96f0b4ca5ac29b29670224a58c861103f25d440f54af850a0d2414f54ad80c206bc04554ab9296218aa54c905130620faa53c2ed053552963ce86b2a94700c409080d8a9431884a4fc94712e624baa4ec28500760d2c14f549b8d261abaa4cc285065e0a7aa4bc69506721abaa4ac13301e1524e23e94918d66523e460894b92ca252aa45c79f0e4521d6a4588749027204c4af8722a91b1d340d683e691ab2354a45c9731179522632980410ab21202a43c63b0c4e120aa42c551029605eaa41c26b048617fc4298983124152060bd947f90ca20e64aa8838a8fb166c121891312f62152a3dc1970e7206fc3af9441908624ac4b746f188b2065439d83dd0ebe22444c189668d6b1dfc2d846b188e65102309c6b50c261ac2375c6eb0f961bc2a3cc6930d65510635380cd099d21ce3c384308f6f190436987030fc50566003800510e5055e0ac815704c1086e10a821b01ca09840ab94408f6b1ed43e387b6a8830a3c077802d042a086ca20546b8012000ca3548738dee0e8227ac5f309e9206e40d887291a3247c4685469a8d221d2464c97311a9202640488c8a8db001c002946ca8ef23244b9893a91bb11bc46e547592e621d2a39c8cb11ad51c634a869326a923ee40988faa8df0024000893d8cce1242406c80d127951b620d86f70745222e409888a91972034465546b8d26130aa34c973128d21b64ba886c91bb19642414817902e2372435c97310d5519e444887792ca21daa32c6690d0d20ce49381ab92b220ca0d3c1a7035600b2a31c1a9034a00b20cfc1a1033e00b2a30c77f03e216c2a2fc07b0591517644f898312ed024e049809b0059516e37186df276d51660f681f109a1515e32387550e39515614780230c620b2a14dc2850535514e5418525150151463e787c703de10caa27d44714ea26941be8a34a88f511c522837913615116a228a6aa89b0e44587544b8dbe1b8c9ee54498dbe1b8c9cc544786f60e444cf5445946e0dec545544380e6510603b8260a87f0dec1c88b1ca41b0bdc1ad519780a2120a8c6d18d232e00c401a920ca32f46348cb803b231546360198039007e4632a1ec27508c5) (ReplayFast.packedGroup 6 0x63c1ca83e6ac0322c445255ff901a24baafec0d91062231aafdc6872bf3203445f55f780fe57d61568306abe71f5c3d955f180d602a2af7c2510281577e135816f2bbe2e02af6c1f10ba208a2af5c1f9086557a60b7820eabcf213c45b55b3ab6611faacac7fd2b29579648289210c05578e037802ca9ab039ca6a55c583be57120f6c1eb03da00b2ae2c4432b8957863829518abbf55f40e055dd8f921f443d955db81ba1accaecc83112a11d1e3a387e2abaf1b1427055d58d0e574e4068860aba3130c40b8858ab9f00f406e55cd8efe173c3d955cb83be10ec10955c98b921fa430055c783be57163ba8428ab8706140bf802cab83239449b55bf926a24242b455bd8ffa146caca55bb8c0655f40df55b980fe0ab418155b783be084c42589230bf956d614e95b390d2231aad8c0a104fa56a412b81d68137026c074813caa0b118ca8281beab5f1e242da55ad82de06eaad5c0e901c600b2ad4c0a12b4f09f409c55a583460f9aad1c04d01dd56860868140ab3f212c42a497f8f522146428897eab3b079c2cd559b86160d52accc0a32ad9565e03782c6ab2b09ec2ea860eab2707c42d955918d7a1382ac7c251027556360f085c30ee6166aac5c1f90f1216caac4c16f042121164228918aaaf22dc4948602a99f533c109554783be084aaa0c0c301e954a628d860eaa0b210c45b54fd83c253d63b985250b3153be47d88c2a9cf1dcc2cc54e592be248aa70c8c510b1537643e885a80db2064490406b80d601b413054d1902a2162a64c243126d5316329956892b31dcc4ac54bf8fd21724ac254bb8a3a1baaa5bc0cf027952963d3864d0f5127ee14789fa8437013410d54838bca520aa49c4672925526639c9546a87b0a3ca94522f84d65342662c46729c12e2601a94b6938f0d0491745ff8fde17fa4c6c6552915262e32694a48de30fe4378498986fe555a4c3c5e72a811df601b9504845b1df41164985998a271a241c4730905260e1fb8b8893030e3ca72497b88aa53d2240c467090125e62f894c492eb119ca6e4973808253f24b6c69d29cd259619c94ee92b3179ca64493d88d224f2495c6552931247e14294ba922f0104a5f439f85160e7a14bc285052d0c4e1448312862f0a2418b431585120c52300c5e50c011236234848c892711a424943dd88b20f7215dc28705750ae614382b8898711ac26143d988b20f62212c45708490da622d8368853b0a1414e4299850a0a62188c28906210a7e142829e87470a2c1d148bb88aa50f2231c45508c511f6233847c88f3119c23c453388da14ca247c469091d124623484908a6311b4298453788da14da2cdc5e70b3513862f584e090a722ec42948b9917622e2453c8bb114d226645d8898908b22ec42242439256090a481c92b1205213e495884e91cb24ac47248b19256245a421c92b108500564588014915f22c44574869916221a2418c8b11061209e4588826911f22c44474815923e2052478c91f11e120be48f882e92af25644ab48e392b2238a440c959110124064b68900921325b4484495f92f625e2489c97b122523fe4bd88fe914325ec4504933930624ca40cc983103124464c18910920b260c48248e19306238244fc983113d22464c1889092ab25544af491d92aa2472456c955115922764aa889c9237259448d48ed92ca23b246cc96511b122ae4b288aa91072594441482d92ca20b2363c9750d8d23ae4ba88ea913725d444d485d92e62172403c973100d23d64b988f48f8b26243e24953931a1f1249cc9850f8924de4c587c4926b261c3e2493393021f12363c9530d8d188649a8620926324cc310492f9262188242ec92f0c41216e49c862090b324dc310424390b6090a42bc8590485214e42e8242908f215c121481990a6090a0f4c84703d1005640c8014902b205400a481190220052407c80f0029202e4058014900f201c00a558780aa557a215c4570855109e22b84268853115c21445998bce16622b2c5e90ac9159e2f485668ad317a42b444e58bd61392271c5eb09c5130623584c0898b11ac26244bf88d612fa29ac46d0a6956162f285fe8bf717942fd45fd8bca17f2aacc2752ab154ee22e953a8d6b17bc35a552f85f254baa92c28f2a49465e2379196977b11bc5de551788ba545aa95c4752a5553ce13994f2a9ff1a74a7f54d788e6535aa71c70d29c5531e23994c6a913119ca44549d8ca25272a65c473299552e623494b8a90f0144a43487388ba21caa30c5d328c113e62f984f886370a4418d431f85220c7a18ec2910639560e23991968b5b17bc2d6555f88de120a269c47309a5133623984cc899711cc26544f38be613ca278c5f309e113de2f984f687cb117c1f243e988be0fa21f5c45f07d514f623a853c886f117421b443188ba10c2217c45d085d0b2614782c8858b0a3c16242cb851e0b2a190c2910641151623a85448a7f11d429f42c3851e0b0a2b9c5f10ae50f8e22f83e287cf117c1f343af85260eba191c29106451276238849c899f11cc26744d188e613422a1c4750a8516d62f785b48b6317bc2d845af8bde16ba2d9c5ef0b65516623994588c1f17b4307553388e2557aa91c4752a455436148950c8c7f18fca99548d88be523246ec05511b956060a483a129d605eaabfc1bb2afb2494420c96d1081215642a8242aaf7010423f55798296)) (q (ReplayFast.packedGroup 6 0x92c129845f1e36088c1038c0f187a05cc0bd83f90a9e3154b2d8ffc820b5a1c80d8bc71f5a404c3258e1518ae00fc14f886710765a14082968d02f50416b43901b178e3eb4809864b1c2a315c01f829f10ce110c082968d8a9e3ff4b45c659232d5a261808cb0ad0f2f1c7d690130c96385462b803f053e21944aa816b0e2259d41e6967f201a15444c690169c2f225c42181ba98af3d7c70b83c12036404c5e38fad1c2a192c62b82cd0532218c4a58ffb202e40143cf96738dba1ab262bcf5f1c2e0f0462b9013178e0b9c7d6565185da3b22754c45f1aaa0fe45d14e179fee2f1c7d6901305d61f843e78e171d521ba46634ea98dba405a70bcbc7060138565e38fad2ce60c945e38fad2cc25942537cbc71f5a00fc14f88631296405c80286b2820b20ecb428bc71f5a00fc1428ea908ba114c22f817902f6099470b8dd71ada36c4537872b03be065470a962b112e090c0828101102959d637b96751fe55a160a58149201a3fccb3fc45d08be59f60b3870d075d59d622e845f0de61bd41d781672019566e067959aace70c9c7f850058d2a40147f84ddf92961ab26eed66501b136ae0018005062e519c1d14cc9978e3eb41a4901698af405c7fd87d70f9e59f480d4c4d88360ca46844bc798ae59fcb308ff11bbe3fdc22e87cf08be1f748098cc91ebe0f0c1db901b0eda3fcc7fd8755189a106c6d581871bba0fc45e34cc99992377cb3a4cc9acfe013c6ef8c572d0e59cc07b865b199159ce62b967f2cc23fc405396852d12315cb3f96611fe2377c7fb845d0f9e117c3ee8d0919f60fe4693876d077259cc7f9568998ae59fcb308ff106523feab42c45d2d095a1e0b58c572cfe59847f88ddf1fee096422e824b1d92075c0db9685977e2e8c1868b92acc31174b30567f9e36377c7fb8c5708ba092c129845f1ff659fcb4283c31ebe088c1038c19183630741f9843d189a1cac616568598ae3c6c7fd967f1bbe3fdc12582532d0a3d7c111820708c23072b42d01b18ae3c6cb3f8ddf1fee1f3c3ee90130eda1d54b41c45d189a59ec0c38b9cacff0d3480b567b88be341669383f11a09377e1df901b1ff6315c3eb87e10f9e404c37490170f5e1b743cf83431a9d315e3eb845d0f9e0a841548c5729b63fc480b8ffb2cf63fdc1df83b120361ebc7f9879f083632f46b383731bbd59ee62b8ffb05520a84a6d8ff108ba1f843e784612cfe0ee47f9841b1abe32c41ba837705de2ca4b3d8ddaacff3fec23090170fae1f843e7901b0f5e1e7c6bb8ccb06ea0ddc1778b3f1c5659ee76481330dd9315e150967b18ae59fc7fd568187e60fc40bc95610e4159fe7fb8f5f1e36092c129820708c2088c60782f12025315eb3d8f5f1e360a843eb824b04a60efc7fd82232036081cb3f8c0f18620ddc629953518ae405ab3fc2a120363fec3eb87cf202e1ebc3cf8c3906e6305262bc79f18ad59ee7fd83bd1fee0f0c15084612cf659fc7fd8ff720361f5c3e7845f202e1ebc3cf8db907ea073c5eb567f9ff60f0c80d82a10fae1f3c80b967d8f5e1e7c665567b9e3609741258ec90272047c1778aea99933fdc80d87cf0fba404c3b682f10eaa3322b3cc6452cef1b7435756759ff611847fb567388363feab38c0af01b959be3279492acdb18142f0500588ba1a343498323019a4012b35c461080d59a620d86952a0d599e20d83a2accb20b44315573aae658d2b25c08b011e0184090964b2001598e2518ec8acc3030418d565f90c22034431894b0c960cfc36e965ea8ff05e4a3f891eacbf1abc30b8682acbb199c0308492acb71f3c3ee876d2ca60c12b2cc6672a11595e2b59518acab1bfc0aa8532aca71964b275651a02e0d2c78d564f8096557ab26c6f70e41592e24f9008ac93117c03782c2ac8f115c3ba8932ac8b224445956438ffe1ba23d4c7750f510a5e01f8296ac832ed43b0563f8e72065c2b4561384e603fcb098602ac7b022ca58829cac77017c01b808b29be11eab1cc739032e1fbc13881bb107e210448289250ad2180c242963789f612caa72c7e929c90266085810d0059024604c80910059109e0ef8775084d58d63a0819d07b958ce225830d2b8d47560cb87390acd46ae1ca87110799255e32b847e8427110c10947c18f820bcc17292f28f83475417391aa8dcb2494493896b12ae1d7c3e086e4ac63058401648998c0658ac44c892ca8c7518c01683a707cd58be1d5843288570e5421554c181820a44a60562d818203d2a67d4cf2b0958961fc9624ac570fe40ca873b07b9050e0a18e54ac5306b42b956278e721d6ab12c1952c4505860b2816104c12f9e0cb962296eb2f9c2e48b74ac471fbcaddc2712b75588600b801f01e9587e22e81ef04c158762e8860e9ceb07bc21a4e0f967a13fc7074b5796ae3a6c5b484ff1ce92d5e5ab85030a0239c25abcb6709fa2d5ab05c19d2c1556763bc959cac3358645a5561b83de545ab0cce570a06396ab0bc19d0e82090c44b83da80db17940cb806d0c05585602f82ba98cb395c2e48c64ac2713844718926ac23171413894e5ab0a53943d3560f9132254a6c5c0ff01fa362ab06c47508e616bab05c74107b525feb0481be91cf214c473421383be1dd44bf8212ac1321044235607ab3e0842b02c64908f9534602f866929a1214642887a6ac0310a4b00859aac07115c44f8819084e) (ReplayFast.packedGroup 6 0x45fc8bc9069008659fc1dd91571f3642fc2a783491fe10e761ce90eb21b73f7cb5690db1df55ace22e862d0cc20e6c81e96b181820c8a86dcfdf008645e4172833f21b55abe26a8490ad5b010c8bc9649059a0cfc8a4cbbf053540ce05780d8873b117c1ce90332d46452487c8edd21e6592403782cd05960cfc36e86230c5a18bc14c886310c2252c40686830e9e43cc398878d2d5a1ab434a9028a2935a8c0218cc91e025924166891f10c2203434286e309624522b56c45d063a0c8c060835aad572024b54c8bd08f95a5e19f9696ad4f0cfc14d56a589aa24f2664c33f19915a8e7af845f0cc2199c165806f1dc540ce1ce8f5f0fc21f3c7618fc71fca592433382cd0dd21b74342893f129640cc7e686931c02360c1b686aea0675a6c7d88695065a1aba1cecf5f08ba117c81982cd05da0b0c1628fc11f8e3f9402c801f0c5a198401b83231f620e6c7e684cf09aa24f440488bd12e90e6e34a84670516117422f80bb08fa22f442e8807073a0e6c6d350339ebe40cc8678fc7228b010c8a2847ca1b70a6c86d8866a067114c8198fc11d4a3f9480296a31f99401601b866700c211a4145869308fa22f446388bf101221744139004ad4700dc752866700c211a414584532d363ec434a90db1286216434286870dfe1bf437c87ed0dae24dc486847d117a231c40488270926475404550db918a25d2819c66700c211a41458f5f0fae1f8412e845304a600d4b518eab21e6247c819885f10ce21848148809104a2034b4d893d0926022434284f921aa157c08a86d50a021a4c86d885d0a421bcc37f860521be16cc29e56a392ea5a8601a866700c2231c45f882710d22034044829b07121a12b4fc91f2d3b199cb4a569b88ba5a6635380cd06455a5e14d969590c25a4e40694d38dba1a128a2c8c710d2247a819c66700c20a2c34a83330536217c4338861101221744129005901a24f424986ff0dfa1be404586850d0e1af48ea87ed2003243449b4eb9820a3d7c22e845f1d72188c32186250c4e197432c82c505960b3402c801f004201bc19183af29a6400488f917f20e23fac8c2904708d2199c14580350d2a0ccc14d885f1012217424986ff0abe54548b2500188ba117c1d78323200a41647da9069203e41b42348667050a00d434a83330536217c404885d09261bd4800500588ba0c8c3f0825d200a40cc7ef9179207a12ac01a869509ee451414e84cf10be44bc46484d70176130a819c4690dee0a2c22e83230cce5a4c404885d2d1a24f482184d50d26133c819569390be24ec34296911fca12ac36d8fd0ad2300d448f568d8cce11a4b46500588ba0c8c88990051f8e446481786db006a1a54199891f2d1f218c4a586aead1b202442e893d0d3a1a5426a84cf2269534e7848f011dc63bec7618ecd1d9e1a542348667050a0ccc37b885d10be0a627d6d5d30d093bb634a885c9d733eb42578efb09563bb43f087cf2abe0144a698eb90dde5a26371968782462d22b42c83b02f559d61c8966386fa35a2b2dcbe52ca359446e0564b8036557a7d6c07f020a3d7c22e87e104ba117c5de955f002e006400d802f00aa014425582c3059613dca6982cd0c5a18bc2678323075e592c7d6565187e20fe4701564b8fc21f3c377811f2bab2c4c5a4837b165d51fe31783aea20b23ec46750638c96575448f501ba962022a80bcfdf05ee4252809c5eb0212090a806c8cb1015402618d901ea00b12ac88250018abe3ff6a8a90629f5b3d247878f351e423cec75c8f151e3e11a4145814900c202ec48f881510cd3d7e22f8ec98cea01ec1654e15807e06dca3f4bc78c5a007c1654a89803e03ba082cbc71f5a38540828ffd0cae3322082cec9201204147af901720261b6c80288dd203659d43f087cf0dce561c3218e15178e3eb41428a890d5e251c4a8885d10d2199c14c900105da598a764cec920253fee1a980f49fef02c4433882f01b93fce27386b09fe356cc14f4f1b8cce1232764cbc71f5a192c2558ffd1c2a2f1c7d68cc98086315e14f8bbf90ce29be462847c820b2efc082901b0ab23ff453784ab201129be082901b202e401470a8c572026218c4a58bc71f5a195430ac6db0d5d0a5e2ce94c6820b0a5cb428bc71f5a00fc0828e1518ae217c4338885107605cc6648ec9076a3fec7f9843b08920e8c30a8a6e999319647fe901718ae219c4628cc89d933fdc5df816b178e3fc462b8867104a0a5c5e38fad007e5a2cb278f1b1d920ba4b254297835e40343b4845f052e105a664cbc71f5a00fca784297978e3eb47fd8cc9059a0a5c431894b2026192c80b90052ced40365df816b178e3fdc0db8ec92ca63fc67fe854f201a59fc1e24bbfad0a315c5e38fad007e219c41d817b177e405c8028863129638540828ffb08921aca5dfcbc7177e3eb262bce15178e3eb401f829f177f192c80941059ff6315c0b5824b04a604141118f1b040e2f1c70a835b183904160828ff3178e3eb4809864b1c2a315c01f829f10c6252c22e8bbf08363fc40608323202e1a34b3b4bbf978e315c0b58105078a3eb4809864b1c2a00fc14f8865115a11742268dd702de2efc20881d52ca232c2082d6872036404c5e38fad08ba0ed4b3f8ff7201a0bacb2d81052d11596e5e38fad20265a1c80d83b51fee0bacb3f900d0c96385462b803f053e219c41d968502d6))) (q (q (ReplayFast.packedGroup 6 0x1f740d781b707f20fc44c19509192e32c43b6893b072e0f0c403830f1ec5302e1f6845d0f9e117c3ee8ca3194a302c4c18b7d0eda1cac0db83c3195e10f47b94c0b88be329422e8ca304b2092c0eb81870b0616040b58c0b194e32b465481df0876551279ac2f5006e231c45f8827101a022c1fc95089df73bec7664f0190ea11f277dc45d05e23b5c230841b19613b8e150839a989b0e6c150832b2d823b7417a8f5f219e018433396c308ba117c16182c528fe007c316905306460a2c8148c4d1dc61a1ca89893b00663dec1e190f90dee5a32771c3ed04b2092c22f875507ee43e4754c3c303ad31361f687cf08be1f740d781b713063dec5e3c3c30ed90e6e19596c32d823d7c5e39017059a0bdc1cd90cf1dba3aa44a18825205241f43f087cf0fba31340198f7b078643e43b6875521e61ba436e832d1a993aa67af90cf0cce0b34b6186850dba43ca1cdd01705ee0b345e38f5f08ba117c77d9009006e444c754908120423c04333806101120454078801f004a030c16590850c5e0ebc825839b21353aa67af96c11df6405c17b9009222600dc23382cd178e117422f8c4d205e0a24754808b011e016408a811f05963cd4317866101e23b8c01280c3223e0ebc87f875520b21a74a8486f72bfd3aa63e787dd036e3e041e1876d223e1d54b3d83292155313622e87cf0fba018486d8089036e3aa43b683b907863da47b18c4d1ee53aa60d7845f1d5259eca36c3f907fe33ea754c38506de3aa46ba5113806e3d7c80b82f7059a014c0278f012226047c78796b91e69444e044808f00c206dc7c04f01a1023c940308f00a02f117c1618017202d40265e396c11d9a1174769900907723b3c76b8c4d88c23132684c41b1a114026b608ed30f9e117c3ee876d1e1240248898017054a0b0a889d113178e5b0476696a3202e0b34a848943118a11fc2ac8ebf1dae0ca4b415113978e5b0476696a3005e010475f9017059a542449d8885076e3b3ca368ed6a02f117caa982c49df7209c4a296c12d9e00dc02096a31d7e0ef476983c320120bc4a844ee39dc6096412583c321565afc7c0432bad8643acb5596d308be0cac31182a705890cae8bc96c5207a3d7c88996c11df6018401b829508be5b2416682f7202e0224045832b022a047c0db8f491f3603c41db801f018641a416596b3225d0cae77d825904ba092c029804f1f36075c7a48139036e0cac08f8ac0ad93117c161801701ed5aae8bc96c321d65b1481e8f5f22265b0477d8061006e117cb6a96c9059a0b0c162947f003e18b43309069073644bc26784d52d561242b6ad6c321d65b4eb608efb2da300dcb67c8272d9b231c23e56c9ad823bec01b847d064a3d7c88996c11df6018401b80891182252cb64837d07225b2e1508c96ad935b1481e96c78d2a1abab62cf5f22265b0477d8061006e0974125969b225e45e4349847d118e2304413894b178e0c941a786af1e9204e44c08f00978f117422f831d178e0c6ab61d6c321d6193c8bc56c38c8a192487956c185f25922b5fc1d708c20ca40db8b92873b3ae41ce96bdad7a192c3248fc0ad7b43ac32b8fde873b3ae41ce8104aac732041bc8c8692171f843e7956291c7238c48556bba0520cbc85256b588ba117c0ad83aead5f065cb1396a1a88206eab4bc1cf2d2b08840c6556389621bba8aec59d0a7944662ac9562a213010c8ae829ca1b7018404550099e121d547694f01823e0222752c11f100e332641480d4873b0e747af8cc9219e43ac7e090f30cce3a9476e82ed006a5a5a752cf5f219e199cb2482fb059a41f419f86dd0eaa0a64ae9868299930e747af90091d4a3f1c7af8cc922313a9686d8ea51fca010c8848f012c920bec166909b053a1d548aec861101a5962884c04305da5a8423e4ea5a1b6199c37b828b08ce117422f8cc922123b0c03080371d4a0b3416182c5003e18b41918fb10d2a0e6c42c8fcd200b2344b5784ce9d4b00dc75286670516119c22990051f9a5a6c7d8869510ba22f4a7851098e221f843e787dd2c920bec3748fb90eda1b743aa8d9f1c5202941bc8b68a0130e748048fdf20d2010cb3f947f22ae0b34b5a50099ebe40247e390592232010cb3f947f22120b342a6829d10ce23142405009a01259fca3f82cd2d2a3f948ae80432d6b1534b56d5b305395a56a3f82cd2cfe199c233845d08be2efc7ea86f50a9a5a54165862d0c5e0ebc012815b06463d6c7d8804105121a54a70847ead2b119c22e845f00b2007c010806f075e3b0c31a877d064622f47d882892d1951fe22e845f05860b14010947e977f010c48fcbbf05390e767af845d08be0e74b569009123e008403783af0c5e1c1c16290f9223e3c247f59185059a00dcb4f491fa012117c16182cb059a198448f8fc121e65ad4b4a8298ad7301840db808a923f117422f82cb0c5e0ebc0ad82c3059a59fc7af96bb2d723f1c884891f1f015aee7f2915d1f42247e021891f0a9e56cab5cc45d08be0b2c31783af02b6198416182cd2cfe5a747ea8f5b0a9e5a4e020847f2d2622fab4ec0432d3d40267af845f20a641647da906d0086402416182cd123e0b34b4e5009a01218b4021845d003e01bc1918ecf203e0bb4b4e833305354026021845d08be0b1416582cd003e5a7414d832506664022b5bc02105955ad67e090f306924292b56d0eb1fbe) (ReplayFast.packedGroup 6 0x10408282d7065a0d7481a96812d9633a281ac45f19260a846724f419e8242d4867896320693d561d883b91eaa432c85090cf12c6411a821cf4f0762426c86290cf12c6410a867c34f2cc1258e230810505ae0d74b658962a05f06dc68a496392c60412341c6830ca619348794683865e1a0c327902f2309258e1948962a05f193c1dc8fe48d073f041dc90f8865f0cbc32b865121e50cbe817832f0d0659fc0828f9b22ae0b3c2a7830ea157007c078508580be0b4cb1e43f7828a0fda82ec2cf020940be34190ea9e4b1a54359844329fd3bc62a886f52915233e1858352865f1a0c14a96b50c6a0ecc4678f2f20fa429482c9029065e416481490a51de241641a94ef1820a258e1ae846119d1233e0828043119e258c434892b859e0a72467c04307660eecb3f8105119e3d047aa8f250a9a4172467c3b32d6a18d4379815b077659fc1ca804d1de240bc82c88cf0e4624ac81287a12d2e40e2495d0bf008656cc4955081820a11841ae8d6c919f010c08288cf20bb0b44b56505988ba5ac2817c04d205e45942a3969722e940be026854d0aa65a5c8a84ef1809a010c1d9815b077659fc82c829d1de2219444e902f20ba42142a68553216a42048a85085a0ba010c82c829d10ca227402691652196151c8ba9081844206340d7966aa0bb010c82c96aca05f0eccb5a86f3072a233c8178720a0b3041416882d31da53bc63a7804308be0ecc1dd82952cfe0414156829d10ce2094462847f205e3bc402f808b035e0bfc4c14ef19de21534784502f876659fc1ca88cf0a9a4232341c10505aa4514341501781123e9c15c50098eaa1c82422c845037d26361ae8c968d073cbc08282d50d060a6419296612d751a0e432886112aa203487986dd21e6041433482d5052a0ab43f087cf0d06263487c83b5214a41f43748301200b11846634ffd86ba40a24c6d67f21be1d5437a907d076642947bd855113193e9e1be86849f2b0d2c14d498b8d2a262a7c7c58909893e1e33380610d0a022428084909ebf00941d74f3bad1e0a6278fc6670db61a1277dc6671db93b8e04495110d09243e429890f23a93b7637186849d7f106c6d54eb989ae51aca39946e9d530dbc1c28d72995b3c7cb4d8f3a99531b743414ca78cce1a12651c37d07222e8a605c7052a292f1e1f88ce4919f42841dd904a90fb18d419143f78296117422f967f075e1c1c8b2439d8292052c7da967f1fa90e6ea6f847e872f02bc05890292d364352195c03708fe537c044430f80865ab2082ceb9020a0e741cd82a1061e0e6c19596c32d823d7c22f82c3058a51fc02c801f004218b43178661072e3b747698ecf077a0efc75f8f09008205242ac8bc7073306bc68a439788ba117c162862d0586007c191866100b251fc187839b064a5b0c7af8397219e41f4829902908d20ef41df828b1ef643e485281490dee106c29783a321aa4014446439788ba117c162862d0586007c19186610c5e008402c947f061e0e6c192832b2d863d7c01b83970732233c5e38c0b0c3a1bfc653908120423db484690770836328c469880910fa22f4a8394ff08fe3c94842855507ee531a653c45d08be0b1431682c3003e0c8c330862f004201647af83bf1f4e447c82390cb22ca106c65188d3101221f445e950729fe11fc7aa913b0aaa531c2ce91749947124c2af951498170a2c233845d08be0b1431682c3003e0c8c33080591ebe302c23f88bd1012221442e8ca3077e3e9c82390cb0292599a651c45d0646420481084910d3a1354267908498170a2c233845d08be0b1431682c3003e0c8c330862f004201647af8c0b210240847b685550a9e424484695150a8616742af908509261a74626c8d110b1302e145846708ba117c162862d0586007c19186610c5e00841df8fa7208e432c2aa854f083645d48b2852f0a86167489d4bc7864a233c145846708ba0c8c22f86f7178e105c3a795690ab2154c2a68f731f2a3e3c2a1859d1f0e3d8c20d852e978f1c441e448cf8516119c22e8323077a0f0c8409021214241dc37b841b0a5e421426784d109aa24f44698809111e22f41d1847f02aa154c84683f78b3a42421ccc28b006e3d7cb60846708ba117c162862d0586007c191866100b20c9412c824b035e0e64840902103ae0f0c85090770dee106c2979085099e135449e88d3104e0bcc0454399835e3d7c22f82c50586008400f8059077a0efc1cc8f812232447a1ccc28b006e119c22e862d064619841cc8f631ee63e9c20d86f707ee05547c7852f1f0e133c268859d09aa3e5449e85530f42204c467452f8d3a5374a7f43f788ba0c8c7b1828b074622344688815092202ec26a84cf1f0d0e660d7862f029234542a7855922ca15f4a8a4397806e3d7c233845d08be0b1431682c3003e0c8c330862f00420164a3f830f2d864164825901f077a0efc1448f6920e2156423f88bd1012124424984d50abe133c82e869d01762174403852f1ff90c3e19596c32d823d7c3e7845f0fba0fb46268ee305860b14a3f8059003e18b4330830f20b23b3c01b82f5072e544c0d781b713062f1c7b4439787da0964125845f0eaa0fdc7549070861f117419183ed04b2092c22f828b1df600dc17a8c0b061e022c40e8827128a54243aa83f707e6075c65883c30732447cb469046861f0bd401b828b08ce0fb422e87cf08be)) (q (ReplayFast.packedGroup 6 0x258441d94849b631a5419c95069b5b0f7c1644dab8cd258526d4c6670d0d21b6436880a9b4f20f40bc4da58e5e1eba065c0cb019a10d26b1c74d2c51220e021829e90df0c640fb842e87270ae41c9888310dd354e01280f499530b3c14d4c478746245c61fc4430e452ee625882fe9767118c158875a8df324cc4b3875e873f195437b829d073b0e84442885e86c70f4c84d433382aa1bfc29a42b7812e0cbc1b190a51e52010c32b82b710ce231423f90c50086195c7b982b710c6252c2a78559216a432c3828333204a598482c83250d1a18941ce83c486673dcc2ac90cb0a9e42d438290c50086195c15b88631296217ca3a8105050e0ccc34a86b30f1a0f143b487310c4a0e7c857835d12d9114e8098936873f153c2aa90b5052e42e21b1c09706c63cbc0218657073e315a1ebc0ab06450e7e1a48f4e86c7025c1978bb306c50d96b30902886c73dec01f9053020a0f341b190f30ca20d2415b885f10c251d440683652052416431286350e620b3c3a790eb0cd232a21b2c10508361a545dc43639ef61e34879803f1d5619441a482b710be21944319475110a22b44a58363205230fc82c436382920414229841b0d2a0c4c18b83a3089e11441cf86ad06ca0d8c05b86f90dfa1fd410083d7299130ee34a86b2985f003c1d14bb986ba0c4a5d9c0430cae0adc43388c517410e76359878d07392e8632b892b808611f21cec7690e610ade4958104856322e44b84097865e3f0478a80971f7a3ee47da82b11eb60f047f586530dee0e7415b8fb12cc241641928fe50d1a1e7ca768723113725544a642b79f720f047f5839d1f7a106c082845d056d0e76026854d0aa63f547ec815d03a25a52158cfbd1f723ed4125825302d60f3415881fb073a089a1fbc6ff2ccd0e763b483f7064a59841ce8fb087ef0fdc3c68bb31fca193c020814908ce0414143841b0d2a226c39886251fbe19a45c886ff1faa0a5c7e68f0129fd2e461d1888f10b5226e02081490de61c141d18fd5111a153cb4243f787ee3f92341c4510746101644288a887ef1014346869507ed1016327804129250ac60208fbd1f720ac42a78fd50e0a1da420283250d063ec482c8fe50d1a189432787310f1a524a341c10508ba106c341835d185d1a0e20d8fb9020a11740b78683174210440ea8c95110f0b64761468386ba0412202c10508ba117cb308fb108360e7467c8c1b19ce05bc1578b91082232121cec3371fc90ac67de845d056259847d8841b073a311c2228dd6873b117468642b182923ef4082845d064a0ac47d8841b056f0d746b142b1a0b23f94346864f1e8102a6ab3872280c70a1c05980630029025e78a80a905623ed408283d307da117422f8fbd078a0f1c15b8fd508ea05743828543012e0e747d84097809a0fb408282ad0fae094c22f82912d3603042d9802d04420b5c230818d194a025c17f42b7820a0f4c37f81550742221c44d82d708c21012158cfb5020a0f4c1f6845d08be1a0c15883ff1b4a0adc6dc87191fd62ee47ea8fbd0a8e110c7ec822118790ade7f28fb50f1a3ef41e3841b17723ec47ea8da70dfe05544a3888507410ac63a786831f6a04141e983ed078e3f945dc8fd50dfe05542a383a11fb22234444888b044220944a582b11f7a0adc20d8bb39f62416431286350e610ade22e845f1b4a36b42248c3a8563193c2338105050e117422f878d1f7a369c7d8869508360cdc3108bb31aa636ac15b82b1039e022c7614da78c9e598482c8325187f1a343594bb99fca1f5c3e7825302ba1c142a18bb91fb216ccb4d8fb10f66117422f8fbd0f46106c6d64bb984423ef45bec45d08be206e61f8daf0876369a341c3ed07890fde82c8fb0873b106c2308da4815302a43278fe481533ed408283d308ba117c054839d1b6236a41ff8dc907ee1cac7de843d1b950fde1f683c6873b3d6c08283d308ba117c6d88bb91b52061c7de843b188102a67da8f15073a3c540208149020a0f4c16b83f7008a3454054805900e23f1c336847f0576206c46340a9835e0fb408282ad060202a21fbc10505ae05ac1f682ad04b2092c22f8ec303ae0bfc1fb439d82d63ed408283d307da0ab412c824b08be0e740998ec303ae0bfc16b83f7836e2df21cecfd11f6a04141e987e10f9e117c7f286ed0dbe36fa197d67f065e1a0c7878fc11e2a3f541ce8feb07760ed47ad8fb91f7a0fdc2a7903521023ec27a0c04108ba11fc46388c1107a252c0bd86b308923d0281ac04108ba598482c83251fca1a34230847f118e230441e894b02f61acc7a0c4431bad0e761978f0f1fca0cbcb3f8f0f1faa1a0c78a8fc1073a5ad47ad8f411de23ef27a0c0410a9a559a1ced67f1faa153437a863520b23ec41ce90350e46256c47a85350b0e531c7e680bb0d3a3d041948fbca06b59fc7ea854d0c6a41647d8810508ba0d747de8d6d087a358a7b6c80710693d5622e8d69087a35821ced67f073a3d6c1d98fb91f7a18d482c8fb11faa15348404f41a8ea41647d8810506ba0c52787d043076e1a0cb3f83b11eaa3c3c83e8f6d211a447c83b4f0f9eaa410c1dc83b70d0659fc7878f2f214a433c4b190289e1f3d047878f73219e258c7b14f418f9e1f5c3d78f41206a3ca488fcef112c2444e4629488a06b04148679035204a1e7c16b8461068634a487fc2a1199540d60a586f50ab2) (q (ReplayFast.packedGroup 6 0x255445e8885118e046c75985f10bc617bc8ad847529c641ac03194eb1f3d018e37b883d0ca6119c48b81490e461c8413281e122760e8c1d085c30b32110c0ca89151232224c45388532c56018cae341ffa306194c23f88c312aa231c41e88bd110a119c08d8eb30be217bc1ac915b08ea538c835828b0dee38c48b694eb1f3e245c0a4872104ca07fc1d095db0b921c8aaedc5ed0be2178c2f785f31d1639bc0ce91d5020e211e48488469c63460c4618955118e20f43298e310f1a17c42f7847529c641ac2f694eb0bb63e7c0fd89169c63460c2f885ef08ea538c83586f7023606bc2f695070e390d668c1865308fe230c4aa88bd11ea046c0d786f50a6214d40a583591d0238c438e947b8e9e549a740c11b035e1f343ed83ed29b938c608d85ed0bde39fc0cb82710fd255fcac2435986b2460a5edc40128f50d66329847f0dea230c4aa8723024f1e84860411b86b244cc8be8693023643bc093916d17b6456c2c485471d0238c48c186f50a6a003c00284c511aa1202718cbdb22b6049c7184e818d2623e447d88d911861314001848097b7049c8b6917d023643bc2f885ef08ea538c83594eb1f3e01042aa81490902231c41e8175041643025a0c07129d1237e2ac854d2d063e7a093d17d023643bc5a087d50f9a17b42f785d70bb207ec0938f4d04423e7c3d780412cd651fc2408e3d22b6231c296883d02e9049e2f785ed0bb2175c8be811b21de193c1ac91330d2602c401e95db069a430208dc7d50f9a17b42f7811b11be049a5abc7d50f9a17b42f788df8f5e175a093c12722b6046c8c1917d06b244cc3ea87cd0bde45b43d685490c3716243ce8e80824f17bc2f8853f2a46189cb25411bacce19643888359226611ac5ed8b411d661f7c3e685ed0bc617ccb278eff11ba3e7ca96814b00660fb43b484ab0942451c37391170ac6158426b80612d82237c46b88271196021c2488115024e046c30d8b57002a1d7405c896b108d5b06255914706b244cc250911709ae45f4761968b1e995afe17496bb87863f8a409c813118538c68b6835922661624b5a854b0a8e38c47cf56b58bde38f2b59c3d320d55aae09084d716a55a8e067824d04aa17bc0b58209044a16242a58c6cad2f033cb4ac5ed049a09542f794729b4f1f547e3435986b2365c8ad498b8672262a6cbc5f10bde17cc26684cb004a18d42a24b5d9b4e231a1acc5ef0be60d64a6b8f4c86b3093412a80cf06b208a45ae4c7386f6365a5aed17d06b245b45ae8b410bde43043d1820d18e6149463c4b5da9220d665ae8f9f06b25a16b4687d50f9a0f0c3d7435997fe4104057917d0d2a033c2f685ef1fc619441a5803b06b25a14b4a85d92bb71e348be81fb2bb55a568be834b2d0a5a362f685ef0bad5a16860917d019e1f543e6824d04aa45b43d982290f4608346164bff8bde17cc06686a709a52d768be8bff16ba58f48774adf82422b7a5aec039029611b42a78b5d2a012ffe10390c097db2ffc5fe4be98bde17cc5f6852517d12b2e09084d715955a0ea75915a97ff13f45ff4c018f1a175a5edcc0116821f543e685ed0bde175c5ef8bdb0a4a456ca9187050f5d58f62f785f3099a132c00c86252abd300e27e8be2820f040c0838806980317b42f7916d292230048b690c10f4645f2600cc012c7a300ab40c5f10bde45d2b3fc1792ac35584391567b857e19025e2c5ef2cf62f3c5e2843d180159ee2f6967b180616fc5f8567b8b7658f62dc8bf4a9231f543e687b297f717bc2f994d709961ac42668f4d0d1a18b4820801f22fa53a419c911708d2193ca48950097f317b42f885f317d62fe427e8bfa96832d04b1e56418faa1f3446e87aeac7b42642f890c108c237ea5aed4fb02e92d065a087df0f9a2d7428e86ee97531f7c3e686ee96bb17b42f88e4717520fb40e88b5c9c6323748774b5d8bde17c47228e3104e62d748a38f9f0956160c8778e3b1c9616e42fe85590fde5902ac7c4cb226538c62f88b4496bb17c45a285f10be62d7427f8e3096bb17b42f88e46968317b42f885f32b1e58f42909147168239ac2808b5cac7b17c42f78e450bda17c4723958f0be217ccb1e84fd1c6158f608a8ba9228e028c77f963d1f3e00cc25584a521de445c0308087103a209c40488c70926184423f966b8ab2153c8c19667a8fe456ab1ed58f0fe617c4b1e96670b7238eab33c0cf02d617c48b6822118ba0784917563d9752028c12f824d027158a64168820ab1f17c47244bcd905a203a5d4c7df0f9a1ba42f88bfb17520dec5e6555382ba1512a83c74f0b0953ae2f885ef28d553763b69526a917052468a81af2a4d52062a68f44a8ff1c14a91547384461762a35c15d0a7d45d623a94e2a2cb3ce4a998f1ca2af31cc2dd8c6ca2a31e240fc8434a2771bf43ba83a2a23f0a3c1468300a197143c27b50b58bca171438c85ff176a1d6a857c40f07d14236a7583a2a10357e4342505982c25452821c2f329a540d6122958e9fd701a415c4f8f81623e3a7dac3471f693f66299800d09253f56a5086149f8f148c2db8fc69fa31dfc2d64fc78b5a162471e4fb5840e520414f4fb189561baa7b9c6a709a13d6e3228f1f2ba60a6a7a0c1af0b093c3e09080de83a702c406c41c783a6071c1304f018bae07c42f043ddac1e0f72761c0b10d26130a6e5c66700c212426e4cef1040e) (ReplayFast.packedGroup 6 0x4492733c5ed1c7d2fee30e86171fb12f7e01e85bd17bd12362549103039e01fc75785ed0bc617cc24684910ac6019425891251c6a2f642fc96090371236e01e86490a8e11fc4618955117a23d4199905f11b61d541d9908697bf13fc06b48db8e3a1e84858448b868e1a4c8c4861d068e12240098547007a018c324847f117a23d42c485350a62066400688c90162130445f880d1186255430b848b11b62f7c38e87a11db61924176868697bf192423f88c7104e1d545ef81af03a23b54176808a97bf1d542f685ef1c9e58e45ef48db8bda17bc03f81cf0e421d443aa8e4f17be588c0de84d7107e24142b4448b868e122400985470c3a00f4031864908fe22f447a956900c61d5424588171f6e0ecc7dd4817876e0ef48264013a9d6018c86c90fd21c6191c37a85491c0e2fec2c4846b1f1e236c40b88fb10b2004c29a4e078be217cc334866718db3ffca9990d29803081408e80fb01ad2fee34990f696a3163c2c694c895c317c42f9901d2a66448a54fc5f10bde554a53ed4eb22a912261a3848892a717b42f9832b0d0a220e08a86d50a411226244803d006200ec8748ef91fba166e32e964e891344b4a759155016211ac8bb80630fbe1f342f885ef22e212248a186e70db6394472485251c811226a7591550c8e17c42f784ab096243a477c854d12ea38ec71e8a7d091222f226fc5f10be619a43338487a02254cc888434780c6137c46e859b068e121c87444898a5a201c244911100c216462588ef8891317c42f995332022129c02f8ef8890f00f4031864928fe4554058846b0be217bc2f985911c7638f47178a7d08fe14ac29684b7117a201c42e80590912121a2c8c03d00c651fc8aa80b10fbe1f342f891710b22149436e86e91c9116463498649098a12e646496a8868f166c058947f0faa220c324803d12a6164423e88c7106212e406e83c31fae0d1c85b44b98bda17bc2e084b88b23033c2c849538a8e3f1a441d47f019e1f542f6824d04aa17bc87185891f8e393c2e3822918bd19ae01e80dd0bef20c4b66459ba8fe033c894912d21b2151c2c8c5ed049a09542f78e3d1c7e16f41148c5a89bf51fc067825f049a09542f78f991f1608947c9858909be31b42a38f7f2ca63b042558f8d0276048457044df9f163e64a3f8f930b121f547e385ed0bde12e62e38e4e853f192c01d829e8917162419944878cc253a488841e58cae220a0d9c5ef0be6535a093c5ef0be638ca08dc96b126903eeb148088816b5a2c2f6824d04aa17bc46e947280c702d4877806301f623747cf40fb816a43bc031811b035e17b42f896530b0a3bfc3b481b7213102d686080b51fc6195c021917d0692315a05ac063016a59ac25c40b580c603ec05a804100865aec7cf40fb8c9e45f205ac06328fe456c05a814b02aa3e7c1dd906a816b5ad423f88bd153e2d4488b806328fe456c2f685ef016a03ec2c5859322da44cc6008bfa81f7046c54f827100c617b42f881af0b0a1da484c947f22b63acc2f180fb0b12135c26f91470bfa12c44908eff0366206207dc11b04e223d4404806328fe456c2368eb30bc644cc5ff90410512041c07d85330c32124c09386fb00ce51f2093c0630be216ec3958e7c81f711b42958486816b11fc45e8a9f16a2445c08d80630bda17c40d785850ed24264460894b11922024463947f22b611b42f785f31cbe2a4c0cb8561016a3e7c0db8eff0962451c07d8807092202ac30b866b024e1334899412783ca046c138806328fe456c2368eb30bc61644093885312a645f43f987e90d5503ee031947f22b617cc2f88e5f0ac214ac08d8197152609c42368eb30bc60194245885d0d1a03ec42982431232166c349917c8b371ddc75985e32266166c5ff85f720821a6449b40fb8bde17cc07d40b580c651fc8ad85f30be2397c295811b032e2a4c23f88bd153e2d4488b827108da3acc2f185ef02d602d40328061091606e442e883f0d1a206407dc5932b1d02d60b5811b0be617c472f8197152611fc45e8a9f16a209c403185ed035e16143b4947f22b611b475985e3100e079407d81b9107e206405a80b32b8e44ca07dc5f30be2397c08d8271213211dc0318eb300fe5afc259832b09f603ec03687f71c0d335e034866d09212d4603185ed0be2046c0d785850ed2426412d87db0be654cc25484a5202a0fa477f914705ba06dc02f832b1f3e13fc1dd96b31b852a7e03185ed0be2046c0d785850ed24264a3f915b08da17bc2f98e7f1cf2398c54f852d0a56121c88b95330952405477f82dd19ae06dc18284b987863e7a243c5ef0be61224243880710ba02ac25c868d09a644ca0b6c6f52ac25212031c06321de2d5c8b6816d23061f7c3ea87cd0bda17cc255914722fa1eb4373879d1d0e399c27e8e8882e314fca9180210c5e53a20b6c46f2306046c2f885ef16a23e7c0b8855102da456ca7195230a7e41ac3139487003612ac25084af22fa0a2c2418f4d228e445c77f913308d2018405884d7101e23647614b51a30653ac8ad854916ae45b246fc5f10bde17cc5a8852516a5018e8c188df00c601040218f9f1fc63a041de9098ab8f2ffc8204e31835e51ea1acc2710fde56140ffcbb50ebd049e05a80650986187c00a4063823606bca3d918300c61bd4329847f1186255438e81270f1a5a348b6406383fe460c329847f1186))))) (q (q (q (ReplayFast.packedGroup 6 0x53ac2c791550dea16322c7c4670aa6262ca4795008b1b1a54144864508ce11f445e88c110ba252c33c86ae8a53001c03185290c9258f487b452980c6001c7d280131fd2365c8b08bff208a15942f785f309961a34b1e90f7007a14a445e847f0a9a163a294c2890a510e4e1ae83928acb17c42f986690cce1222294c46d10ba1bfc37a906f07764622245c05f17110cf634a885d024f1bfc37a9057077643f2009c0630012218440682e70c96001c009820529a63e92009c063002653ac00488631296219c462833d0076192c2f785f32c7a132c346967722e2458487b854708fd019e87b902d0d2a59da009c7df0f9a1ba4031800910c6252c433882f067a00ec32585ed0bde17cc26685d90bae132c05581fb0f1a1a3406a811502461484b39914a800f018c2f685ef0026001c01d833d0012219c41780672272176405881fb01b9019e031864b00760cf40048861101a0b9c36e8067024e1a12033c69301621592004c03b0c960cf4173829a800f019c2458031007a001c7f490f70b363c12003d4eb007a00c403187df0f9a1ba400480070a5212bc7634529805e187a004cfd721c6166c77a40078c8a00f40048003000e17c486c8e070d261b741a29677128e232442e84c50a5614a473d458b8cba2ef225bc5f10bde12da245c01300ce163436087111fd2237c89c80b129d645843ef87cd0dd2033c031825f049a122c2c584b1229604fcb44458b819e097c2f8824d0bde3c1409c82f3023e2bc4579852515dd122e2f685ef059a2394782811f09160224410882d0b160352472c7cd0fb60bf40e794dc91bf0d0486448db82aa0e8a3bbc4d719ad1b06033858d0d2f3fa42c7c3c323111636033801300c6163c34b8693016219142f685ef068a59dc4a7882f0b191a5e7e783c3227d163e03186450026019ca7583450b1e44a47e780530dba187c86c854d08fe23044a586130f3e42c230fc65d2abd17e6067825f0be209342f79125027e048c25b458f80c61914349858f10622544b3b458f816217b42f7858d81ba162e0fd85d88ac717b42f788c7118220c42b145658bda17bc4338863105e158e4a580dd0d6607ec3c685da8a5b19a402f82e1057112de5ad8b630a4a2d7a246c64b294d122e2f885f300c2017c244d11d2a6640621a3c73b126508963348667029f3ebca998fca80cf5a5c00940658446176a009c063068e004c7cc8f8b00ca3eac7cc8f7f019e093412a822500ce3eac7cc8f7f0aa65ad2033c2050aa6191c01e847f1186255445e880908d63a842f885e30bde16242c68f9308ea538c7b5828b0dee053c3a8875310ba1a5c25b8937121a12242b2856700ce1242244c5ed0be217cc73585bd18d108162f885f30cd2199c7b095331f09053e37b871d0f423dda032c06300ca3e4c2c484ab1f1a033c12f824d0bde17cc25084af1f0a3b0409d96aa80cb11bc058846b0be217bca718f6b2a4614fc145862f0c4e0514010964f29d212ac7608f851f1a00c426b80611016232c6e54013868e033c12f85ed049a17bc2f98489002653ac03284ab094212bc09d814f2282443477a84d702422d3c5aa85b916a5053e1a3848900260194255814f0a92453c067825f049a1284257912302763c340a9c4d70242237a0a7c3470912369c032410383a2549a032d4eb225244fc2a487d50f9a1eb489c879d1c85004e244834700c61f543e694eb0026119c324803d00ca040c894913f0a8e1bd423f88bd024e21743d691390f3a2a3a093c5f10be619a433390072a66440a081c03d00c6192423394eb0be2178c2f980b1029e3ac48b481030aa61df409388bd118e22fc404886b1192209c418880d098a130c102858d05e6054c8869533201e19a402f8dab057258ec34386850e761afc0ca875316a1054e333806109ba054c249414f807a151c7c788d508fd040e031864929d645a477a8553095211fc88688bd1192122c261406589120d1c009803d00c61924a7585ed0bc617bc2f9861d02063ac489491690162154c23f88bd118625540a78ef5039e12a4886848d00ca019c258914109ae38cc71a8bd90b1e16ec2fc881928ae20fc0df448da9d612a48868809225224f4245c4d7046712c48a0414fa9d6047c0a741538d0e022c3a88753200247520a7c553007a192423f88c71062035c10690b6824f192402d811706560bb417a8fd7077a423a081c61d0c2e12241a38013007a018c32485f10bc617cc2a3847f117a231c47a883109163abc89f848d1dd6040c19985310a6a003c006814f02a6049c3608233200e54ccb1b820509ca045c19582ed05ea3f3c1de908689cb239c2704205807a081408e80d6846722f4435803d05c236ac15c8c011e6a0424b0b41039d5e00f4324854708fe22fc40688bd10d6202430b85f10bc617cc3bb858b0206372c8819533200e017c1708dab057258ec343832b0d0a1cec35f81950ea6045c08e94c882073abc2a385e31cce1b042c58777007a19242a3847f118625544638831117a23d4404861d0b761c743a88753126624dc49088e502061394296856317f5040e119810317be180a296c8e5048617e4270448d868e122c89f8eaf0912004c01e80630c92151c23f88c312aa22f447a88090c3e187430b84670bc6236c3bb858b0952440c24686c117f614b42b08563020e399c2dd871d0ea624dc25882430bf2) (ReplayFast.packedGroup 6 0x8842ec4407a0b654cc7fa42058cd2199c4738611080e5a041028aef05ea2a3c5788af302962d4470381271c2a0ee411241278942049a5a8c14b0a9e40ba579c5f10be6403ca99910c95e32a3c20383bb0a512a3e334866711ce081457782f515c21d545478067044a00d44c58564951f1f343ed876d040a17b42f8816b2a5a1612102c4072d0219a433388e70c221864254910d151e08145788af316a22b843aa84af2ad2381a5a8c4072d02199c254910d151e08145798af10cd2239c30884af1c0e56cc578861107720894175829c95e7199c334854f0aa2381cb298ae0951f073c5474af1808212bc70344078cd2199c473866104b61f6c1f38af3040a2bc48018407007e00cc1128b531dcd101e334866711ce2bcc1028af12006096c3ed83e70cc2101c1128b5116a70be4a924b518cd2199c4738af3040a2bbc0db82f5080e08945a88af10faa1f3412a87db2a4e1db40938b850e560a8421990ad17ea2e5c2208bc2824f199ca3f910d0cd22bbc3ef825f0f9a09342a78e0709565a2c8838f3902761594373812695e319a430886610be217bc2f9953329d212a47fa8ecb094200840a481b71c0e34542a7853f201d101e57982050cd2199c47386110cc217c42f982eb053a219c41284072a6612a476581b715e1101e334866711ce0bac308829d10c22034432889d10ce20945798b51040a096c3ed83e716a62bbc0db95270e9e1a2c2038391011d2d4e33486672006198403782ca96a3096c3ed83e70cce19a4330952d0952400c053952495e7096c3ed83e70cd2199c47386110cc205ac2c4822505d62a3c0d781cf15de00d414e8867104a2bc4801808b00b20c241644af1a9d201640454aef8be217cc77395331d952a3e334866711ce05ac2c4822505d6549c3a785651316010c01a8e07094212bc773498b8cce184414e886710c22314406868b0db6262c70384a10956441a4c5c61108f924ae3b6858491cf17c42f990832a663fe2472c2ed2d21237e2f885f322c9220e17d952490b721ac40e485985aa0bb476542258be217cc112481781820c7a3cdc76902051c7641388d28d832374294459b85ce018a294c5291f49163632582e71db914a60038f130bde17cc36080671eba0a1438e85291f56163403182050c9611ac42c88c50b363e34255892b1efd166e38e82051f561634235893112961b6c355879d16ae3e62294c06300ce3d74325859b0cb214a47bf47938bde17cc06184d28e3b1a4c34a8f8b17fe3d9a2cdc0671eba001c78980630b36465c7bf46c1a9ae3e2a2cdc64b0a53010c23e88c710d20b9cb5340678b12018c29480671f4a5a2c7bf864928fe3e4c10285ef0be6535c7c5869308da196c1dc83bf1eee3dac7b7828b0dfe05545c8885b10b2106c44788c51ece0e844ba94db07a63b0417c8f608b1f57fc342406796ae019a2c6c5f10bde1bd437b8f9322ea3daa2c4c0670a52158e11085ed0bde1762294c067000e5a1478944df839e549a19ec2890c8a3bb2033c7d50f9a1ecc033833d0786137c8c491770f46433226fc4df0f3a1e8486444dfa2e21e7c85e433d80ce001c03187df0faa1f3412a86e909be14a419e8f4722e20d3c36e90bd207610d47158df508c2106c40b45298bde3a646398e20867b14a436e8f53036653ac19e44df8fbe1f3437480630fb60f0c1de876d09be1b748c4909f0eaa35441c38e2c89bf137c294c5ed0bde540a26fd17122ee424c36e87551d3d0cf689c858922c1019e7cc8fa500c61f7c3ea87cd0bda17bc3d986e90dba540a009c1550dfe2e42003c00700c614a4009806717fe3d9c322963d1efe00f42b1406780c614a4009800717fe3d9c7cc80672c7a3dfa093c6db024212da033c6950672191401e94930f463dda009c5290026001c033806317fe3ecc0938fdd067a58f47e2433d8d2a0ce4057864508ce00f42c78fef29d63f5c2a39501117a231c46088f51062252c1dd80dd0d663edc2e18332824f2ffc7d9963d0b1a3f12033c0630a52001cb1e806729d62ffc19e812709be163481b44df97fe1bd41e1858d2091049ea75812721c50cf6a75864517fe17b42f785f309be40b470390e3051202bc19c869508da0cf47ea8829128e437425885d70bb23b843c681fb00621ab444180d489bf2ffc2c684df0e9e549c0e890230eaa166a2c6c03d0c8a158e23e8695067202bc01e856289bf19142cd94eb206e119c2a695011186255438e879f204d019eb1e80630c8a2ffc2c68067207640b423394eb206e151ca8088c312aa1b0437a84de8d832ffc2cdc3c32091137e3ce871c80cf0ce4144963d00c619145ff94eb09be1e4c2cd90e308da0cf44a380668b37018cb1e94eb09be1e4c32286c10b360f0c8b486ff076e41d23c9c0630cd2199c1e18ae08b3700f4233869506720a24498885d293e20b445e96710b96540226fc695051219142cd84670b1e137c8aa854d0dea5384a80459b8d2a0ce4144864521c6381c2cd90e88b1b58f4031864517fe53ac1e1858d205a438c70390e921fa0a2419c86950b3711b43ce86f5293d16365ff84b50b1a41243aa83bd204516362cd86c10d2a0ce4057803d0c8a17b42f185ef0be6524c2c6847d0f361e4c39a88bd118e2304a3a8831129636c418a96712066185435784570b86172407e86d71cde5704aeb46c1878645da2cdc339007a)) (q (ReplayFast.packedGroup 6 0x5ac2f685f10bde239c49585592a360b2480e492b8bda17c42f78fff21c60b2617b853f2a46008431782c891cf05ac12d85f10fb617bc4958fff11ce438a495c16b04b617c43ed85ef0ab2546c80e88e788ea538ca91814f07ce18bc5a948df8a8a054c02e825b0fb651fc8718fd7201e192402083bf080e15a603782f90409101e847816b1dea54b4203454582a601742a785511f8a3ffc87e8225077e1226244864521ed1226770803302d654b483f8407aa4e0bd40db874f2a25089612d87db00de0be41df820587722fea0a9c1530c4e548c32c8b570911054eb27805d0be217bc5de8205232e054cb25853e82a7054c77a8551016a3c320a9c16b231a58f412f824d044a3c647e78fd7095604ec0a98fd2844b192c176822521b6207c4308b62844b0bb43258127035e0a74430880d28f61a1a102c407091212ac112854b1fae3bd48a082ed006a01842a2808b035e06dc102908e8a8b20744048dcb09ae58f48944225891212ac09385ed0bde3f748aa8ef92286192c176803500c2089440e8827101225146e584930d0a149427e8e4e844b3be403082250ad2022a244c48922ee15448aa44898aae152c8b444078be217bc2f9947f0a7e548c012863509a612ac24485571fde3c3489f8407229d12267ee8ef9228644b4203c2ed09ae5a446e5839991a2219a032c5ed049a09542f7968b00c908968498ef902eb00ccb5c414f8f9a17b42f887db2a5a24aa02ec489029e0174324854500ae190caaf405d8912053c033840700ba05d41128b890a890896033900302d62bbc3e685ed0be21f6c2f784ab220e2ea411288e72a5a06dc2c28bf90eda51fc579852517da2fa2112c3bf15c2154457995230c5e2fd20bac489029e162c2a28467080e2bbc3be88bf101a049c2f685f102ea16143a782f32a1105d6244814f00ce08941cc405d8912053c033816b080e2bbc0b88af308da0174570817516a2015c46f4b518912053c033805d15c2196c0ba817115e611b42038aef02d6557c46fc5450efa22fc40688df2a4e0efca9648df880e2bbc093874f0ed2542417a88e682eb05c4579854f16a101760b88af30912053c033855102e22bcc2038aef05e601720b8c5f10bde05c202ec47111be12240a78067044a101c5778033170a178c2368b5b0e9e1d44a9381af094215143be88bd118e23d441e88270a6614d40ba81e100b92d6e2038aef024e1a1c4a188c50efa2d462508544829f17c42f9814e8913101c577812709122a7e01a864b20860cfc4a28869091912262f885f30911262e34686930f26401a2a2c5f10be631b2112c14b02921514579870d044915a60d78204880f12a420384b1220d101e2549003080e1f7c3e684fb0dde1b8c85685691f960be41df88e705e240122b4c4a9215a1b8c093864b05ce0cec7d682988acb049c2b245458be217bc0a2814b0a8a2bca203c4070c622b8446f84a90ad1237e2f885ef0dea1bdc57994e3044915a65a88fcb050a400c0378ae10c8e101c31986310c5e18b4093898b0ad2001c29482e711be011c54f879315e6440c236885d0d3a40c4060802d02b62d6c112456996a23f2c01f85689317217c32382e7053a010c4c54b51a0062b8432384070c46049c03382f9009203dc5ef88e70762089437b8149095e42b48698467008215645a888bd08fd2d46145888510ba0e8c20d903117fe2d448814bdf80ce05ac570864707da1d541e4968115e611b437a85510e42256c4ae894b17bd2fee1f382c297bf049c8568bdf20620cf488e4bdf864a2ffc881911d0d2653b2203cb412006101c7e582f92b2d101e5a08407131712bc86944079316089420388e705d6192c8a2498b9682400c037825b0fb60e544c583e705952d6e1458bff220611ac856833b0532217c42e8b518d2644724c5cb41200625e617d95968ad3049c25891070acb192c173858d2ba60a72203cb4116a108962f885f3080d0176047808b04ce017402d88470ad108162f685f10ed21612093c6670cd217b42f8820512f2381c2578aef024e019c294822503a20bb401a85850aca1d3c4c541278cce19a40938ae10cc225e470384a1200608145c286650cc6184430c85f10bc617bc0198bdf044a2d8c42f886710ca221447a883b12aa2d6c5fd8af32d6e14fa5fdc14b0aa214cc0bc85350e421c8c0cb87530ee656fa5fac2f70bda17c42f7853f00420b26164840b081a16125efc9790b16381a093c9791c0e199c33482050c221da4a3f96532a4e2bcc57781af029600cc0938179107221945b183bf04492d8e176829c824f25e47039653024d25e6333866916c625e45c4c5590a9e2b84a3f8af292f32d8c3338669040a18442f885f312f22b843b48b892a66522c1da8ff497132d8c30882050cce19a44bc8ae10ed2522c1da905a96b70f441ef905b02920e824bccb6300822d6c11286670cd2081433286630c22186433095690ea619f45c4900329d212a4252897900b22bbc094832a9713010423f88c312aa1c8cab48b850be2178c2f99533171224d44498bc30762416a5e1c04108fe22f44428149074258ac68a4b898be617c4a99879121592e162f885f31d5a54cc7534b5b8c2218645ad4b638cce19a410286110c32019c294822529d61e6c0218af315c215345add56908fe19f4ada4b51a0060bec0378dac95e323044a586aa951f) (ReplayFast.packedGroup 6 0x3efc78c9653040e3b1c255813b15be3f4a119c2eb05ea3f14b298ec680131924119828500120e6c175832b1f7e3c640038039040e054cabc432b8c92019c0a98041029611fc45e88c7110a20f419583b920a20e74791439b80120fb414282330c920b2412d87db073e019c0a9804102960e6c23f88c7107a15a476d839d1d790e7e142823300ba19241cf80071e325a747a9439f8c92054c020814b08fe231c41e8869053a0e7a1cdc03700ba19240a9839b2d710cae0a586ff1a2a0fd41d04009850a0cac3cd85290296054c00482330082192423f88c7107a0b9c1df839e87ef3b6c7da8ebc873f3c641ce8fbe86570a1411986491e4e001c01c8153029611fc463883d073d002611986490656010c1fb8f27000e054c23f88c710d200221fbc32b008619243cd852902a65ab2195c23306563c641df8f2686570a1432480070072054c0a5847f118e20f4195839fa0f60e76103817a865701740938649000e00e40a9847f117e203434386850fda231c41388bd11ea2024142814b0e22178c1df8ea307963b1c0308dcb21b6124c19586bd036206d42b0962701fe259c4b888531266165437d8534850b08cc324947f1e8a001c01c815308fe231c4348285211e00241df8fd6860b24144b34285800e00e4324815308fe231c434883d060a0bac142430580720a74142cfd7077242dc8328207297908ce02e947f050a0c140a98041073e192423f88bf101a0bc41ce8efb04663bd21cfc05d050a0c14020864902a611fc45f880d28fe049c847839d1dea0efc2588fd70b1a45021cec64908fe22fc40688c7104e22f4404812700c20bcc7c3895322810c1632480670a5253ac3cd91611fae423c02182eb2d3d0a16182828500ba19241ce82cd073e054c020847f118e21a414e8fe8873f19242f685f10a523fa4021829d2212219c3a788250b0a06bc0e790db1e090e76182828500ba19242f885ef073e14a43cd83bb1fd2427c837804305d6330c37f8155053a44241f9839c873f0c14142864902a6010423f88c710d23fa4173829c860b0a1432480670cb6054c020814b08fe22f44638885107a0ee40bc81af060a536c83790c907ee4112182c067008219240a9847f117e203409385ed0be20b34a838686850b0a143cd852902961e6c29480410c92054c23f88c7107a1da42f685f11e8205e2142c28505e2081616682c904b61f6c17982e71daa3eec0378204850b1924093828500ce054cb49428580ba0a14324830f0c920c1401b8ec7096211e47e988bf101a3c7a182c649024e11fc46388bf104e20343438f1f0e9e3f4ca9384b1035e436c763428580ba054c2a38529050a17b42f7803700863b1c7ee84df04421512142c5470c9211a40938305073e2024203885d050a0a2c1dd8fb6880f192409385270dfe124c03083bb1da23edc26f874f22110e7e2f685ef10be0a745478fdc860b192434686930f265a7c7e742c980ba11a4093839f000e019c2948f1d1f5e53ac142864b201e0c14203879b1ff20bac1dd8ff50dfe12247ff82c9053a406442f898b10b912261cf8529000e3c74a75900f060a5a2c203d01d0a922d5c8084305873e14a40038f1d060a4074a75900f0faa1f342f781b316ae401c80890190f5a186a182c39f0a52019c7d7864b0f363fe417583051ffe0b24b564305873e019c7d785290f363fe417587df0f9a12acb29900b0dce406418286db19b10e7e0a9839f09123ffc3248d15080e403c29586ff1fea134c80e815300ba12247ff82c90c9211fc45f880d035e549c3a787692cb23fe417583b91f5d14ae269901d02a612247ff82c90c9211fc463883d117a23d4203900f073e17b42f785351a2a05ec0d781fb0a56549c80885458e56176a295c1530bda16f471f44d382a612247ff82c90c9211fc4618955080e403c1cf86f5097b345471887208913101c807839f02a60174244965309563b2c80580332c7a401c25e8645203112f60308469024e17c42f785f309ae2a4c72f8e611b9614ac46988cb002a12f44974489880e403c0a9805d08d2049c2f9901d0c8e1bd4255900b2c7a401c26b8a93095e3b2c2448dcb0d1a3132244c03300ba0184203900f0dea191c1cf815308d2049c2f785f31526372c73088d31196005449780ab097a134c803440782a605ac02e825b0be21f6c2f785f308ea148ca7183eb080e3ffc25584af201651fca91853f029e18d401283ed09a6401c26b8e5f1b861d040ce95730acd101e2f8839f02a617b432482c928fe548c80e86f32ad234543a78f40873f17c42f7814b0292403c8ba8ff48593010402180671f5d054e1cf82c9007e192c0a9805d0bda17c42a284071dc20bb45b18867091220943b48f4121b5101ea3f803f0c9617b42f8854f1dea101c1768b630ed2219c2c28825295915161cf947f059200fc32585450a9e0f2c84782eb123d15161cf82c9007e192c0a983cb20fe0bac14e8861101a049c258868521ba1b6c87b43cb8bda17c43b481d50b090e7e164803f052a054c0b5805d024e17c42f785f311be3ffc87e855121c611d4a71853f2a46415c0a280250c5e1bcc31a84d321b2151477083cb11060f44173839e91bf0b2414a815302d617c42f785592a3611d4a7183cc8a8b192c142846900c22d8c42f8809100e217425d8dca8593054c2a288df05923f142ac8fee8593))) (q (q (ReplayFast.packedGroup 6 0x34c41bf8e0088431f4c3e5865b0f5e108436e86e106862fa2370c4210dba271c1a2832d199e0b6c17986e1266246d4912931d00922f2e06094948dc32fec5e5922b0dc246ea4e3c6dd1a611b863e987df0f9631b2210c7d30f96196c3d7862508421b841a0832917be0e0c16d82f3076238c44e3922906424c7a4e3c3290fa61f7c3e58bfb1796271c63691c097bf2f7c6848dab876238c2684c7d31b5607bc7334bdf97be338c2208cb897bf0e1c665844119611b861de865b0cba190c31193d3278e4f8495180410ab211fc45e88bf10d622144068d090dc24ccc3348dad06e21a12370c65d278e0ef495180410c86196c9f0855908fe230c4aa88bd110a431c86186b7055a381c5ef93750dee052471b44218fa61f2c32d87af08421b845f4ce0717d91b863e987cb0cb61ebc2108e7b05b60ef432e867f0dc24cf493383b126464ce402085590dee5312370c7d30f96196c3d78e7b071e0e3433f86e105e60fb45fd8e0717be2fa457f8d270a3615ec2c18d231a3e2e4c0cb95ba9cf71f4c6488e65190a31cc733c3b1086531ce6488e65190a07bc6394e65887a321a210c3bd0cb61974321862327a64f1c9f092a30082156423f88bd110a3424646865d278e188c32d93e1077a4a8c02086430ab211fc45e88851a1221ac31286e108424ccc6d6837d0da614445724421877a4a8c32d93e10cba4f1c86390c30c861adc1568bfb1c0e4d3c5ef8c8526ea108437b8559008253143a8960f1785398638c84131a9938dea6283a307421c8c3a9873b17861dd4b074e33991a369e16d82f31b4e4b9a718c7d3086607bc710837f1c56112c6294e2199c6111c6634e158dee05241d14e078c4a0ec45fa4d09877a4a8c3e987df0f960b6c1798d09266537d6840847c9b932fb41da8bf49b87370c1a183412445370e910834525f936b6296852b23c201a425393cc97f718943118bfa9b570e1c665844b181d04de911925d026e081c6034137990e550c21e81372ad632126d3c6232b2e46c26cbc279027134268f0806f169e36b41e89375198705241024c739922301c2248c8698df0e2c6924c6d969e04cc205952e989b24cc4b3875a9883017c45e88c7117e21ac413880d202d3006afc8b5a97f70b1c5fcc01f063d2fd63e984310866032418f43df87be2d3a5f4cbe90dba2fb66a78d13087a34925f4d38d26c6106c68986dd071a34249c64bdf8c4e188c1ef8dad00420eba5e5cbcb06860ca49b14bcba7a60cb49a5421b851e086a009c46d002505b62a8816c978b194479d4bbda8fe4162297c46b0a5d01b6138806c9753191c8044b898fce42d25c2c64d1b912d8e0188f0e8c2b191430a4b5b8c8a410a5acc2e72cbd2d5e27f961296a719248844b518fd258425a7d64928792bbe3278478891309ac24443f58cae0fd256fc03b1f292b3601f829c953f1924abd4a938c8a3c7a4f5c64f28f1278622d901293170cdcb34496d8b8253f22ffc5e50bfd186e19c861a8ad306a42b4448d806a12324a9d68b16ad24ae1708daa923f068c857491b8d9a432a213c443084d241613d961c91f309ecaf648e784d6572246fc4672a011df6233877c91a70a244b648bb8fee22ea2c4c16b0b11220e2f7946085930b2480a47ad848a094409f479b8f360db41b989e08f3727ac1b58a0c8df719244ba46c18dba323230dc0af0d2a0c522fcc59d09a10f6e39d83da8b2b009400d8135043e03ba2c6c1f10b6101d603a82608ad30af41f4456184f2043413045458aa6156496a452b8cd20ae2293c3b3044d0b4608282d505a24252269c5f3021e098225bc26f0375124e14784710cea5332244c5bd2b09101e48d88f887ef1b3c32043f580863fc2190c0c106410e7e13b95b10142039c070819f03ad0e7613495ca87375204799432b8fde589a142c4d71c6d089689f8bff2091081637b83a080cb1fbc13895e523a90026004822521ee002411282051f8a019486e812709622a7c7704065801208141128fc500ca01742f785f30656001c79982851d72535c86c432b801208141128fc500ba019401f8285867e3d6a112c20500ca01743ef87cd0bda17cc11280610d82054c01984ab0656191437382851e3e1b6c4a18e651d06209427f8088850b12ac093828486571b0425582250cb2594c102806528fe452c0a9805d04be09348cb813b0656135cb1e87df0f9a17b479f912902422d6427e86ef0bf10cae09385ed0be6372c7318b4f10120484281893b1e32192c3424285953e3f4a112c6c128fe594c77a86592abe014475e80b52c7a3be4b518eea840b51fc12f85ed049a17cc033816b02a60814b2983bf095654b45d48225050a3bd477781410dc612dc73284ff1d050a1603381b7211e422c12f824d02821b8c09484b6844b097c1268bf302822f2c1c88acc840b019c0a98065001251fc164805d21c6052c1128ee100660efc83f81b72d72208c41c817880cb0024164820500ce054c032822505e63b82032c3c300ce1f5412d85ed0be2093412a87db2ca60efc1dc952d07ce10cc2c2872b00ca089c14282f51db63be45e2820b07ea3102142c5ed0bde41ec849820b0467455c6374205801208cc14285290f360812142c00902a60a14173968b1f890a16142864b05da00fca3f832b2ca6438c8548f3302963ed2195cef502960fda142c24d04aa05ac111825f1f8a) (ReplayFast.packedGroup 6 0x3ace02191489d63037c5e58d24906720cc0954da58cda3faa637c269089225ea636c03b2066599414d423198da271a0e0c7d30f9636920dec1c1046206f25efc1df2a89084611b8210931326245ef8c8d18de2c1a754c7f1032a3aa2757c7f11d513a06740838707120dc45884eada8b64ec436e93ae9d5309bca824ea79c020db46c14bf9818603c24c4cbf913120e1c1c48aea98e70e1c1b88d6898db31b46394ea380f60b1a750d4df011d1aa63548cd29c431fc41378e208b1f19a42c74e998e762e22743ce2306da3662740cea916760db458d4bf997f2262457a4e7ba8521b74a15434384fa0d0a733ce7b1ccd39f6957854525b939ee37186df25b5399e96486dd258d3996a5086ac9cc31cec0ca94c89c6f1fbc13886029a13146c6844e3390e22344a5c4e319c661b7c7184e33a62e1b8c9864e318dba4c2a710d62b2c8a118a703c3f3171d342614086250c4634226e4c26f1955370e0af82609b5b55fc3014dab8cd21a126d3c275195534e612b81389a13050408786d299c35564a6188ba99571fdcaab88ba8f83544404443438da6043c09bc5110281037e06f837d06f62bfa06fcce907222be2025c04b026e037c1968343068a189491c88172699037e025813701be1f0497d80df190a4bca3e0c7cb0fa61f6432d87af0eda1f046928d4f1a9a32ac230879f277132ae9d283fd054e3232642c4611a311f0615387c081bf037c32d92fb06863214692865b25f632ac3978d4e99571f4c3c6844917da30a40f783b50865324641781d2990b037c32d92fb06860e0e68c837b19d5037e3e987cb0f5e0e0c642834301be353c3cf931881bf0e0c64293190f3e037a643c73b0ebd037e1a187d30f961ebc694837b19ed036e06f800301b532161c192fa969f00dc5a74c8183f216d2639ce0106fe333a5fdd4e129112fe61c28381198d2fd627f8d3897bf2f7c57f838d15c92f7e1c78391190d2d3eb68808890b72ed43014383854e197431283bd138e0d141a1832d24724f7c9e292a1269a0c841d8841926e6032e37b814901960e8a194c1ef086504de02593dd10b60e0c98b82a70c4a0ca49db8461026e349242dc65b262d0e0e0258383054e4c5a194c3410652494c40b936487071f4c3e587af00964f7431289c706520e0c42d8dc287070ca41a0862517be494c9b283831b560c824e3c7c1191a34941b98cf28f8304dc1c6837b190104de643837719d1032e889888c8097189402580cb0f820d0c19689c70cb604da4e3c0cb00961f0419683430c4a04dc15387d90f961db419683430dba271c1788cc719c20fcc1ff875519562e1c9a881a317f60fa24e3c32d06861b749a28bfb264e0b6c66747c18dba34944e3865b17f24bc43e08309060201bc3118bf505951f0632d87cb1a4a2fe497887d30fbe323416d87c125c22d3c5fac6250e5e2fb41d28bf497f3196c1788c8d06121cb46a683ff173602845e5cb0706f233ca4e3c6dd0f9634943e986b70fb21ebc3b68d4f1a9a271c2308bed0f3e112497b8c29054e39d46468bfb05b64cb24e3c6dd138e323415392ff0eaa4bc24e3c7eb08aa1b7417882f3071641e49d491d3160e1d443c780a312662e6c459826f12f5032e31280cb1796032c3e5804b0fb21db45fc92fd25ea4c6c2308755138e38a25fcc2a717f20ca43e987cb0f5e31b471082f1190a2fec9a34c6d870e0dc41c18c9697f31f643e5876d27c24e9c3aa89c71c520db46cf49c7870e0dc46ba40cb8096032c97e92f505e211846438d2506121b8c63640cb854e1f643e5865b0eda1f4c3d7865d0196271c5fc8c85190e3234639837b08c20e4499593ad0dc212c48eb4c8585b60bc49954c73990e323423086e327612fe632d87d90f961db406587d30f5e18a45fd843503ee07cc63982f105e6475c02495e2938f2fb44e3867f071a349a4e3cc87192210f464240cba7c24e9c3aa82f1191d012e31280cb138e0d0c196804b026f370c40b92ea80970a9c02540cb8c4a032c09b8bcb8cb62f2c97e41378196012c31282a725fa370c32f832925da04dc19040cb80962fe40654c6d89624c32603c0c101e12fe615392fd0c4a1cbc1da8bf505f734d4685843d1a31032e02582a70cbe032c181931b0fa61f2c3d78c6d0dc612b498640d59eda05ea065c2a70cbe1f4c3e587af26360bec8d88d09261a4bf431286230812301c20c8bf50766497401980cb260e04dc911811f040e02c406a882928ea53fc1658bf925d904de3e98051026d34263718c6d9a9e398469f4c078fa61f2c3d7865f25fa2fb437184ab26191086255865e87bf09141288138826f205c21a8e7503ee03d2025c42100961b7466782db05e604dc1a1832d25c62fec97541378c4a04dc1ef86250e5e37221efc7d30fbe1f2c3d78d4f17da1e7c97491b307be2fd209bc62325c6565c8d6404b8842369c02586e3026e38ca025c42125fa18940258bcb9b860ca442dc81725d91b8601b805f0a5a216c044413788424bf419492ed0c4a205c6e1404b8fa61f2c6d2804a81971f4c27480cb099d012e21092fd0fa632446398e65190a10cc1da842125fa31cc3e98c911cca321421a8433261a197c1d986e1236204dc0258bca8dc3324497e8c730fa6399464284350dc2488c603811f15c9301e91192fd24ba081c6038be984f2088a370c625102d108621086e3199e)) (q (ReplayFast.packedGroup 6 0x10dc68081950e7638841ed89e12c8e24cc15a81db0ee22e4438b875a886f04243e986b70fb210241d48fff07ca063c12782ad13c20da40ef830b086e3442560ca01176a10243cd41a987ce0f940d482c6945707bc85b4a2994522e2439d8cfb1eda30622cbc3830b2e52ec0324a299a3a3db46114a0d8d921f4c1d281f7a16e10c40fb831e8b2f09c43e98d251a9e34fc1ff8f6d16a22e246148bed0e7641ec681459384ae0502271ca07140a54e2211c257027d02e65148a2b0c81019658081e9084602e4582827107020b341c1804b0d6e3bac3668ced01fe13fc57c892111c2138c0328d051b4a404c1bc8cfa80cb108c582827107063bac3668ced09fe2be449087ef0d6e2d5c25a80ff0bca012c3e987d9176a165c1ff8ce9141e116ca9c8fff031e093c0d688191a3e019429185931a41165e3ec8bb508462c1413883831dd61b3467684ff15f2249444987ef00961f4c2cb837914063ed467b95391ffe0ea4394818f079205ac6d645978fb22ed41388af9124a25ac3e98a0f2a723ffc1d481ad1a3e019419585232039108e7d58ac083d32c2469340b996022c143f7827107da17941c082cd0706012c35b8eeb0d9a33b407f84ff16ae2be449289211082224c4b588e109c643246d2845b06f228345078cfb2a72065439d96250ec20f6c64390cb03762064499965d029202e42118597119607a26d2c27115f224943f78a0314023394a9c88990ec23692865cd1d215e33ea864c4090701430660e8379182d404e3f79012a16f1b243e98433086a0a4c1d6831f004e54e285ac3a507cd42c669f8d03215f06543dc50ad84fa1f843e987df0f9654841658073034256a413081d7019e07640b5820ea15318dc36950998516004a849c271171142060b78afea0f707bc83cc3a5086541d60528306976b0a3c14983e48ebb2ed43ae4211842206ea835c5d50f6523fe8ea855d11fe241a82fd6470eea110c82dc9770f4d41664898938a0a31f843ef821703160264130504986f6305a822c03529661232821ccef06f634721fbc6d107ed41063f387190eb540de3f087df02ae06323b0c96b0ec21c44b135031877e1eba817c411060d409e026818ca03b1c4438750198fa61f2c3d74d218b6a348280bc7cb0fb2104c393876ca02b283450786409a0b51b46825013913257dcb125011944a289c3204a179436287c3204a15942a285c320500f843203d27ffc3a907cd1d863a0819d0fa61f6448488930ec13e7e1d495a49f1709c457c8f8b12491ee6138816f2afe2e022ccc77903ce16623b0c5672c16148c1ca870e8ebb1d843dc875c9333266c4cc864099eb1ce43af4c8b9ffe322a584cb0906f233d2582cf9f16093f8e7f1836f1ae1402e21e87750e321e9a804c52f06d1401e2e38c1e8097012ca5d8fd4a00b031418f50038b6a093c2b9500184e206542fe437f9ad20dfc64c4dc987fe3722647cc8f1a4e0dcc67a4fff99e20dcc6914ff98892309a7fac7731eed3fae644837319d53f567ea8feb16023fc61b68b129fd73f545974b5184e22e2438c87bd16a13f8e59c836d16313f66561836d158d3f5668d8fc7870a0dbc6b44fbfabfe329a7dacce907fe372421e844919ce305c0f78433072a0e947a28ce49f5f10247ca4fad8ba6564a68dcd1906f233aa676cd1b06f233b2694ccf706f234a27d5cb8d06f22e4a7cfcd2306f233c257fd6a10eb52be63f7860295cb146437545fdaafe17f21c0c38115ca2be41bf836b16212be657f837315f12b961c08ae515ce0db457543819f3e0e041c5837519d13e7eab1838506de325a7cac3a529193e4e0d683ea9f1f06742b34f8b832a21044b581bf05e6321a7c3d5b92c4938ce03f830297eb2fd4583471d80c2597438e80889b4b38cc6d24f7788b21d04b0796349b8706ac09541f383e6370c2194f6d8b9211246704f6b88120f3a7b3c40906013d861d295169eb708dc9174f4d874a545c12783ea9e8b06541ed4f3f8ad616d279dc26b087e551a0fac5b30b5a07d4a8a4f398fde226613888989e3f1fcc2fd4ec38b9e16ca683c4491a0d0d0e2ec87b0864f2e4c5c6837b1735012e315804b04623ac40528343064e0cfc19d86250c461b4c2888ec302793c760308b8f8f82329a3fac73b07f21d7a1a1ceb10462189431180a50fea2e3c1a18b9a971f18ac7588231014a012c14a8309082618ac7588231014a34243fa8d4704e2012c14a8303055a0c246a684091a0658ac44b8d3f125207042ff85c51a9d1fd6315804b052a3ac411880a50612104c3158eb10462029402587f51e3e0a541848d09171e10445cc4b8f814a0c2413a840907da10440e08b9d171e2e5c74c8b9e8feb3c7c1bd862b00963ac411880a51a123c7479c8cf1052a029418487f507da56ec204819519c93c7e31582311d62012c14a8f1f014a0c242088b929e47043c288956c9e3f3ac411880a51e3a3ce478f8f229e731b7c37192089e4708c475880a51a12348a78fc62b04623ac40258295014a0c2420483ed0fe656ec0ca8cfa9e3b18ac02582951d6208c405283090606045416686430c4600d414d8867104a022402c840905953c3e0b182609dff07e40f985429ddf00d4246806129653bb60df94410eb53bae67983791a493b9e0d683e89da3010c14e4ecb867e0c9c9a74ec3902e4d3a75cc7d30f961eca758ce811d61) (q (ReplayFast.packedGroup 6 0x138e58f8b0d1d322c52212cb19070a3f8a186c38507e62c32117c6c90d961b34032804b0fa61adc3ec845b06de0db44d28fe3167e268c59886410bca1fbc0848f9f16421cec1178adb109e1bac59484fb11ce2494490890911c224cc2708773096a2cdc0fc85b50a4614e47c78b34845f1cec3668b3102121fbc2f286cb0d92268c4d2864108b61f4c35b84e314562ca418687750f8a24e444088a106d2109421483d3045e3a6459942a58fb209f405080b9014209f420886cb0f360c2418382a50596007c0d081d713c60434ad449e38fc21f7c09782611167085407a479b814255b408682cb205d1a0e3cd88b30d06278a50bc2452bdd28261d29517140f093c1f34a0583be376a4f1c06506da38024f0c04d01ea273e012818c93630fe421b496783ee1902459c79b0d06360a211c24708451e6ea5d879a8b2f0ffc2cb479b80ca1e6c459484f8b9258cc4b388a5068a213c79d48b39fb20dbc1c28ba28f371e6c4594999941220fa4b3c44b2c6622dea2e87a8916722cc032836f06da2cba459c0650ec222cc5888b1f088e22dc58c8ae51d0122de1ff8b51162922ce45b80648f3701943cd88b3116f0e146b448b396261e6e025806506da0dbc4d18e81134a54e43b8c72920311d863b08b1d070a35d23b0c36f06da2cf22fec5c70bf904de08780a5026d1c3e2de81e129051bf61398e988d0731cc032463dad421d7a271c44106522ca221bc7e704ca05bc38c81da88170994ad643db865a4baa194c3ad065107fe57c873903fd0d0e1c289b083d30f6c44b88911252210c4b385ff0376155c3ad4065875252ec03281e9202e0d0a1c1c07f03710d0e1d486cb0d92012c4cc901483d30ea4a5d83808173068c20795a503ae0edc18440658172160403240b9870602e46a48d41191e07a402586c90d9640445138a2500ca0d0c56b8c2a8687349c3fb827501421f642e38b811246212c5818411143102e603283830dfa012c05c8a1b143e2c146918c8b04fa02842088343143a309a1a1c7d90d921b2c50b8b031a020fcc39d84110fe21b3469b85eb19e2116c3e986b704d20ac46a5872903ee344421d81df08c622d445b88b30ec227844998d43031e1de40eb8d4506120edc38740b980ca0e0c37e8d1901720fb41f984610686061c2058a07140a2bec1cf89e2868709d43f787d906862c0c60c8afb13c6171c5c080a11246212c50c41818302075a1a1c6cb0d92012c3ec899909c61dc413e80a103462b04ad281d72a720e940b589cf17be282a05cc06507061bf468c82750fa61f2c05c8187081610dc31d863d1fd610441cf8afb0e762e241a18682886f01940c383830d961b2402589990ee20284208951f04ae55ba205c18704ee1b2c364804b0fb2068c2058b0303ae266405087708173012c68c82750fde1f4c3e58437145202e41a1879a93c733941b98c828f371b2c364804b13321dc420880a10f360bfe147828d05fd1e6ea9c9455060d1dc63b886410f3628023b8ca0306e6278a05cc6cb0d9202e461685c719c210ec0fb8d16886f012c3ec81a31582102c58183e70ee254e41d2892d139e10dc45c843b11752c0e2058f9e8e1f14e43874afb99ca0de457d4a2184e613fc301497ba2a2176237ed4bb0df90e0e03283831442288c6a68d471a7e08c47758b0712f630a456bc411143b061c1cf497b814209f469282750fde1f645c085c71246212c208897b143342b4183497b834656940eb83a502d6554468942b184d211244bd82b1208128260f0881880cb019450483a9142b147c3754a0f86ba33aa504cd1b16010846132821108c5266636586c9009626645048379140128368608ad694131b2c364804b133254e44e6c37914051bf668e8cef06f22c0a341cd29161507de36487d3075a07da2cbc16f04de11242e5897b042322d445b8841109e084221bca09141654e20edc1950e762bfa032cb9500ca0e0c0ed94bb1a990d0e39487ae83b734bc0ed83430752012c68c85970d061ca450884368d070ffc22a81fb0fde09c42f2878d0fa61f2c35b87b10b6e3384ac28925124221044498cfd032a1cec0dd83db12661bf40a4841f0d05101620284508b2f012c3ec8ac120321ca421b43a9870634c21a1c1db00960d0c68283a90b2e1b3422a87ef04e217943e987cb139a1ca450787b10b6e56142ec8925125a224c5068a151836306460b8c21032a0f6c084841d10a5285621d8cf9215e3432506c3ad2bd5273636586c9142a138c0ca87b9139e2734a9c45978fde0e0c8588c2887531fbc8658c1c86870e0c02587d915820d0c2cb87ef04e21f4c3e587d9141a286439483a90f621c3c2db85232b0a176449285391212475469d8d0f2aaa309250cc6cb0d922854a9c89cf2aaa282a507c3ff19c2401c69647718d961b2450a95391702273a2cbc3ff0fb21fbc1c182311852102469f95550f72344c0c790b486871fbc3e987d91a4a283c60e95390e520ea438785231a3a0d0c5c083ed124a523448491d51a3d0d0e60e87d30f9634743dc81971a3e14e41a14437942654e20edc38300961adc3ec85971a8e348c50d8a1f1916352c36687f107fe09bca9c8d370bd6076c5158d11087a118c45996470e761ce46808d43081206b47ff41db8bd61bcc691826f07fe1fc422a8d4b19e2286450e86b7184e112423188b5116e22cc449896b10fe) (ReplayFast.packedGroup 6 0xc0403781f4966f180401f8ac300962c3c599840914f20a8444c4b0f807e575253cca7907222cda44cc7ef1f0e226250fca1f00592b4e568804a8c03012c3008ad1814e148a524c7e10fbe278cab882ca948f12c43754601807e18045878ad28c0300fc0258ad10d9a1b2c15085f5019e1f641388b57148e29246c587c516be1fa45b48309060201fc022806f059626745b280e518ca18025b4cb57007e2b4436683ed08122da45b2804b007e2b445248a470f8a2d7c3f486cd1b1609c436482a1019e180c4928921124e224c43f81ab025601fc18182ad16e65ac41a94b738fa61adc0f78e7508660c2c1ca836907b235725b4c04b007e2b445248a470f8a2d7c3f486cd1b1609c42fa80cf1512319445d807f0c022d96707883386f23612300c8330c012d7e6d183791c592d5e01f8b4a8f8b1f4c3e281c12a7107fe3f781fe967b059c2a14a7994f236d2231c1872a3d0e761ce95e708c52c9e3e987d9140f0e945038432964338ac1be8d76961b2c845868b2694f30df46aa4a4994f20de45244a77848a183a523ca7706f2291a59cc9bd06f226da3dbc7e10fa61f7c3e587d906a61ebc148872907ee1a843db4b3786f2356a586c37b16192c2e58583529667140c58fcd8306f2380258bcb1f06f62daa585c2912d620ca43204b0596162ccc58b4ae395c62c12585cb3706fa0de470d4ae395c60e445854b379ade0e446c94b05960a2d92599cb3506f62d7a58ec37917552c566cd83791c492c3e5ea8379175d2b8e71183791b312b465688ae31c520de46cf4ae3a87e5472568cae316d12b0e5688ca3158e0dec5614b0b86fa35c2568cbd315a20de45d64b0596320dec59c4ae3a87e2cf256bc8bb1513005c54448db8dee236a560c20d15c500fe052803e94e7060c1114a438fa61f648014a2baba60a62514c10906d1289e1508f66944b38046318de91b7e10ec7544a1f8fc21f7c0af8f0e94331f4c3e5906a8da70a841ad46398fc21f7c4b395490192259a319c6330c721b4a231c7f108c5225e2388a1e83e71f843e987df06a607cc4b3482198a237642218e268d0716f46fe44b7896e319c271c43d188912de7b6843b1bd910de0ae818c87b306541ec43ad86f636321bfc58b09650c3650b8593027a1f841408d090aea05042699197021a12cc337849c84c70dec6c2403fa9761a0c08a82cd00961f843e987df0f960a8445d83030612016400f810d057a548403d83ed123e00fc2718a170282098c14087cb0fc21f7c3e99521055a012c19283530d420eb436981c109aa1614186855f14320dfc21b8a25032a1bc4b158897108612dc0df8033208a022438e8821260a23b42844a259ba6310c7b68dd0807f012c3e587e10fbe1f4ca90811509c6285c0a08e31050200fc1a949fb93f61b8c36e91fc93f747ec36f9208807f1f2c3f087df0fa6548402583250d4227ec1d686d30766190c26a8e670532161401f885f10ce157c4048825091e02248f886e323e5138e025851109c5287e239836f143b043c27943ad851e1a844b389fb0da60e941d6945507ed286e9d08285273d0c361868e2894331fbc3f88e22886f38ac6298db5086e384a502c10d00f927ee3e9843312cd278e03b81f4881f1f4c1a9962f12cd0c36186840f1eda3a7a4d1c27504d609c45b9499d8ad2518a4b3c6a10645247e13c80eb0271239e1238d3891770a841818309081207d21bfcbd317e630145dd837f16f122d67158c530886376a207c40f18a9213e5f1837b17491f1639495348b27091c2c9479b97a2099462842a38546197a3b8c291051a0d523b0c67106051bf67008dff09fa37da341c04b0a47104421244e38da61a841a9442585420c22207cc3706f631f21c3c5c31c9d0dfe39d82b086e31f843ef87d900fa15cc23a963086df18c485441f58fc21f4c3ef87cb03e90dae34f84ce861b3a6c712837b1b350aae3f087df045f02fc05e826080970194117836d00960dfa152c0bf201d08be0258065197e0dac1bf40b981920982025c06500963a043418581017107d6a9082ca817301940fa83870d06028413e804b0fb23a1c05c8065070e0db40258d9f148a290c3418d5b07e62b5c61a8d8f088a171c67041f583ea08ba0c0c19f030200b2117c04b00ca31cc6b941f58d06028413e87d9017201941b8804b0d0636d40508f230d06012c03283711c523a1c3f7857d0142104411786d30d4218d415583711c1a04245398a7515ae314c22d87d31c3606743878e1f03ea16dca419151140908be338830680971a0c2c0804a83ef1ce482f404b8d06019402587e10fa61f7c3ec822f054a1d840fb891f081e5694186852313f61c1c80c430d8fb21f843e987df06de0db44d28f9f13f507de36486cb00ca012c20886fd084a148c2718385061a2c344ce864103ee2c3c21c88bb116a224c0538307055a58d42be8b1689c7019437e85230d921b2c0258a3309c51bf636486cb00ca012c1b7836d13462694271c7710c810a961528682845f1b24365868300ca012c3ec8411054a1d84117852309c63e7c5da864089c70194341804b054a10443b0822f0a461b2436584e3223e259a271c0650d060a942088761045e109435b87ef0bca138c1868b111aee35546af8d6d04e61cecb2385c5124217fa271c6fd070a09d427146fd962235dc6aa86fd1ad9148e51a8385133d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de253ac7cb0fa61ecc2db8b830f5e0f0c3958b25173a06a401f8585291a260c1ef951717d229d465f4b9d961e2e0e53881a906b52c2e23a847116152de613e88e70ee204e4a9e810b021a06241b7818096ef0f141f483ae96eb105c7c9858496e72ca46634b698c96018458e43eb876a0faa108c16f04212c963e987cb07721eba587c7d30f9640c22fec26b02de17f2538c03f046126ae4d58a70946b274469247b78aa6151c900430da36e46bc16a920283e74c4417092e483830a441468352835352ec3e987cb03821edc80c872b009603a407180eb0f66557c0d481f3051a0f0c1b78b33146a0c32370c35d0dc10c361b5836f061a04bc09a851b094a2c942c24a35833e54f2186c7d3142e164c259830d2a7e176479f858483e706a480c872b009600fc0e0872903e506a680c872b0096070401f87b70ce20ee40d447b7838200fc80c87290e560efc025867103e728d40f946a1993633041bd8cd88cdf2e0c66883ff197d0dc60a5854f1a2907ce1a986a105221f2c3e987b301d2557c07580e3161e1904191836b0cde12cc09781350a3607cc1b885d92a2a3202338c6712ab61eda53cc3cf14f20f1a0d4c7d90ce206a41624b678ce20b1a5b2c2d50086418a370c2e10dc12d7e37a86f723952d5e5ab919f234615348d44b5796ae15642a7920096af47bc2a891e696ab153c9874b2185a62c8259ec04d086d006e00d8d52966f1bd439148d591aa130a59ad30124b215449814b338fa61f2c3d787290da20fdc14687b69663388c1bb8d7094eb29d46708b2906f6302421d8c94965332e421d8c1294eb337c1bd8c9c946b2ca45988a7506ee28d2598c38d06e62912594c9f913ca0dec4f64b258c660dc60d383709643017c58ec03529660a7258cc975006e3a8250fc293143d2c36020855929891c363868b3c94e32c3462848998e5e197a01fca71007d1e6e44c879a961f1f4c3e587af03822c3a58ac0eb0da52c466828b92961f1ca41fb436f86de144444b4b0d9bb210fc6914adb8b7a38f256bc2230306414256acd051c0e2e72512ca2517c52b4e7018df9189e2f247008daf0fda2b3e0b7826513470fe40ed479b93461e6a563c43b088a342a562c43f1ba927464e88c290872312a153c2a70cbd2b0e966854d25592afe32b8eb295130fcc1ff8bb6837309bc0dc4a7982b60632538c7cb0fb2104c4e94a4984ca57a24d5c9ab189210e461349e38f961f644e9c72b0ed92746222843b1a2526ae222843b1a2122ee2048bb5035a3b9c7ff967a86630cc463648b7848e095c09d4899934609bc1348b7690b7216c21e84491891216e6f9843b18f513a63f7885b0655132e34f84e909950f861f083911641225638c85c529c918064e9837913a10aee03482ba881f172cac4407b916e5712022c04b0542012c022835a80db29e4586404580962b44300806d007e01145e88b1d159d011601f804b008a03b4072806d0ec201ec2048b5e80f701ec523840e8ec326bc1b4ca4106f229c203dc04b06525154147840f0f8a01ea194c2a1060501ee01f840f0d9a012c022806d0ec21b2435b8895113226aca6580e50fa61adc3ec82a111760c0c1a9807313c601ec4b38abf03de0ca42198369167a15ca4d5c0ff01fa362244ccdb306f235621b4c2a106060ab418483ed06d235c46c48d9d1b2a36443f885eb1fe9225658c8b55164a04241b4c2a106060d4c156830b2c560da444088948ec32c545b3460195ca103a27fc6e30dbe50ea210d42b0c0a50e2207c045007e01b40258ae304f6513c07280ed16be102415087e10fbe0d4c148896703de103c016806b06061d8452443e196420de46d04045807e012c1508a891176011407782ab81820d4a036cad300960f84366806d09fe108413986010fde033c301892703560aac03f8424855709cc09582ab01fe03f46b583ff174d13fe27f8d7906f237da210c41100960a8430083e100da012c21080cf0d9a0fb413987ef0c06249c0d582ab00fe0c0c14789210d92532c2f286b7081222eca2a89e300e61f144d58abf1b5e116439d889912662f5c3b98bce957f1f843e987df03e216cc10f8260935709cc3f78603124a25ac49085e50d6e11541bc8cab1aae1cec44c89330eb61e445d84421819e18041f086cd00da0fb413987ef0c06249c0d582ab00fe2b5a155c27302562b0c07f80fd174d01b61f08b0f00d90a0e13a860280db2b4c01f804b0c02108403680ed01ca0a845af830916ae11d42388993134a01fc6b183ff135501b621083e10c0200fc0258a890bea0a0c4d1911f0d9a1fbc06782a111762d5c03f8045164e03bc01382ab0f8a063c0d68abf16222b6c5988ac7166a2ca422d810903be01b255fcad507fe118455f8b752b6e2b1256ad62315aa3db455f442187c21084587c4fb0dd510862088420961715cc2c249ab97ce26aa210c04b161e0f8452382a11176008c36486cb0fa61bac58583532d6207bc21983b508412c5e1858368961f18042fa803f05060fb456b807f008a03bc155818f2c462b2256bc04b007e2b5a1f0cad307c12be658b8b3e95871fbc3019623124e08fc6e143e18c0200fc0258b37161e447c5618271289e17d43f087df0fb20a84184830116ae01fc022899d01ca02fc05e8b3305062be41308925031e0f8442081b902d60f125afd11f0fb20a844ce8b578612) (ReplayFast.packedGroup 6 0x10dc2db85eb0bd217942608acd0b421564a4488bf11d6141436d915f223615ac71d44c18c4a190c2f585e70bca233440488ed11b222f4282847d0db6000c2608a248b43189c2f585e50b42141436d915f1f46595c88d45a18c4e189432185eb0bce23a447588c9117e1bec23e80030982168432f91272cae440232fc625052e442c315c4a91de510de31386430bd617947a886db0a0a23a44758809117e2b34a4484790a9a10da211c5eb0bce3012024c1e30092108a2d0cf89052e3e4221bcf431e22595c79b44238c863bf4211916b0aa604a431544238c8600dc5da91590c4e0a9ca958f9d0ab23082153c59d226225d445e88c9097e45ea024c1e30c4e190c2f1842322f63ad432f80491836154c2ac854d22d63e748ac81cf2a5610dc2d082a7043a57c260dc5eb0bca306c23c4c218bce17a42f28e770aea39fa60dc8bf11d6304636f85049813179c2f28c08976b15346084423822a108c02c80710bd617a42f2850711d2202424791148847045432185eb0bca108c5da847c982311fca778530944b45bc7a89137052e457a298c5e70bd21bd4298462b8bd617942838bb108f1108e020803d0c5618a42f18eb51e963e74098812d22f6108ca6081570dbe40fcad5832d1a6117361108f7d144a429a269c6f51d5618ac31485e70bd214dc0a2814b1efa0134110802d01de06340d081cb09a5101e2f385e90dea15242e684070a6117362f385e50f3a15242e64c098f3a17325f6c5530ab2443c7c18389839e278a0f1c1e3071112fe2f585e70d2612fa1c4c3892301078e8c088e910122b3489081e3094243ea566c5eb0bd23c6a1c4c5e50bd62fb20f1c3891f5201040f185eb0bca22fc47585050dc64602175c2eb1599301605884c097db1b8c2824389871243ec2f585e5230e460436d850511d220242f484af09423c2cb2e912095ff0ffc57f4be590d212325dacbb10a0d0e265f28fed0cae17ac2f28ba1176a22fc475850707120e3c7594be78a1623b44314bb58bd617945da4be58bd6179c2f485e5051a014c5f28f57230219245f38f0b0dc6141447488eb1012232447a88bf08fa000c002946f0982448489e847100e2030c016815d02b6459c83986ff0a6d2f96091803d17c92f9e01b812917cb17ac2f2850711d622fc0f1d4f1230d02dea3a80b7062e078c40343a18dfe0e825efc65719512f6e018808897af00d407a80ef064a0454a5a4bd58cd2017c45e8f3510d658525e9c79f0c9a1ab25e7c26d010a2f6a5dfc0cd1ee52eee40186cd0c1e092427b4bb7a8860b2a384c70b0e121f8a5dacba10a0a2ec647688c08e031c0c38087e2975f1dcc2df87a4975b05bc0dd94a90acd2e8e15083ce9723104c212408f8c26576406d408d811e00040464aeb8ca6245c37b956095cf2b9c64f8af506f2331a573caeb07220dec5734aeb992e0df45754b8f8a8e154ca184b858b7e1494a1741a38346075a5bacb0b280d2d9e2df87191b6d29ce124825101d62fa4539818b01312cf63e987c70dd12cce0678356964b0024031417d8ffe1bba0bbc17d000a05da587c0610dba19141798b8e96073024609837b181d29d621e8c0c90b70e341b98a7510b52b7e06696992c5e00b2569cc0f1996110c658485b989610f463f482190b62082538c7f30fd238aa512c64d1de1287e01c8b84943716e4a4c49e384422cf23a4c77f1d8519d61fc8f448cdf194456f46338e922c0a272c77f1f590fae3a68ee686df19d4751436b8bd613920d4c28b1721027619b8f2480970e341bd8c98808f19bc02386331c05011e1fe8401179100fe0d483eb13c6028c01f87d915a602744c183e5164a011c025409da0322b4c0d484b10dd60fac4f180a300fe1f640258047164a0f0c1f28ead013a1eb45f49517144a396a04ec3eb035212c401f89e315a64064397804b008e3ab459286eb0952038c075834f2a760dbc599836b1c0202749d793a326520b6c594409d9756286a023c1a909621bac1f5809d012a028c1a9835b018204b409880eb008e0f141b78a1e8ce30a04307463387f62f92211c1330dd50faea5d90190c661b3c01f81a916ce14440518eb90fb212a450e872b16ea0fac2e794c687d7108c1f546399a5634bc27e8d308c6706a404a80a3161e00fc3e987cb0fb212bc258889917461ebc39584170ce229c47a68247034a0dbc31995ab0c712e9e5d38c10975738046f4843b18c52e9e659843b197d2a965568ab30a4a2a925d1cba30afe012a563cd19158e307a5d1c7d30f962e8c39587ae974706a4051803f03522d9c3e987cb0fb22dd43d74b9d86e6360a023c047206d2d9e0378b6697071f4c3ec8573049e16c25bcc657177d2d562a8924296633254604843b192d18e6211863906a12c2ea18854f25b92b5e56b8b5524bd2b5e2a6855924b51c9632980410ab2559c3924ad38352025401f8b668ee30dcc1c68d8e83531dc40d4851d027929c63e987cb0fb20fac3d7477183521dc428d813c8ee306a45388771173a2de253ac43b1ac90c3621d8de683e70c340f982ed05a64cea3b8ca7514e206a401f87d30f961f643d787110e5604f41ef88e706b61dc427d8b0b15ae2c3c59283e71662260c5c18ad287d70fac20b4b3196620dcc1c68d9895af09e456b822897070dcc1c687f71b3e356c7c58bac96eb0ed45ba4a7594e22e0c0d48a75161e)) (q (ReplayFast.packedGroup 6 0x15d42bd8495123613dc6ca8e9306ee011466e405584a213b42da402f8bd6179c2f485e509f60154211802f1d1639bc6ca81e30ad613c43668e9306f638720f1c4fb00aa108c2f585e70bca00bc73785e91d16134c0aec4f109e61f64024c2570ae500be02a802f03c613ec0ae8049097213c427987d304a216d2024c15d00aa13ec15384f102ba11d421180490bca142c29c8a8507ed0a9e283802f03c6128425490ed1dfa194c2a982a722d5142e2f485e51c8d13963bf85b482bb141c21181e30bd617a42f28e6b02ba39cc38c857b1ce1123e0fc95ae82bb108c01780550a0e17942f584e518d617a4735857d0bd217942f58e6b17de05bc2bd8e7102ba123a283c42300aa012427d850b0bd6179c2f28e63154239fc55184950a0e290c29c83f68a17108c2f485e51cf1108e2bf8575005e078c2f385e909f616042858e8f08462fdc38c8e912b2a31d40b7848f07fe3862285c57500aa078c2f484fb0a621ff428545319c96393438c8e3a8a17173c53b87488a0f13c427a856b093609442da82638f061e1432040558a0e15d402a409184c6396a02ac091005e078c2f2916b00aa43b42a98e3e80ab0244017916b0092078c2f28e3f2abe155c02a8f9c8a0f17a42f28e47012200bc0f185e90afe16046fd84c11c962f741ff848f0aae45aa282c5e90bca17ac2bf8e6a891f1f0c11a82410f7618f21ccc10f09ed024627d81e3009200bc048859d097217ac2f4911522b20e6425790ed0ca615345da85310002123a1ccd159097244542f585e909663bf41cc80610a62123e882848e897312842548efd21da456401b86531769024604881cb8bce17a472240918396024221bc3f9291a373a0e5c57503c600bc0e5859d080e15348ac44078bca38fa1c4c019139d072e0f18049005e16740e583890733561c8ac85511f390e2601790ec839716742ba857b0bd61794731802f0092078c11a82410f763a142be849517e2358c6e28d8d0de21fd41fc82af056625bc42181bf0396465c2c58fe11e9619540908b1c839717a487090d10a624414a5c415d87fe382a048c5750bce179472740718ad616742fc86350a7900be1cc838900e211c40f181cb005e179c2f484371e62141486b80c30cbe23a447988ef11ea21a44aa84b902ba438437a85310a6e17342a8814502aa3df482a804d05260edc0c68091080e3f0a25cc56b0971141636d88d6886f0e6403881e3039600bc36d86470bd6179428288eb11e225244a184a91dbe2d6c30b8a250d5d0e662508070871301c425081e3039600bc87381e3039600bc3ce80710db6191c02485eb0bca141447988ef11d623c42548869123a25244a18edf11ca302430986ab1f86155c19286171efa1a1402982cd01ed01c60f181cb005e01241c490d100e2162c2838fc88713072c36d85eb0bca2b3446688ed0a09057687090d71e62030c47d4071ac9e465c2c58398805f1b6c323865f11ae23a44758809117e2b34a44847929e225d42a9854d005e00f4285838908f215344ba84370c56030c23984790aa625d4a44856b097216847cb8ef7051a0574038802c8973179c2f4859d1c8910de2a6910b17da3b92211c5e70bd239da1cccebb1e6e3c5c1cc88e48397072c024858b232e593c7f3871d1ea2048478141cb83c6191c2f385e921ea072c01e8423176a11f489b915f117a12e4404916f159a167488d856b1c89072e87a81e30c8e072c2a68bb50a6200dc47b8f0311962b34254911a83973d4475b86470bc6457c25c916f086e15647d1804d0442278c0d781d1039e072c0e2909d1e0608bc17a80ef022a2c6225cc6470b6e154c46c8478884700f425c84228a173cdc2548eba87133cf489591271dd20e247c444d38bd6179c2f485e51d161254737449d8aea1272024c0490cba190c269850b1821235e2f585e5097e141447588d68a171b6c2f585e5095e2f9c762812912ca142a5f3c6db05ce0cfc5f3829910be202456684a11dc92f9e2f585e502522f9c2464c118cba17ac2f28fe70dc612bc781812917ce2392602c02103191c762f484af09423c0c88d803505da1c724b2c8e910122b342508fc88a0f17ac2f286db0a0a23cc434949c89a745ec27d86eb0bca1b7c2f48e490aea3952203cedf295e429a024c4070092078c2f585e521ea141c26988e9182123ee2e6853101de154447d44d38c4a232447a84bf21ae030c14b94cb09a243842d284d28a0f0124798804921ea078c2f285eb0246141c47488c9097e435c479883111ea202420386250bce17a48768acd21a212a476f8965006240ac06685f921c21bd429b800f01b228961a690a6880f012420390ec91f701347be44078092101c0f1439987322b3221bc5e5098215d471f44078c4e439c87a85eb0bca1b6c203850521c223a44778809123a2b3460490d10aae595c7be404983c6190c024843711f60104512855308f222f446c88f50a612896313864322de3e5c32f88e911d6202445f8acd08f2443c2a6965722a523ee3218bb508fa236645e88bf101223ac566865f22de457c88d85530ad6130232fc5eb0bca1b6c28245a1974211e42a98fda898317a471d44378092078c31386430bd6179421b803d176a11f445e88bf101223244758acd0846141436d915f223644dc2ce856b0a7910de0f18643086e153429888fb118611e221bc1e30092) (ReplayFast.packedGroup 6 0x1f7c3e684fb0dde03ec7ee85890faa093412a813f069e42f43d98435044e22d4150885b165104fe1fb80630dc61f7c3e684fb0dde097c1268f47027e5a1a211c0fb1fba019c019848700c6049c1fb82f302520224413894516b645c21fbd14307ee03ec7ee8067095643a424d854f084645da1fbd14307ee1642203c289015e201a1fbc487228612ac87480630c9203ec7ee8067008211f445f880d117a21ac09383f7164a0b8415c8fa7169d0fde8bb84071186255407d8fdd00ce0fdc03184ab21d2192425e4423a8fe4552198c11f161d03ee031864b0b3603ec19886e322850cc62cd8063091a0cc487484230bda17cc25685211df204542439044891b12343258062891b1b542cd806301f703ec19890e9036644b421181270d0a24ec4a2880910d20a6c24680011df2128c888893d09ae12ac8a143318cae010c2118c5681f7166c07d8ef91e8e0cc487484a3222245c43378861101a018c54984ad22850cc67a3803b0846195c14d8867118a0cc424d917728fe45542a78006893715642a68a7d1f310cc646f917085cb57f44ba40fb9e8e00ec21182e5023e0cc489680b101b2121c07d433197fe40ec198865122e1121e2f885f300be0184243443791aa2e82211c33b21790fde0a5814907ed101e37b86f507ef419cb4091548563052c2a882a78dea14d2120c241251e153494342418ab2153c9c9423d83e209ec2e88226846b16fc4c341db9226241a0a1c9990375012613c80eb045100be13594ce805317ac01780290bce01242f485751cd1027e539950a805f050c0ed8049005200bc27d809f2b2a24140f8849b0f8e16cc3988625299623e204fc14303b613ec0248029005e1c443e185eb046a09043dd809f0ffa183c13f8c5917b238bc6fb84231c71027e0248029005e1c443df85eb047a08d43dd85e9013d076e02480290aee14120a1c049005200bc38887bf0bd608f411a87bb0bd217442e7809f8aea16047368c691cbe2fac0a18e08809300a42f585e51c6900a601780290ece0ac415387cb0bd2179427d8e4703b615ac27b810f00921cc43fd8ae2809300a43e584fb0bd217941588e4703b615ac27b8113009213c426484c70a7600bc3b38e57150e0a9c3e1823504821eec311809e83b7179415884fb005e00a43e487cb0ece17a4723857d03b61612158c0490052181c30687fd10021f1c01785750bd2392c71d850b09a607c42c695e1044d012602483f7056215d42d2404989f600a415883f70bce17942f48e8b07da1f2c3e484950afa01245fe870d086d0fde15880290f9600bc38887c30bce08d412087bb0bd2179427d83f71d1612542be84f717fa043c776812916c10fde15885e90052200c2f385751d1a1b7c3fe874f005e1c441fb83b521390ac601482b10bce17a42f28e8b10023a3a158c575005200bc2f385e50ece3a52153c0290f961f24017871109f61c1c38282a7056220043fe81db07ef1f243e185e7046a1eec2f48e911c323a3c1fb8bb30bd2179c70c83ed0b420fccad28dcc87ef179c2f48449087a31d4a288df08563179415385e709f600a43e487cb005e1c142f481db1d150a9e158802909f61f1c3e5802f0e0a0a9c2d8825109ee17a42f284951c8d0ac601484fb0f8e1f2c0178705054e16342d8825109ee20043fe84950f8617a471d8e4d1c9631746fd84ef056218cc6dd42a78bd217941538e470c0e00a2153c029005e1c143e587c909f6076e24a8049809213da02ac49509ed00a602a8029080d01562ba84c1005313ec02a82a70a0e565426984fb00aa076c1538507005e1c4429c87d30a62183c122827f0b5258342d887052a2a00a41fb86590ae116a63e185e7046a09043dd85e90b4242045fb45a58b0216862f385e91c320ffc5fb4571805e196c44c453989f6015415385e90a6219c43778b048a63141c15380550bce17a42e78e4485630fcc158450b8bd216042774507854e01542f385e909f6141c4828e448a0f015426982a70b02076c02a85e909df37ec726859717b9134e2f48c5c89371c0c382858c854f17942f480551c8d091e0fc87890865076e02a850b00aa17a42bf8e4a82871124207405580aa050c2ba85e70bca15ec74a41438bca179c0a180550aea12540878b610afa00bc38887c30bce08d412087bb0bca2ff40ed8dcf07f204a477641db8e22358c386948d07da1024776808519b901562ba81db09f6050c123805509e2131c239874b0e861d3412e85e3005e1c0408785e50afa0a9c5428640854f00bc38887c3046a09043dd85e509f6196437384b32c3201fc6de849b17c101563e8857100a9091e12e82570bc613ec3f184950ae616a427841e3928e5b1a0edc57b0fb2050c12b84ef0ae614ec017870508ea044c088810f0aea1b3436786d1005e1f0c11a82410f76179427d9619013f15f43888a8517c219040168659096601fc04f8eed080233320a1c02f0e221f0c3df823504821eec2f284fb054e078c2ba857d0af61254279891b09ee11cc26384c90fb22a145f08e5702861c143208659096601fc77683ed08020fe46668dbd013e26720a1ca850fb211cc6b18b830ae636f42db85a5048e069c1fc81db0eb605ac0b7896918c2257c4418e590f4a050c07682228973091c111449b87f23bb2207c5cb10a2103a211c16f15fd0a9e368849b09ed078e2f385e509f6))) (q (q (ReplayFast.packedGroup 6 0x123c2ef40c5874a0f941f187d101892146327897490871afc51b42bb8cda0aea400c7d10f5d1fce52b8d63155d1f0e23884730f8512360158023004e007424644e588e611d4272471d88e211cc38e47c38a2228723c2c47108e61b3428984f08b87170c3c289de8f7f029425947bb8b9e1dc23d2d59f2bd11e8e5298d6315551e4e6b18a4e8bf71fbc2fd47898f122ae43f98abc8f131fb43f78ab68f0b2aec2de8ab48f071fb433f8bce8ee311cc23a8fd08b871dc42e185c915611dc64ee85bb13b51d9e3b385cb0b922a8a3b3c9d90b8a27723b1d251023e481a31fc3a5078d0fbe2e88706879f11bc23884b283e70f3c31f81f306120f0c3b341f3879e18fc3ff846f08e211d40f983c329ee1db43a284b30a3a1dc44f7876307f60fbc4dc476388de11d49d593b30a9a4ed20f9c9ef2ab607ca31fc16b08de11c41f68413077a103431f81f313ee26d44f384b309f640021e7c22b079e1d8c20987678ffe1db43ec96428ec7009c237801d08e21da418484b30a3a0a8407843cf845618ec015876704f203ac113955d049e07bcaad83cf0ed21d8c5bb43cf8c7600ac1e783cd081a0eba3b8c9a5137a02144f6476794d61d263a4838b06e6267a3a4c99706f227923a3c51d09651d0e23884730d9a13e238ec6cd09e1180630089948e0f07c4b0647038e06266c1b6899e8e070e144e647018fa613e215ac3a505691bc63b9896d0fce1c64488905a8da307ac0c182268a6b53bc29a466f887a225203dc44300f5197e5d885088bc7178c6b48375165d196e38485428cb32bb465f8379193118f65b5838b1c5518ce6388e131d063db4744462b871a0e2c5a445f7965e17dc65f461b8e0a150a295cb1f16910c56196835d0d2a14ac00583148c1b16742ee45cd8ee235b41bb8e128b5326042e685a88bef0e3c70045e387160dcc58945cd86ea0dcc59d45a996360e2c6b945a5808211f21a0c6f707450aae155835a83fb0d0421a414783fa051c0bd45a386be53222d0c41b185e0c5a187c657061d145e02085552aed129e25386ea8a03043c366851709e9138639c81970a021af407f84e111c6159a0bbd57502ed166e03286e8892b12542888398866300c419844eb8d46168c26840c7818e13ac26640df86ba037a2c8c4d51b9516369ed8559278515c63c490788a770cdc359946929fd14e61768eee8a630e341c78b3e8a170d7430d4507a19e0ada282c6350a8513be2f8874689a709e411344c988b2065442944c797c2300c5ec44c1910e0412062c24f086502e618d80c5017112f62cf853c89371c346b1448d94d6299c0164487938226fc01643f78a4a47521d0c15507410f9e1bd8dbe8097012c65f8d6906ee3802025c04b173a333a1dac3b51a6a10f468543b5888e10e46f6439795aa2c421b2c64f0c92194ca1d42b98bee036a15ac74507cd09561d383e281bf21b415c408f811e0cbc82980df04aa40a4879845d0fc21f3c87586e90dba359420d90a4811f037c599808e8567047c06c40dfa14a0d9415980df1e5e023c879810508be0d6c15a9053072e0ed464983bd07ed0ed604780df0da50e5e22e824b04a6088c1508b3086cb0acc06f8f2f21e604143eb87cf0496094c16782d71f8241f41de90a51ef6088c1df820721f21ebc3cf8c388567041422f82b306e60abc6d742b388ba5a6486a90f301be3cbc1cb8693011e0c943eb87cf05660df41bc83651f8242941da894f105e10d47bd83c321f21ebc3cf90fe886b00e410380dc876b43cc047832508ba5a6486a86932cf243aa1b2c6512d1e19ba159c0df1e5e1174b4c90d5011e0c9487982b31f8219bc01d8c9110cd0ace87980df1e5e429415a82b320a50ad622e845f2cfa0ee41db90df21f2287c7bd42b386ca023c852845d2d324354879869308d60c9408282870fae1f3c22f82b3078643e43d786f70f3e527c15082b5195d0ace852845d2d32435487980df1e5e0e5c349846b011e0c9408282870496094c22f8f7b044600e40a4820703a620a4418880712a20acc357837b18790d96879864521d5037e879845d2d324354349808f019e0d3c8528fc1056e037c08282cf011e0c9487986510532218c4a5845d178a1acc1bd87a321ca088462783458886375206fc105011e0d3c7e082cf214a0c9487986510532218c4a5845d2d3243543498f550d65023e879808f068a0cb41b28f2e811f023c83e810505ae1f8464480df090e590c1da40df811e41f421a80df020a097422f8ce507a60fc48298b8d065e033cad44487811e41f421a80df04ba117c12a837b2cc2340cad4842387e22e6a06fc7e101be108cb218bca886b041422e845f19d233ec12a83d3063a0c6c82986351ebd108e22f8b0907e62bea1dac45f19fa34641f98d32811f117487983b52cc23cbc2118435011e429221ad0f3086a1b748754435a1e60ed4b308f2f068a1f843e786e91a49023e1a2837b06f2342c21d843d011d108e87983b52cc23cbc1a28cea876b43cc8148255065a429422e8ce719d21f5c3e7843d083633dc82983b50f5d0fde1e9907c84ab3ff4082413f98b6390c2e48e3e81f709542118ef900c60fdc27d87df0f9a17b42f986ef0dc603ec0528e8117ea2b8a07dc13f07ee018c37187df0f9a13ec377825508463be407d8fdd0be65364311862516821e4c8888285225909561fb80630dc6) (ReplayFast.packedGroup 6 0x1cc423a9425068f0fbca29427f8e2e1c4c5fd41d983b229fa13dc45b08a5076613d8347151a139413d839d0c7618a439881d9079e11d413f942e879f00bc23984750b861d9c478427f89f60e7413d863b0c521cc4015846f003a11d42a38db7031a11bc23a8db7039e0f3a0ecc63b0c521cc4015846f003a11d413f83e30a8e07646db43e38056007423a942f0aaa0764969427f8056007423a85530a9a15640ec92cc84f70e7413f84fb0c7618a4398847108e611d41f185a709b209ec30787cb09e229ec26b94110a8e505226cca8707c62a442d3870704fe13ec31d86290e622a34238847308ea1714a0a942f09ae136438e8a1d02ba2a9428189a689b313642928a9687c70fbc1f144d9953a2a644798a95081e15f44e143e384fe00a427d863b0c521cc4546847108e611d454885d715061f9c38c877307c614945408d6302ba15e45278a7b1132116439d83f909b231321f1c02909f62a34238847308ea50448b184d714f61e140ae858115162a0444c8995121a47521cec02f08e611d41ce8a8d09ca13ec31d86290e6211bc238847308ea543c9fe8a830a4a29ec0ae8a80868f00bc239847507c6296213fc63b0c521cc4546846f08e609fc27293f084ff00bc2398475073a18ec314873108ea11cc2d3941d04fe2a0c292834684ff18ec314873108e6169c23a941d0a8e175c13f440f8e76103a2d3ca8d09cb1c6454843ef805e11cc23a839d891e296213fc46f08e611d49f5941b0a9a507a11ac47328321814a0f41f787e612320ecc581031900be546827f0fce1dd431d8629005e1cc422b847108ea0e740ec83ef14fe2a0c38c85e703ee358c5408739170a08d445886050c0e265449b8a8b0d6e1b9a0fbca7f04fe0e740ec8a8d07de2a0c527873b03ee2a042bc85bf0fce22641fc904112d2257c805848c83b307644ea439d951a09fc53f8a87073a1232207c3f921250e763ba82750cdd07de3df81db046907660fd863b0c5200bc3988a8d005611bc00e8475073a07dc2ef827f0eea110c5418a7f03b22d9c378818d0af22a0213fc02f152107de0fb8775091a09fc48c802f154e0e7454682110b0227221ceca910b9629fa0fbc27f08e211cc23a839d03ee1ccc3e887d90b6a16b412885b709f21814376802f151a2a4453f8a7b15161f9c38c85eb1086417a1cec47308ea1f1c30385ac83ef09fc0178457151a11c42398475073a58342da85b70fa6103c4698919152229fc53d87e70e3217ac3d3895f146e1b140fb89391ac62602207c1df005e2a340158023004e00745488a7f134e1f9c221871904ce103c2c08486873b09fc0fd863b0c5200bc3988a8d004e0074122839d01de13943078a9114fe269c2e5871909621d8a272c39d04a617bc2d387e3091a01143a4439d84a609fc2f7839d0b4e13943f141f7805e2a345488a7f15021f9c38c85e903ed139650a8605112d0e76122952904ff00bc4b6876f123207665468a87152229fc1358894805f2a3413f87710b6e265c01781d90f5a25ba0ecc0cf091a09a421d83fd073900be4cb827f0ee216dc27281d908ea220c3dd8419151a009c31b801d1332033c07a848d0fe210ec01789f705420c8c7fd499992de09fc3d6c7ad09c9265e13f8475110627524b7c02704fe007423a888301de269c24683850716284c36989ee923310ec24648a78e7241644c343478aea2a0213fc27f15061de41a38457151a29fc28c83f78bce00ac0118027003a2a2c4ca85810aea243424383f7150114362868a7a84ff2a0c1a387fd2b2a229c307848d04fe2462108c7f10421246654687f10056008c013801d14fe275424385c1087608461ff8210914f0d1caca8a83151a16dc4b78a7f151627543c28a7b146e1b14084848d03ce1de42f384570056008c013801d08e211d43f882690876229c5408d630af2293c7308486914f1fc40f387790bce115c39c8987123222c4453893706c210a24cac7ed08e211d442189370f271ce439d8793150125be36a9444868f2a0c1a38a87091a264c3bc85e70ff6115c546847108ea29fc50d8a811ac625bc52749938b7229fa4b7c73b12dd26163628a4092df1fbcaac892112661adc37447bf8a4a3e3a3c4c46f08e21efa1a3c78908ae2a34238847512de29fc5438a8b10862a0c4d38a1b0bca16e43bc94f3068e2a024c0c73b149d25be3e18a7b0bd61e2422b8a8d08e211d453f8a871516210c5418a1b0b7213f43bc8a811e3e0d1e6b18921068e293a4b6c47308ea16d478085ac92cb4b2c2a692a8927b11c4239847525764b0c26b92b491a711c423988d289131fbc244491daafa17fa48dc37b136d1fce23884750e721fca45ac47308ea24ccb23877311690f161d283c4920b0284a9e47ad87be12c43d647a388e211d439c873b0f4523ee2f485e7155123e61ff8c6e91ef110caa748f388e211d45288d63152923c62478a6291df1fbc23884750eb60cac3f9c73b0fe523b62388475145a358c51e48e988e211d44fa8d6313cd238e1ff848c88a71b1422948d9aab2123246bcb39132523562dd8a828fd71fdc3f58aba90c71bfc43148d3821e13e2466c45b148122d6558848f14bd22660158023004e0074243488787da54dc1f2898490db195c76843e58e8a0f92431c15510b7106c1d1946729fd214e0f7842e83c7234ca3a81e28807116422a840287c7)) (q (ReplayFast.packedGroup 6 0x160c01788d6833712340178049136a0dcc4db40498b06004a017c049005e511407fc46f08e21d1a017c049005e06bc1f68013091a0fc41fd857f0f86029453680ff11d227a44fb8745032e066ca5d89f883371fdc137807f09fa180c49289231082257c0dc87f704de004c2378475028627cc4ff843d0b8a1dd4a7287a90dba552a0bec57b0025050e3fc89d281ff0fc41fd89e6809303fc024848d00262e443a440ff89621234375944680931c0c246402f891a0fc4017804913420de45164049891a0fc401783ed07f6279c0118631059641d2017c0ff00261d14017848d08aa11d4239848f07da11c415a83a51412063c1278257028604243f58b2709f226a40248a9715321c3c4eb414380260fb424683fb005e03fc0a1857f08ea11cc247817d147e26b43c4851d06f62aca0bec013074a0f9415682b5049e1d14504817d1366267c4d785bb0d8a5564490887f162e10ba0bec0130e8a28243f583a507ca0ab415a824f031e11d4239848f08e2358c47d826f08aa10640be8aab1482264455d86c50ee601244ee85c303c2112440c885510ae09ec1b689771226220439e873f294a40244ac404988ea11cc24780270c6e10bc18f85d7009105f6009874514121fac137815d2b0a16ec548415d80260e9415a824f031e09bc492884102ba0a841e2816b07060c220aec0270c6e0c7c21741438832114a07fc0ff091a0fec1f8841907da114c0a1837911d9050e00983a50e8a282423a8473091e04243f58369144224944808379147e29342dd838514060a841e283c702d61c4451d85250ab904262bf801281ff12341f6801308e211cc15a825703360de451c402f891a0fec1f883ed002600bc3a280ff1412042207fc0f908e211cc07e80ff033628e2084c02f08ea08e407c8473091e0fb40ae81430e8607640be81e9021227c40fbc51d0f1107a651f88ed0b765564490891129ea28ea0bec01303d2290428f8b2702f907a607c8743002604242bf8a9883b3267c08489a883372c9c27c415d949a26cc084815d1539050e01783ed0286034452281091536057659388d28287004c3a280f908e211cc4cf810913521c0450340d186f628da017c473145a03f408489a114a214041bd8a5480272a3406888e302ba275453f802f0026586c1ca80d102862a340cc802f00261e0483d8a4e833309c43f7873b032a07a2017c02f14b105760178a59005603440d7801d03f606340a18271151a1fbc0ae846f08e211cc23a848f14fe17640b785c7259a4ab42c2854d1ac6268c527414382ba2a1a069c5e7028503460ae802f151a00ac011802708ca11bc00e847308ea296453f898f150e08dc243848f132615f454081d90e7207dc4d382730bfe24944848901046a159c4ea85d901de06640cd93f7249a00f406980d1101e201c41688bd27ae11f421a86530ab907de011801d0056009c243857d150205745438237132607dc11a892511b108d60178a5903de004c5468739046e29fc48487bf1ec2293a0fbc023003a00ac013848701460454546857d15021ce40ec815d150e08dc4c987ef08ea11cc0178a59091e11bc23889d50bb21224a0793f723fe24940308cc512d6194c324875882bb15d40ae414382de050a0aec01302ba56540ec81f714f616044ea8a7f0056008c013801d090e06340b7893c83ef004c0ae82372b2a27540f081d915021eec47d8a8d0056008c013801d08e211cc50e84f3146e269c07c845b04ce16042438197121d05760ae81d9868e29fa0aec0130ffa00bc52c878102ba41ac4ea415d8c0a29fc11b85c103f600ac0118027003a11d42c08487031a05bc9664013952208dc195801314fe2a3438c87e702ba17ac0ec863b0c521cc423884750b7e1dcc5d78235079e0f8c4bb84dd07dd004e0098a7f0b7e08da009c39d03ee18ec314873103b229fc546871900260f8c11a815d079e13743f385eb08e211d43d3897707df1e4c49943e3a2e618148a643cf88e25054302940c802729fc54687190fce004c0ae85eb005e11cc23a8a5f119a1e8c2478ab10ee61e9c4bb898511690e760098a870f2a12342ba845514fe2a341ce851907ee08da195c013150d07de3b9823680272a343f781d914fe07dc2e285fb124a25ac1e7863b0c521cc42fa83e306560fb41f78759091a0ff41ff84551252057401780270c6e11cc23a845308c6123c1d280130bb607bc21783c705420c7a009c5eb08de11c4239847528065054a17941f272e192433384dd0516004c34d893688c728c44dd836d014e148c5054453aab627a41d2888686571234238847507c6358c1e88a8d03b229fc0fb85c50bf624944b583cf0bea410419583ef11da0dcc20489f487df11c423a8d63005e2a34399873914ba0e94ad2858487c72a340ec8a7f03ee17142fd892512d60f8c52741f7879e2a340ec8a7f08ea11cc0178a63091e2ad42dc85fb124a25ac47783ed12121fcc2fa863b0c521cc423881f714ae358c5578525285e50942b385db096216140c78462879f2a342728a7e846f00bc239847514b2123c541415d846e057428787c3289d08de1e78a7f03b200bc546847308ea2a7452d8a99091e17142fd8a97124a2484484896b12220f8c47987390a4a159c11b94e687c71cec0fb9040879f14340aec47108e611d41ce815d14f50e7653f8a8d09ca29fc0ec863b0c52) (q (ReplayFast.packedGroup 6 0xfb424380fb04be096c12685f3020605ac0db81d703ba12844a9963d09563f2c78c813b1f9e2b2c7e941dd8a06018a081c0091eba00240b5800709f23c62080c0090202079478c8473000d04060f281dd090e03ec19d810102065a52239c16b0a650cee0f2848701f60cec0b59694867707940038ebc83cb11cc24380fb12a63b8427c8ec109e600247638edb0a3e219c19d81e48a3f010c462895689e715642a78f0d28fe3bd2239c00903ba018c093848701f6254c2f685f108e613e427985290a3e0bb42c2874f20c5147e7e2848701f617b42f885ef0b0a175c3a787690f1a1c947f7447380c611cc0ee8009035e074427985290a060bb480d88e48a073f1432483711fae51fcb408fef0a3a3eda280c371228251fcb40914f0a3a4182260c861101a329a201c00900c6130459243d595c243f432b83f283bb077476a80091f760f5483f816b00c6140c0a743d5890e03ec25084ab12a6018c841908b1e4e048414141dd80123eec76a85ed0be23dbc0808585035e0f5483f81dd05a6428a1f9c03521090b4e0318b2505a623921eac48701f6254c0038f2683bb53ac847854d061e0bb403141018e9e00d4031812705da418a004c51f00c614bc03385890a06121c07d8009016a41fa004c24d04b614bc2c481d700ce140c280947f0012162c871400980120b8403381b708e600cc045881d10d624ac1e981010c8a0ee48374101829611b40db800905c211cc0198287024e121c2f6808b103a208c413886b100e20e444e8945125614b4080817308061a1c1ea83f303ba1d5ca418bd08a0314bc03385890a06121c28080fa8a07093412d81d70012049ca3f85ed0be20104324855d1daa3bd416f854f0a0616122aec041049a096c0eb81270bda17c423982e10b0a1d3ca848943104a2314045877d036e153c84740df88d60a1c05d80de8a67121cb4a80fa8a5f0efc28fc7cd0faa1ebc243968d01f5147632991188a1b119c23490d2867f0bcc19f434b86962afa169d4b105a5140e3a795fb08fd0b4e01a805f05a6022a280c0b51dc113f624380b501f513e6243856301f513d6b40904c89e713cc02080371d8113ce7bf80331dc10826104851682ef01040bb447b808205eca7d847a89cb43645ff902c89bb17c42f7906f22ea458226cd48900822d72260c2ad10b20b8476342dd80c62c9416e86fa897b1bcc37a86f72a464192247c379168d12363418c4e890f121c2db9490891305ac00344878bda17bc2438e4f1cb216fc71f4487890e17142dc8e52890f390c2dd8e3c890316f42e48e5288eb11d42e38ada88eb317c2dc8c5a88e7017c030805c88e3005c85543058dea1bdc871968120ad09ee13d8195055a38cc18243838b9e19c2168c2d1070511be3a08f8e88cb1cb4393839288c71bdc326879f0d2a1c8c4ad9475110a168222ac14b0a9e14ca229c6570086153405440798ca6154c3ce8813090101d603c807483f307e42b842678a22099a089c113005910960738be8833f0384073819e87fb0b9c3258035067f018409487c11df5003619f8abe80030004006817887f71dfc3d743f78d8a28a21f7c0bf11650f963ec87cb0ed907660bf81d887af1a2c308868883b70f5c403419b83b6066a009c01315bd098e009826287c7004ca6a41ed802607b21edc01311750f3e00987c48303004c0c0439f80260e7a04cc01301310f1600995c2874b004cad5421b8026086a1cec0132999067e009819e834f004c0d340938026024a016c01300590e4e0098640870b052437b81a8870704147ef82df1f710b7616e8bd486db010c5ef43698e1612f2175d05d0981095632582ea834b069412a43478a262eea1a1c7f714e10cb622c8e6086570bb4822431f8bd23dda182c3ff1d5d0ad63828bbc855f0a24297428385da2da213dc3f11c4109ce0e0827306da299a139c28d05220d4c5084267821e13d211cc19712fd08de71b83f90372249211ac7fd2b9900a601490b283ef1fa430141f3851a0a3c258830283b7076c4c341c183e6070450082911d960a3414883db25f907ce0e08a01146610e42238a2f03e6292a0dec085037907ce14982912a750766009827d030a570c04c80e10275027e009809e83731cec0ca8841112625ac0dd86750eb605ac8d5417d886610bc352881682bb33d4182963e82130cb41c940ff8c2e2bc2068c6690c960b54343404996be474437f9200805f17042e585c71d2d00ae2da85af0efe1782013c5f70c562b9a009c48d01a2004a011c0a508490076329847e802700745458109004618c41658013148e0c0a009c1090026007454580230c620b2c24681f7004e1da42bf858308de11c417e84b309f600ac3e9964280571d840178da7002654d44b68a910bae112446a860103e629fa013ca47060d0076084802f002600744f7815d14aa05f4024857f155a271455b819d04e206fc41f88912c6a0abc522401d8026160c03f89ef003a03fc545401d8056008c013801d090e02144d3410980261034545810902bb1234a5d8748821312340dc810903ee0c94381410982122adc24681b90686057427d878882bb12343fb8049138a06e401782831b4e10e40ae8a608373004c0dc8a2303b207a60528b9083b3513c0dcc1b9148e10920dcc0130ffe166a0cdc7410f7d00be017819b03721234052804901fe246c4e241b98026) (ReplayFast.packedGroup 6 0xe4a244c7870725121e3338fbe88e7013c60344558a9e1564927445381b2545221bd215243e153490c421b84360fe46d744038d4600d21fac62506410fce2ac855728010f563b2876b00690f2e17982988757092c12e81408737314c21f8dda84ef09dc11143718f9e1f843744349a04a1b8485f433baac205ea0bac175274d0ce60c18098861f0f7c5f44305896615ac2c2429d85921f440a14261853a52ec13042e9818205f418d42e384e60b7e3fd82dd879e1ba216ac55508f509867e3826082eb05d49ee42d38ad600ac2ec42c98e561fe43d742bb843e0864004429f96962d0c38c8b4c853b31cc75342998c9237d2142c623059509867f88b2e84bf017c3348ee284b7054c078425588ba0eac0a9802c849b18b4191422f8d1a24ba116c38d06ee35da112d033080e20a20eac6950a7507262308db88387098c2d9406b809a070c0e4815303aa03bc10a806a84370fc41ff8dc083cb040cb10413b813204ea0eed1510e1907561398153009a0f14077407380ee01cc0044175a54647849e68175104e207c463886104aa4bf40ea86fb23c107562c593c682eb0bd40ba41c78c8e51920dbc2f30cd231020d9c559122e53ec00e417182e206cc9698553255506ce2a38549256505c656192d882d7133c26686a30b6101d632882988003000403a41618002196a0abc001038d02e600080b882a70004117414f80021c22093c001176d040e000856081f70004b0f40d980020582035c00100d502d6000822c80cf0004a9040638002086a02ec00102ad00d600087e2801300041304007801e001406c40018002001c000803508ee002402e80b51e2653ac1cd8f5909be1d3c0318067164a049c5b28f18816b000424380fb0bda17bc547852880bb054c031805d006a02d4021856480bb000401a805d0c9e194c34b8fa480bb06cc00080b5006a0024031852900ce3f3c23c88bd118620244648955029e017459284d71fde040c0b58720829f00d405a800100ce11e445e880903663f3c0048777029d054e0008f1302a6162478c416b8e9e137a0a9cf53006a0fd41a48f2a8207187430c84c300161242068c61d0e45000608180350082018cb0288c11296000425a8bff0366054c16f82d502d61564068416b806a192405a8171036e05ac8c4909f077e3fa20dbcf191e4e0efc7ac4171844a408c1df8fb282a700040d984b5016a00d402080632c0a23044a58649164a054c8c48f59044a05ae36d949682a7018c0a980d1006a01040319605118625543aa8ba90dea05aa068c035001203440b5947b035e075428e84f5211d05ae05a80350082018cb0288bf101a19240938681161a1b6c37b84dc81a3000425a80350082018cb0288c312aa231c41e88bd11ea1924004807f02d5000605a80350082018cb0288bf101a19240938009000244e436d86810e9e0344592913f0eaa421c0ea952682d7052c37a9485054e2cdc1b8845504ca56340cb884481a3018c16d81028003018c08180090002034402e82d5029f12a47e540d1800203443ef87cd016a13ec37385f30509034605a80350082018cb0288bf101a22f4404812702061b6c33f8fe901a2017459284d723121244586800b0c3a10da000c0b5006a01040319605117e23ac463883d117a2024093810300121b8c16d805d0592054c26b84910a12000408a81af2a5d040e01a8041020658140314103917e203405a803500c6049c3248edc816b00d400484b102061d3c0a7914128fe53acb40914f016a3e320a7c1030e9e00240318127095212c48838035029e453c1e58b2521160b7c5a995091fa6250c03388c50a9e2a7a0a7c1030e9e002425880350a9a1bd458694c500ce010c7e94103806a00240318649096217b42f884df1f1a3d042804035806a12bc0044035801212c401a4101a956526a053cddd053d00d63ef87cd0dda437487b86df21ba17cc00484a921a600d414290d8806b437400484a90a1a00d487e830517fe06cc81690f71e660ce434a8063024e0cf44a3861480d319b442e403589fa0024034810120fe018c59282df0952434c01a8f3321ee06cc86c87df0f9a17cc25880a721ba1b9c26b86db19a904061e5800880d300241e584fd006a3ccc0d990d9001241fca9384a921ee1d3c8698063164a12c4322812705be437434394770eed00d627e8069000e00e401a4069816202bc2724035a8fe13f4871814b001212a48698b2500d20f2c83f806305be0a1c2368807102a217c438825505763f141e983b920ad0026004810105c600d40818ee116f20022081c103006a04041f6848701f6254ca938ebd091254b2081c03500121d3c0818063164a100c76d864b01a23c144a2834910d20a62081c10107da1f343ed876c816b12f45864035816a04041f6848701f617b42f785d7006a59040a74035816a040400482e9006a0fb40b5886d10ce20940818171035e436c1ea41718f9a1f6ca6e410382020024174830f0bde17b424380fb0bae1e3405a83ed0f9a1f6c081855902e206bca6e417190da219c4128657006a0fcc86d8af329d605c47c2416b8bde17b424380fb0bae1e3405a810100120ba401a90fd060a195414e886512aa1c7c3aa806282071bd422940b5820202d427e816b09f20b740038f32816b121c07d80b5020200241748b79001204047bf81b705a500260048ec70202))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc632686b3291e5222365d3c523b24cbc08493488d1742fc4b1909481330a3404c465584e602622dfc303051e02622d7c65310250326004815f0191110622092488a934d7c0579248898300f48c5448188d2121a12dc0f3043e096a231c463172911c63658b9688c734cc67e8f391a5d05ae0b585ae88032e546978d3519fa34cc2078d2c802f005c0108400885b119c23493e28797130414d43878c920f2a017c387005d0b662a4865482130b6408441e583ca11c21e5c0370d150c5616d8314870f12041c340c9819210b2169c33708c50a1e20485b083b70a1c0ed41b987f206e2148c57505a509fe233827e80270a4400941098dba042212ac29304a908ce01b83ca805f08cc01785be8d071ae435d885c8387070c3139518892f1a0c1814401892e044a0dec40103791b9eac5967c8dcb10e456346e19a32307c5638d33172a084469646cb9a7a33fc79c8d408d930ab418045b58f9216d2362cc0d15b202145b846418c8253da35bc4b106110e1e1c38e588d5f0e4459443fd895e0c0a0f8d207282a4c541fe9436838751ac0f881c2892320142c284910ae51aa620985b08227044c27b40a5814a16c2338c7fd0ce11a965d5843b06f63582343c6871bfd1a8e631853186f630ca1bec5311942338c1be8af68d4317c419443e187c22be234dc45d05d614ea34bc127060508de138823681bf19a406f468b836e1df2188c41b06211a0628d80268ce719cc2b94063855a041403145f18d020dba2edc303004d0cae2238b57065617c21b9c3770876176c5b983731ac9176e1c685da8d1349b494a92a1233a1b8493146879b020dec72a41c3aa3251ac31781c28d073b24259468188123b22124c2510492088a33ac2ad0209026604c95a68cdf454443784d08cbf0dec6c3465b81620b92089c111022508762f08f0103a209da10bc21d042e002215cc121057117ee2b585fa8cb347fc8e691dd237e218c8fa4549971e4fe42a494068cab50dc9ff854d285919063db91e70a9247ba31ed1510e1a10c4217870b1dfd16362c6929e8b7f31ec2df8c76875b0eb470842898cfe0a2231dc01718090eb61d68e8289231f443ec849087670ecc0ee81708c6f12c430745b58fa21f643ee849083bb0774b3e448f9bfe123c6c0430d9bfe0c346304455876a1aba223cb752a964b3c2a692ae84c7098c2da4445967a54d221bc43708aa2d54925443988722b1462743e587ca1114713844b18a11116223844518f518c615595a28c57010401b919c8c53091c2eb46038c06329a30ac3070bdf52ec2b143b5a91e11f217dc2730ff617ba14cc3b505f503fe23e80ff053118463278af129e1180e5f2894482a7054c077460198b637e421d8de08bf7053c29e40638306018a0bbc1fb02ed17de11080f28beb1eac01a45c580ba409a27cc6a9199d00be01785c509f117ce6f68e050876319a2f8cad7166917be1e786e68bdb0834922820b242908361068207255912e612784b88acf14942b344c3808255da25ed4bb0095058ea5d823082bf057c0b1439b93a20e6c51a4171897a05c42ab84c28b9f1f743e7876c8807100c26843fb87f617822d3ce7d0b9e169a201c69f0805178e2ce853e8bb732c41bd8c948b9f39f42a28555286d16b61238bbe86ef16b41bb838d160510b621685cd90fa0eba2e4c5cd0d41170e5df82472d3116b62d68c528b7b32d4660843d19b516ee05880a686330a440b3967d063200b22dcc24b044516ce6bd8e4106f637e2298c5310c7916c6523804a8b5b2c0c1b98c3486ef2c0c1bb8c308b4f501c2ab93fe8b37318c7008e551eda39722c4cdeb175619fc5d3419987f206622b3c2650acd06ce02081b28af3156457543db8e9a0f6a2b0c2612cf115762ae856088e70d3c239426b84d652fa1c1c7fd07050db6130836c81a70994069457184ca4202172c03705c90a263f686e4816f0a2405b4567832e2eb20f1c64f03c50ae632482b88acb380c70287191bf1158e2f1865888cb119469343c584e60f1413b454b91361ab2261c54b09864ff20b1c1630011158608282d91da5074e0e995d92935157616b81048a8f09cc04c410980be19a408444b7896e208229dc53b15a6112421d8cbc8a77305453a8c0e8a6715fc20b452f8f6a0fee1fd85d8803f259c00f81f48a5309c45e444b7896e375462784431c0912f66db84bd2a9a05c209fc5f5027d147e06c8160827f04fc2e285c718cd0256acc80950b26042c0c04491892200d2286c2ad020a01bc50b80728a132e645c98b9f1eda2dba1f2c3e51a45140e07080e700590196130806488cb30ac2248d5087cb3fe46a542b9807a0ae20ebc5031725029e01d80a6833f075c0cf88b6858b1b24365846507c9019e15682c5020a019a281c16f18391406323825e89fb4764170932e887310e42228c4488eb11d47278e3f0b82318227cc5b918f1097e170825e89eb197ca784441866e48b200cc31d0636189400c80f6830309f40c0953c876b0c941da8dd50882381210dd65b04362a245e4421b843659420c4c131031113ce0ca8e172c5513662ac84d8812b0254ad044ef8fda1d7a0c4c12d00ba024a0c0c1890301139626783ef809a0fba1f1c0e107c5137e0a980f489bb092c12e813889af019c09344cf826a04bc00444cd8e8a10340a144c38aaa05c225ec1710ab236da248c4ef0e96) (ReplayFast.packedGroup 6 0x577439780010cee0e720e6c3010b61026e04d9595039a56f428c86b7131107362ea83c10f69026e1e185d50f6900ee01d8ff7013506eeb3895d91875068e8e791c50f3e47420d0c7cf0fae1ec20ccc6db08a9063e37a800f0006153429a847e831b167c28f417f8dee052419d4095941a52ec04a417d8e721dcc29291d5120e242448989350476539a0b5c5b1028105a6138891d0375059e5b68b7f087e2dea086c45f1305042634a83168207355c1f88ba481f703ec6ff826f17c103ee13a852881cf039c1bd8bc681cf014ca5d84231a0503861e683c7039a0e22064c64d1112222c442894b0c42256c35586790e3d0286a5d8aec813700ec14d409198662b741bc8c4e80ef1fbc11b407389f23222032c70128124fbc958938326be11ac34e841b0709016625e801b8826016400d813c80bb09e411481830316043200dc01b077a0c0c156805904c20d6c27d840900a6146c23140598036017402c827300a6019413c89e080cb01342c981410672137a02ec05900360ef4204804d00a603ac194863b092e0a14aaf4059803604bc09a805d077a09cc0268053060601641f78073005a140c1c44059825e04d402e804d00a603ac0c6402f8122380a015c281021e14540a0401b80ee0194064802f003602843da80e101ce565414984130812014c10c85d30e1a16140d38103060617c433982ca803701dc09e806500ee03240178409003600acb108303092e0b2c02887068057014c3da85b7007e0e542098409059a0fb404d832901c60d4c50b82ad0b0a0fec2ec84950fca1ac401580fb0632557c02c864300a61e6c084816700a652ec3438e5b1b7e06645f1416780a652ec1d69585124a224c5f983d91b8d04267188bd713f502661f38d5680370a0404c801b02120d4a050c27902cd00be064807700ca00bc0504167a06a088a050d4bb0526104c20483ed00a60454181813d142e164c15685f103ca07d416583990c4618b413081690c72068c050850302ce12420b4c303081204f42c98a1703ca0b2c317862d050205a411e8527084a181c12a878b09ad05a62c9813d09be014424b402f882610241f686a1027a038c149809f06a60424140816902d652ec25b839500a6045402283990d62131c2f0958b005e16d40f886df0f3e18cc72d8e9d0332374a0b5ca17022a01141cc86b10bc20a0c01786e702d505a6a5d81150346512c2cd41098b2604f4194809b02fe143412a862d2d61028613080a081f70a4425940c980ca0f3205cc4b9017212e407d40998ffa1dec3d740778212026403283030a3604d40978065079a057c130841308120ab427d8053022a12ac238816900b201dc19580c903b905a614782cb0a0618b43178817075e25ec1d941098812026409a812f00ca0c0c1478353079a057c06480770749026628d80988143142423283e51e7230646838cfa81330194209840906064834130805309f60ab4231406581420a841d88099142e0ba42c583b10132164c50b828d05ee028420982a10212040c281816909a601940be823d0966181c2fd417d80a60c12084ca17085e52ec08a82610342061404a810902de399c51a409981420ec4150804f0132030418d80f5027f07bc0be409987da0a34050804f08260a841d8858b05ee07440c7851b030a52ec04c8135025e13ec0678053027e03842c283e3034e1264502413f84c20f9404a813f068617f40b78f5a831f1ed4a9d8605054a133c0c781852976026427d8053039e02542fe89aa83a304d408a81a10212030418d82e9049e07bc26f41098d121b2c2ac933527c2478c9a8810927bd025613080951839073e07081a70b090686a5d8098833f15bc2294187a97606020c2c26100a652ec193418184c20ea2050c3df17d2102420983b1054204f4050851b00a6098420040a187be014c3da95170b6e0282085c26103ae0dec5c6816f182d028613086e0813309840c0408d8c0a0fea029c185039e014c04680990215014e0508053020a0ab418381d1030b014c046825304ee03ac0b1805304b2104448240a38aa64b12029c0a300a505fe50b86968277586c314410d8a8e085a029c08d030e014a085c08d1b2e0f7c085810d0789014e126808d01d6014c0b1409981d6058a029c08d04fa104402982ff013206140bf81d90276068408180eb07dd0266046827d033d014e208808d05fe0c241cf805302fe098c04c81a10a05098e046817f030a098c2728099813216fa131c08d01d61952126c30f011907ce3c081c58ffa1eba0bac273048e0934131408da976012c04680a30a4504e634a86f0811b028c046412789365232046c08d02c502568248c28811b09f420882ff012a04e42088309009e03d406180c104fa0c1c156810509be071412784ab025e15f409b95330b020b340d7811503e60ee415a842f0056176423a82610cb202344138945024e1984372817516b64f620f9c04f01ea030c13e82ad020a137c12782610792150401585d902e234b209cc13902c506068218d3e827309f409c810d021604f447381f308220602141d42723f2502c14193088e0f188caaf45b5a40a4c4ca0982832869068e97c93d123b60a0c9e54127855a04140d19531024d04fe09f8d2e8ae716d42b947058dba333a381c3650e031c04a03864d28091c0632287008d971b2c9e347018c8e502237fc7cf2be5)) (q (ReplayFast.packedGroup 6 0x85c2f980910e221cbc300816f159e2df440d8047023610ec1ff96af1bc60f6c3a680b50d49046e3728091044e064c6f58711042e17cc30080ed159e206c02382a116fa05bc394872f04ca09cc6ea827103be2eac0ad82bf057a0e741c98d690d7e046c093830d0b8e0642093c74d0ffa08d401a81270d9e12720c8cb811246212c10780cf06b5046e6ea82270c0237ac07681af042e17cc6fd811b0321056e1388bab1baa024411381931bd61c4410b85f30c0203b4567881b16fa0fac0d28c0b02b616dc0d6415b9d7257740ad41ad9bd637ec113860102de06bc10b85f311fe14940c8cdfd046a16120adc3eb1bf60fa41278d690d7e046c6fe877f0bea1ad208dc4570b820642076c7ed0fe209c45d54047832606bc0238ba7044e085c2f9860102de37ac397871104ca09cc22f80ed08761fc41c696af1756378c3fd83cf0e9a52340d683eb006a02d41d3877f0926186c2b940ed832606bc02382270c0205bc3888deb04ca09c45d585890fda5abc6fd948d07764a42048c193047e52ec37282170be603b40ad8589035e011c5d58ba7044a02446f587ed212e375422b82771ad206f435f8dfb0e72046c67a40918122089a112c38d0159056e1508ba3044a0f1c0ad83530556173211fc6e5047e09d45d14277842e17cc3b781c5010509d615086310da508fe113823f012310ec048423f84e2009a112c27305422e8c2b483c706b6056c1d24091842e17cc6ea809116560b8c0b440919baa1b94a5d8bab004602420dec5750105064e10b829d0be506463bc85e7114d05a61c88baa81230e345d3408381f60c3410b85f30a5e1fe43da85b71bd617fc491884b0ff62eac3f28601010610241438ba7071a37546278bc9047a077c1c78a49296e2cba041c2170be61ed42db8deb0bfe248c4258921113e24944b5884101062eac372838d174e08fc3528090810737ac10b85f30f6a16dc30086e5087229a46ea8c4f1792077c0b78a49019e06f4597823f174e1624023835919ea05a4aef87bd1bf6064c0c88083291a089421541bd8dca06f43698ba684e309c428c821705f617ca138c19b1bd6085c2f9823d05f502b640d8195033637ac39d81af0436313c6ea845714ca29a410b85f30fda09c411a8dfd0c022b3c38d87150816034c42085c10ef2179c0ef8457109a245449a8a492b3a1af435c86bb015a5742138c81b033637ac3f68195035e086c627830d0f7218020cdc2170be615fc18682c9042e17cc3bf848d042e17cc3bf8dfd1baa15ec30084cd1bf6066c40d42638ff20b7211ec2170be609cc16f823c84ab085c17185f2847b35a411e830d0fde13ec37282a104aa014c5e482371036102471b892110fe14445dc8df7055a233c1fb425597560936b318b2e847f0a847b58409078e056c02990270da508f65d5830d0fde1d3c5328c4f14d213ec10b8439174e162411e802700a62f240238e3705122494490864d12d6238427787370e6a527c34986010f7208fcac885111bed08f63a78589061a13ec0c58053004d062e3a78bc9008e062a113c091189e52ec2988baa842f085c2718c4e842f11241a2408985c20222054c6f7015104d66d48ca71b96597427090da82031944130810106d901ae334836d10c2203442f886b0cae0b3c130852d1f4e122a006d39b00d64e7403192ef27360b9c3258261044e4e24006938f14563bea006c00d00c64bbc9cd8261044e4e2410b8134844f0034113849f271e04a425191d0801b018c977939b05ce00349c2422780c64bbc9cd82e7044e4e14006939c844f089c25791d0844f018c977939b04c214e4113423b80c22f6a10bc64b05da180a06ec47d01ba2302035c6dd2739018e035823b047a47440319235042e4dac08f82ef15d908ee08a939b049a4e1411d82a9042e561c1e4424da73a193c11e91d100c648d410b936b05ea2d3c00582e5069a4dda11ec06b0b6104d625691d080d70a8410b936b04c232149bb4063a73a085c9b58063297604d4150806a826b018ca5d939d042e4dac09a823d273504d6031824d025e04d410b805320e203ac2e283c8849b085c9b580630b624744177826129764e749c78a170dbe3234075834f085e2dcc9bb423ba9764e7410b936b00d74ddc13084611a4a1b749cd4063842e4dac11d82a1069e4d0c9bb846100c64c9416b898c80c708ec9bb821726d60f24150907100c601ac8e882ef2b4621bc01382e30a7501ae035952e847b0bc40f6423b842e0f249bb80f30bee11cc3da8853053108ce2ce8bbe842f085c9cd42298c9e115210bc1f523a20ef49478033273a191410b938509564e3c19f822789424e2210bd39d03ea47441de928f0066085636e864504c208cc30b845483eb0bf42d841f185fa0a1c16140dd815e21dc416894b1b6203742218c3a83df0bf400d41ed84c21b020b1c163070107964c5841b10f222b422841dd88fa25d426041d9808200f490f4161880600940b041d782522d220e8c0b113d65764ae741cfa8ea22a20c5c75d1c6d03b63e4880081cb094c2dc406788be0f0403386148137565428c8001ab2a146c13984a50ffa000430585d50f6a1cbc11582270f66577475c839d0cee026c340959481370b040f680ed1d61000604d85d500021ed41e1835a8003026caca860b0baa1b440c582730ffa08540728063005a28643da86ff0f66) (ReplayFast.packedGroup 6 0x33407685f9253a053c1724057877e0ef4021919d00ae197413092130062047c08e84832531047632681d30dba4a8208bc3bd2426467401883bf00860ec493f86f71ee23dd4130864d00f2077445e88c7110a20c41d1800f029a001c0a895cf022e0474b03419f8e4655943be419b88ce06a40a285428327476419b91bc8323469c8e7920b036647b205cc2490171063e150853a8317052437b967e831353fc0e7844e8307052437b885a82eb087c0cf82ba82d303c412d80bd033d056e000818881db1de4076414f8ca6063a0a1c649194d049e235842c81ff191407f412387f213ca088c8730cdd040e28986cd100613c427b834704ba04440a784030ada4572070c41305390176075805c812f104c162406f814a1372028c2970b3a18d406385430b2a0362021d2dd25be014495980430952018c8d4404381c24ae496f805125664b2c04b806f25ba497c36d8042812f040c96f92cb012e46a4086c6df03ad040e02880a50965038625891a900a24acc96f806325b902b632480ac80a3014425791a880a30144094810280a34b74070921f00a2098425092b90a72187c92f40e1a5ba038496f410389564b2a070c33125721b7408f80cf00fe025c24f813d169102b65a7800b05c9025e96f809723524b747d880ac81bb1974ac140ad80c64aca04bc4a72572025c037925f25664b7436a80438086192c13082e7079502a60ec80dc80df01bc0528a471d6101be03784af2565025e25686ea80df098496e8649012e4b2c96f86dd00de0764099834f24fa5b1c4a3947510d60c5493482f90ac501be96e92df0dba1924130847d08aa22fc30b880d0d0a0bc416d929324d201bc0f84097a5be4b74371864904c202a490f81d90246115427a86950d26135404b40a989f61bac96e86e30c9209841a7927d2d8e251ca3a886b062a49a417c80a5004d025e96086b124f901f6030900d2cb901b6090850080d7361c1bc8e0480cf4dd43ce937080c700dc10a402dabaa59d42954001819e0dc4086802d012e000402680010bee040a000c103019e04340168097024e09741258001054218140b5400180a600044f0404d8542009a000c24b024e1f3c110863706e2049c03380010442033c086802d012e433c197804d00da018c03587a11d9e056c7664063a19e041422e8063208e09841ae841b015a03ac673406d819e04340168143012d01ae0268371024e0004067810d005a025c867832f020a1e84035901f04c20f841ae80eb19ed01ae3d0808f0aa6194c01b80a8809b033c086802d012e433c1978371020a117c827902504c20d741de907707a601b40758ce4805b049c086808f06e2019c08282ad04b2117412e87cf0496013414a82730236062c07084130d5215dc0ba8169044200040c1860f0b7a01aca8c81c30c6a030ca65802d09ce01f2035c08f020a190403582d882d3043404782950316038435481750826049c03381690d3618140d04175820a3b5c03590be82d305a4070838903161aa412e824b0282568a070c295031605a408282ad08be105c1818169024e1f3c12580e113c618da070c1690316117c20b81270f9e092c31b8067021a0a54067832f044203841108169052a049c067810d065e019c3eb825313c20a8c1a981c52d3605d42ef418b852a033c086832f00ce0f1a0b4c581024f040c11080670f9e0fea081c10d011e049c067810316f2025a081c3710206009c0aec2a11d61056e082845d02b5040e0a190cf019e04341978067020a1f5c22e87cf077a1ec408190a120ee408482587a102b70d7420d8d668207433c082845f02b60f4c081835d208e40943d081c882b7413c4b1901e8207014c22f81031aa9050e8679039077a42444b190b8824f0b3408d83bd0b62157208dc2cd0b620baa086c10d06e2009c255810d04ba092c0b5410d821a0ef408282ad07f9043625795f50209034e8bf879f22f1019e1e18066815b11746b2944d1abd022e49d894328ea209418b80030115019e08d80ad0fae1f3c2d88067004d02b608d81630236014c056810d07821f740a182d1022a041422e80eb0a76034c46e8fbd1dae5af459040ad8236014c1e0811502c60c9407588dd01a602b208dc3c10d920412076c1e72c01034e098812d0b8a19d40e6405d861e0f7c473805c816b4feca048551256102b60828fb91da65af424540918ca61c8a042c3ab0035020e05780390292081c2038cc8808f1e7c0f2403f84aa089c023843b175600fc5e480530499011e6ea803f1782014c595825502d100fe113803f0876020a01fc047007e102413880ad1755020e3728083008e00fc2098deb01da102440d82a11baa2cac042830d046e0e4427d86eb17550216023803f0812206c0ca845907da089c10b85f3046a379430080d301fa3582041c047007e102411394bb17561a94056403f808e0fb40d78227007e206c20b8195033610ec041830d0fee1ee46f04083808e06bc299803f974e00fc113843b07162caca5d838d175500fe10b85f3010a00fc0238271081a16246f580ed035e0fb4113826501220c3411e80b51bf6125437e818b0e22020a05ac15d03fe12141cc86fc8123011c1f68227042e17cc11a86011bfa15d46fd87390acd02161388bab008e10346f580ed174e0fb41138b2f010a1e0c6fd8575061a577c3004047832637ac076822704ca))) (q (q (ReplayFast.packedGroup 6 0x1e7c0038005007a000c1da86128007000c1de84a51ccd000e00383bf077a010c02b879f00420014034854d007a000c25a82610c9a07d4b37847d0d1a1a5445e88c7118622fc404882712aa203438f808524e249e48cc867f026a02b2042c477077e0ef406686dd088e17e42a240698c9a1c8cab288de800b0ef41d8800524220efc021805704c201a4051920e800f001c1de80050b164852003c58b0042000c25a8005077e0ef402180570f3e098432683b107da4a04957808725521b6c3098947129e25444a68885105e255438f80c70b6e032495284a9233e00c40908b63010a1404003820302460812064c64d0db6184c4a689550e3e1d443a98723129220344a388f5110a0a2c7be8f7908d2199c549949f0d1e1a4449b88b11206156c0aa88db0742567429b82db063d031e11587b5041a319a043c3bd255e07d48cf8331094a4a92034c069000502160908031104e20c4043800b294501a61d885c280430efc1de804307621bdc010858b2501008630e8261077e0ef4021864d00ae1e7c1d880050dee484401086b2800700141df83bd0086015c3cf82610c9a0ec42c580030c3a1bdc3599211250200864a7803d14dd000e1de80050b160efc02180570f3e098432680030e4625844ae88c512961acc349921711be4a9a001c3bd077e010c02b879f000a162c00185b70aa608ac3da85ed18cd000e1de858b00064a9c95e81f500c64682001c3bd000a162c1df804300ae1e7c130864d076211ac34986b3128e253c4178003242a4a04058828b0042527c8cf8661095225e4952806924c9000e1df83bd0086015c3cf82610d26000c01e966e80070efc1de80430c9a015c3cf82610d261acc4a388c9097e00141d892110006486a010c03105650016002865d232d002636e8bd2800b00842db8009077e0ef402180570f3e098432683b1000a02140638c3b0146253c94088c50df607d48cd40c79eca49ac939800324dd001602783b1077e0d3c02a82a51a6a1894a8b83208007119c37b828b0f3e193434989eb0192527c4a3894d0cc6199446489550e461c7c2a687530cfa19e407f8003000a0564262834108b2107c82c859881471e7c32686951876251c039d475110a01ca042d28b257a49e420d81d480e71bdc2d04021877e00241de805704c20ec42c5802080ab0d3c239966103de536a010c7b500861e7c69a82a1069e334c11680430f3e1ed469a82a119a63974a5d8b4d00424a04935928506ea078a010c0430f3e1ed472e94bb169a184c4a689551a6a0a84669864d0dee1c7c3a7838b0ac900261df83bd0086015c3cf858b001200843da807300aa1b7c3758e5c80ab028c9544021801200842ce80af0186013c1df83bd0086015c3cf805505420bf404280f080ab030c2ce82970c6a4574a6b869f0c4a13aca6c80eb00aa13b406385d702060df2063d535004d02bea6b80c3009e550407785d90542043c140816a80430ec407680c309d610c400480210b160efc1de804300ae1e7c13080af0d2a0b4c20d80c725861b7c6f695351bd1031e021864d12ca236c36f8ddf111102be2c580430f3e49bc93a854d1c8634b4a9a82a10b9100261df83bd0086008437b828b076203b42c584b500ae1e7c130864d07da02bc2db800905a61c8c9378f6312b6119c44288f500a249d446d83a1066659542c3959d29ae531c48a84e70d1a224c938885d0cda58d2004c3bd077e098402b83b101da0084057804301ba15340048f6300a249d2004c3bf077a010c06e854d08ce030c1308057076203b401080af0dee0a2c2c5804f0c9a0a3434a841b02260a5c2ce863529ae031c8ae85430336139c0d3859502ca0024082866d1f01044e1df83bd0086015c3cf82610c9a129495a84470cce1b7473240dd877a0efc1308057076203b401080af0b16010c326808f24de1a5420d84a500a24a9495590990cce111a057c58b00861e7c3da807302e218f4057926f083637b2057c55324ee106c68b82a1197a12c496a82f3234901ce3cf8e428043162c1df83bd0086015c3cf826107624a040108073015e1ed472140af877a0efc1d8858b2502098402180570f3e008403980ed24d61a547b480af00a24a1a057c3b1077a0efc02180570f3e098437a81170dba4a2a039cf69008609042a9805125110086076926b0b164a04061804f008619341468c3b128e253c40488c500e609042a99289052e1674038862d0d3e535c941839902261354078802119ae0a84163926080e7162c94080430c9a11e202bc261077e0ef402183b100ae07d40399299254202bc06e9294822f19342a5872281db0d3c35385ad064102be8ce927f0dee0a2c31580af0d1a1a54a63926d048e0d3c19040af8c9a02bc0cc929a815f119c32682f30dba129494b86672bfe050a039c3bd03ea467403982a1254202bc0319294815f12ac95086dd05e61bac66740738d2611ac0fa83bf077a010c1d8927f0dee0a2c130864d00e60b3417b926325421b742c740738d2611ac8ce864d29f24a54950862b10a208a4b3788bd0daa1e3442e867b00e5015e0fa805680d311a40344057877a02bc02b9294815f0ef490980ed24da02bc8ce83bf00860984326811f05c903b61de9213233a015c94a8117077e0ef402183b124fe0984326811f01da196c94c40ed823e1bdc0188079253e0c2c32684b50d4e) (ReplayFast.packedGroup 6 0x464a015c58b077e07d401591e30c9a003476c800307da4764a4488bd118e230c45f883d12aa015a015c00d03ea000c01c802b0dee19343cf80410092162c8c88207069a019c0f28557237a47a4119813523c90126001802b001a1bdc3cf8041007207d402481fb0416162c04e91e8808301042ac801c813b02a404791bd0326060c8f280510b3a02ba024c02b0f3e00e400681f5000606cc2c5808f009201a48de81930123106c0a64069809e0ec41df8055069e00140548625054a10cc10f9451200a1f4c0c640498f3e193400681f500060ec48f4855705a646f407680fe805700e4001800d029207d41d883bf077a0124064858b009e47bc020864f00d207ec1059207012202a48e186950b4a59bc45e88c10f1a51d44a5809d23ee1674015860c8153013c1a7962c81230c9419b80f50182470a034d1ef0c9e05242618555240e169445e888507461bcc13085a5118e22bc0348451048e1e3429e85750bad01a678485a51a16311446382a100ba22bc6598b2b07161132024d195040e0d342c591ef0152470c32785170cd6481c058823323ed00e6001800d029207d41d883bf077a01240488069240202cc8ca8039040e05ec41c88c311be162c8f740b383ea0efc7838f0b000600340a483ed01920e8c44788c711fa595405991c300aa197457791ee816705241d1888910ee223441d83370d2a3afc084817902f6051c05982650471032600681f5077e106420d8005238501a61de83bf03ea024400680030c9a1e7c03380688123162c5ab40698f3e19341df81f507620124006800305a61c8c4ad8961110a231470a9489083201a42c5919080d307d4002858b237900161df800480cf00e4103817e800b001402a400d87620efc0fa80030122019c0349399239e162c9c1800d0c8e15643be88bd11ea231c41e88c312aa03249c88809006618140aa80d1028a54543798b0d003a1d3c3c685850bc206bc0bb40d1898634540fd81af07f61dac2c240c98066052c1539485166e161c0fd878d0c0a1772034c58b07620efc00680d10f3e07d400180c920d24e042ac8059020648cc1a6806882074e04006879f08e6041c9a040c987620efc00680d103ea000c08191c71d9e032402c91c7001a1e7c23991b9020f0cdc09c40c98ab21e7c0648069231d040e1d883bf001a03443cf864d00ce02440fa80030206023c083874f00b2053c36e815926fa0584918811f16920b8c14f41618dba0bcc047847300a251c43568949101a1294653937882b3053c3cf85510dea287c08b92310d2a11cc99f414f866e0d3499f84732461041e1d883bf001a03443cf864d04c20bcc36e83d7128224fc4aa894b0e3e18745e94103800600cc1d883bf001a03443cf810281a302441d883bf001a07d40019373238a162c0688667094a4dba068d36d0ab200cc9ba864d180211fa033c3b1077e003400187b501a2019c9b885571c85040e3238559033e11fc30c8c0081a30efc3da83b1001a000c06893950f3e162c721855926fd03461d883bf001a1ed400185570f42390a048c09107620efc00681f50006162c9c0814f096500ae02794d7018600ac077409187620efc00680030ab211dc0fa84b3006202449cc91cf070e4c8a048c6eb001a522446189550ab20d940208091271651247204091801a018c0d191c90db60342038c5e3004a01c202bc5590dee02443c7964d0fce2214661873b0a3a06540d982651c2a077c02b8467019a477c08381bf085220fc081833c819b06cc28e8265110a38540ef8cc30dee052414585590082119c08384290d2a217402d80cd0cc60cb202dc05b0166201a083c73b08b206540a4828b0082119c45188a51142224c4b5824312722f0c3fa81070cc61b5c34783670d8d01ee0ef87a9042601ec4be840700b6090a0aac55f0ad659749c341518db604a412f85f1265d053e323937b238e5124019812904be17c4990414d880a38520a1c8851c2904d61a68693016253b4aec843482470bcc0f6411d85ee517a089c337083602ec08440d181a2184202bc55900ad043e19893ba802b20f44188173002a020406b41038cc6591a07fc57902fe1bdc019872323da47948f5895d0d26252c2b040dd8dee5602054c64f0151033626489710fe903268c7834d239d031e3268653278d011e9f29353008e48f2056c38b0d5d028e9208207277d021e0f585ab0a0a5162034c0690c3a1bc2042c2070072052437b841b211a05ea02bc65302921bdc62340438692041200ec5af003900de1d581ee804316742658160800f191c0034003877a07d400191a70b164ac401b92db00424b241df80430c8e399c094833f04be4adc933803185ee0dba010c4ab00420ef40fa8003234e4b6c95183b1251a0efc02192b100620c94150834f24f60bcc20d8057257e044465a8fa10a9a154c968805125ad015e93d841b0086191c37b82af0cce129495b4031877a07d400191a7256200dc1df804325b6191c02b82f70062499a02bc3bd000607d48d392db04c20bcc6444031836e11f2010c3bf077a010c00192db0c8e07d48d38fa1243a00c4179811f0042016402b8605094a4adc030823b1e3a207436a88092d4a148202bd21d2546010c96b87b504561e84560402184c21bac09e8e67160e0a8457a40078f42154c0cf4005869e0fd2001c3bf077a010c326826100ae)) (q (ReplayFast.packedGroup 6 0x17649b48421066a0ae2031c2610129016e02d8037077e00a41de822b0b165024001801d24ae081c015800d02920a2c1d8943b0e06130c2a7943300c60054119808726d2214c5f4841b066a2bf200ad40908ce495c01994230162005446386fa80c70efc01b802b0052047c92b405b806e0efc01483bd0456162ca048003003a495c103802b001a0524192943b0e06130c2a79433057250ac08f940908ce495c02d84a50466505c9b480610105016ea0492570cb6508a014c037003a00ac001800d02920a2c1d883bf07da00a4255805b00d201b4031847326d2214c20d80790542502423384fb230a00cca1d870305e6130c65d8ae90a9e1554252812528661084a1c941700a232dca1184e9017601f203cc3bf006e018c239936900d2016c01484ab009e000c0158033001a05245fc80f1284602f403c82cd05ee4cf4a1d805f01bd01e6a04918529b21c0c31384c30a9e1554a198175287101b6034805b006e0efc01484ab2812119c27d804f230a0074001802b006600340a4828b0762104c20a943b0e06130c2a7855528661084a1c80510276087ca11800526d2106c03694d90c4e05a4097817480db02ec19280eb29fe21ec179881516fe0204574406980b60efc01b918500d252ec0f7837680d3007400683bf006e02a49b4841b00b6013c8c2802b076203bc07980bf017a0a840ab886f0d89018e1df8037230a07d402c405b806e0efc01484fb003a003400183b103f6082c054842128724da420d805b0bc202343fd806300d203cc1cd8053021501a601b83bf230a000c006802b005212aca0484fb003a082c210943903f602a49b4841b0762016c2f0808d0ff6018c2a7943300a2508c3c681f5064a0a840c480ad287601641798ae880c737bc6eb8261071a34341508cb480b7091ca9d85dc8053013c1df8037230a00740fa83b1005207ec0548057085e091412782510282054a02bc1fb007d00a61df80370b16502400e8003001a052423d8057000a00a420d936880af00dc1df80570b165024001854f28664614034863c80af0efc01b801d000600340a4943904160b542c5940880530efc01b942b005604a48c2943b0dd613fc1798b2d03de00a201bc58b006d01560508af4807307bca5d8122806f015c13083bf006e433c239834f03de52ec4e3403780720074015800d07620efc02d8187006e015c1df83b1001a00ac00e803900b604bca5d81f50542247c02a82f30e090156a03936700aa5084088803e80b7098458082a115da0bcca039367083601545958111284100de01c802b077e1bac01b8b49021a39ea01bc6eb003a07d41d883bf051a00dc50b842f0462027c01f4057807200740158003077e162c3818057040e098406d882b10622034463895112ea501c2b0861716b500e601583bf023e162c01c8057a496018c92a4039822a11cc027858b005604a400e8003001a05241df83bd0e0600e48bf9429280e4d9c02a9421018603bc0fd84c30b4e0144585405590a221d4089403980560efc2c5811508e60074001800d0072018c9b040398e0604a401c8055094a018c9fa405580c64f9a01cc69508361b741798119024a04a4130803308d20184653893b011651d440480b70362044c1898dcb08b60d841b5402995d252ec65c401d803a0efc9ef802927924f84031802a80530efc00e93e1094200a432293de80530efc00e93cf00560efc00e8003006612ac9ef833f27a90076001800d0056162c063801d00524f14001800d005600e42c580c7003a00a40198055277e1b6c036932f067e17c49dd4055894a043a024c2e1038d00a60a48559098607ec014401d8b1600e4015800d00064f1c4b993c70ab2119c86190c7018e1bdc01981492912136426188bd036a06c4586801d110a1f9c03d8e14807300ac001803900924f740198647095612849e9833f2799012601c923b2186431c00686f7000600ac019814905164f1c06384670ab24f740cf877d0366147458687e7117a07ec0da81b10ea222140548e1522764d3c0ef805b29921a64331827e8073162c326800d0dee000c02485590072015c9e28003005600cc9df807900a9012602481fb0c9a003437b802b000600a49e280b300ae02bc9df8079800600ac019815080af1a5404e40298dee00cc03c8029003a015c3c6966d217500a60148056816748dc0549348815f1934019802900ae01549e240578c9a1bdc019801d29122c343cb878f117a033445f4055a7760cfc9df4049815e012434a80550c9a003437b8003005600cc0a4828b03ea0dfc059816d02fe155c2c593c500ae4f0a059c00303ea0034015803300921a54057837f00aa193437b814905161e7425093c5277e4f0c36d80b30aa2015e9e0856b00e24ef40188057265d02ce001802b006600340a481f52b0205ec1e88837023a203499784fd1b5502be255864d00921a5402a800d0dee02769e2802b001a0a2c17986dd094a12049dd405788d602eca684055801a06cc0014049801a000c0d98003005600cc0068149007205ec41a88851c2a10642c59237000a4d2201cc003077e0ef42ab85510b161634047923726924f0402a80a9069e1894313900502e900ae00681f500060efc015920b23c200e48e0841b1c2a223446294890b1647b201cc1f50056478400183b1077e0ef401c858b032100e60fd82070152) (q (ReplayFast.packedGroup 6 0x640208011000a05fc39181fb12b602a444288f526b6385421f86dd022e1a34a3894c7018617e42c382b126b100463cf864d0dee0cdc20d86951c2a01cc444894712b621dc356871f021219e40088384800b000c012816f03f6162c0158015001a1bdc00e80090f3e0064020808f000e013c1df800505421b74179802901de02fc05e8157170e11145c54029a976014c5c34005800a162c00180150aa200ac00686f7003a00243cf801900824d6431e802502de07ec0478007077e03cc02981ef05e6059a012c005000600542c5802b001a1bdc00e80090f3e0064020803300420efc012935b0052018c15086dd05e6304c2228c14805300142c58003002a1544015800d0dee0074004879f003201049ac808f0c9a001c1458029054203ac36e82f300aa04a49ab84a500a24d4c0939471090d00a6002858b000600542a8802b001a1bdc00e80090f3e00640209359011e001c02783bf0052095c01c825a8053001c10f82190b16000c00a800d0dee0074004879f0082023c02782bb02ea055c06c856f0c4e14fc07b85d108261612012c79f066e0242002c007076202a4002834f027d006600f801880431e7c3268557041605fa00fc01d002a00243cf800d0dee010400140198b16007400a8009000e003400180191c2a22244a588ab10ee1e7c3268261029a07ec054844f26ba1a54356837b062500662c58007003a003420c841b000a4d72004c58b002a003400180090196003400a86f7003a000c0208443036500261df8703000e003400a86f70516000c1de940500423854446888b00120fcc05a801f004a030c00c85f927ca1a3433384690c410096001802b006600340a4828b27de11ac40a805f00c24ce401893e4803f0ef41df80b5002a000c1f9800d0042385444688d10056004405580250052086400f93e50cce372c1c2868d09760a5c9f7401f876200642b593ef06d202ec219801e8053013c05480f50c7a0a841798c0c804b013c0fd816f015203d4077863d0542014c1798b7e8013000c00a800d000e008470a8885111a20eca02808f077e1c0c027801d005600cc0a481f5001205ec05581fb00b203ba010c01d001a106420d801f800a4d7a004d0f521e21bdc0198149106a256c0bd8179028e30fc391964d03f608040d88e150f221e642258751015222249af887706220c5c36185a2800f003400a86f7003a000c015803302920a2c1df858b0e0600240038207004a501400f808502f64d7c41a880900424f9423480610cce372c06a885d09aa12ec35893ee8043000c00e8207005600cc006814902f620dc40f801501ba0f44014811d27e64ce4090805f0111007e004800303ea0034015801d002a162c1df8703004a001c103803302920a2c1d883bd07e602d4010803727ca00642b593ef003e11ac9f9803102424ce406b805f179900de3818007004a0fcc05a80210aa2501487a90f1040e00cc0a4828b08d2018403e8815101620442af888d119620e400f8cc31c2a372c0b993f308de067420e84db036a211a010c549016208cc9f7401f816a0fcc30284a527ca5014047820700660da400f80590b0a06bc10e81732a6a20d429088090b21007ea028605094a4f94333806108d2023c3a7840d0ed61d941ea83fb004204ec9f78065003e02c499c881512860122014c003003a081c00a802b006600340a4828b010a03740bd935f07a220e47f9811d27de4ce423580b100be2042012c007040e05242ac84c2800f1bdc019814924a649242ac8007098611fc0208201117a1e6410981428013007400a879f077e162c381800d00060ef40048025040e0d3403381e5026a15e4aa585a726ba08cc9f640258f3e1bdc02092468013007400a879f077e162c381800d0dee00ac00183bd00120094020922d088200a4169841b0d2a01cc91f8557086e05344a3924503f62f4c2ce85d90db618140514029a45a11040c140258f3e00cc0a48207069a287c03381e50af2155c9ac935b004a04d49aa40258dee0a2c2ce8019008e00a42af85e30a7a009431a84d08053199c234807d2cba02ac465822f09a100662b580708013007400a879f0b1600ac00681f500060024103834d0af2053404784190032543415080368033162c004801d002a1e7c0068003040e15e4047834d005607d400c802905ee00de36e811f05e6028402a8c1300ba323200cc58b077e1c0c00e80150f3e00241a68003001a081c0a684190af2287c37b802b0066052414581f5077a19a417080370032016c03480ab06461a3436e885d128e2f4a034c05f1d49016e4fe89cb05c6092448f8026806f023c00680150dee000c015803302920a2c1de82a10826104404a831d01720c6c115868d0c1202ac2c294d108d6049c2b593e8805304d499b4009803a00541df858b0e06003437b800300560a2c1de83ed0052155c2ac8437248a08cc91f846b0d2600dc498894b04c2002201bc6670cd248f4018922680531e7c37b803302920a2c0bf818b0e46067c2f681b112b625747988f2d110a252c6618e15083e10fc0149243046648fc235869317a6217436c86830cca19a41ee402991ea1bdc145846d054e59542c38bbf247e1a4c5e9885d0db21a0c334831e802b0074001802b001a052414583bf006e00a402d858b2876495c10394090e06005426182090a9e50e4a19859d0466) (ReplayFast.packedGroup 6 0x1001e00140038181005e00b402980130fe2002c1ff800900221ce40cb85b305422c54351835b0ae203a4071871114f2000c00d4009800e00242d94003800209cc0ad812d0262024c0af800280130024009800b000a001c01783ff0fe200b40c0800f001a005c0ca82a1162a09ec351803f0f722b3c343871103e500360098007005a0604007800d0029005e00980070131003600080090026001c0078005008a1d3400b85c70b821a1c3fe80350efe0032004c0130012001c32f8e5c802f07ec0028007005e004c005800f04223ebc01f4013800e00b40298bc900123814009809b189e09941408d6908b6029428d8671070604f40a085b30aea16dc6fe81cb019e03e46fd81e1032e1e92009c007030200b400782a106b603a434385e500a600140178e010fda35a435f845b1792299c02280a506a6006410d8daf00ee1cec27d86e30dfa1be450b8267002e1dbc0094019800e0604016801f001d0026003802d00a600140178181001e1f9c004868701f600645e4801d189e09ac49282a1037236bc00fc409004500760038181001e2c540164019800e0024343802d000a00bc0c0800f00160ffc7b68015962a1a8a004c007005a146c00440119c920dec6be4009800e00b4002802f0302029409e80eb0012002c35185970b650036728837b1afd002e003802d00a6213a004c007030200b4052813d01d60a040078137000a00bc3f3878d00a635a47008bc91bee313c35f85eb0aea37ec2d985650e72172c4d8817d20be36bc6fe81f91ba9001e00394bb1faa003c0048ad117910026a5d80070012003ca5d8ad11fa900265d283791591001ea5d8fd5000a003c003826d05c601ac5728b3d0dd6123c27d850f03ee2484493892d10fe06ac45c800b06f200246e488f91af6103c21e8c331aae41ec6b0400b854209b47018d691bf237dc20780fd1b5e10245138309055a01fc1fb959b0255001e00294bb16962d0c59783ff04de003c0228ae5168e001c5a68b51087a103c5c48b2b16461ce42048f951689001e3fd86e8800b00141308d19001e001c0f4802c800f003c13080051a320a845338413002100160078413001a0de41bd8273000e0a84002800b00231ffc04b86b70ddd002e007802d162a318a002c00d06f20dec002800b005a014c5f1400ba976160c5644005801a0de40078273000a002caea4005801a0de400380110892003c15084130e9e0b34130800525e24e9c03a8b5927490016006837b001e0de400394bb00221124134841307e236fc3a28e4102de172c0028de911ee005442440058542104c0024015913e077cae284270eea0d7c1ca9603291a17a47244011801a0dec1398379001e0044aea826316990046a5d80e11cb90036007800d005a09840f48cea801f17bc025400d8382002e04b9642801320cc5a5400380060f32003c261030e2c02002c2730e8a031431f8a07057e1cb439384888007000c1e44001800212ac0028001020a0ab41fe87e104ba1f3c125816b0dda009a002c58b0003002c0678001056e000c08282ad000a001c0b18eb112160c1a003c0050016033c00082b70fc21f3c374804c800b002c0678001056e0cbc0088009011e0454a5d800701d60a842d8800500863b5a002c10505b6117422f837316e6329436e8004800f52ec00580cf00020adc0088261001204141568163000e0c1c810813306ba42243718cf28017002c00780a50019003e3f087cf0dd200b2005c01903ea0dc4016845d002a5a6418582610012023c0828115003a1b740058f15020232b2005c0090dba1174b4c810505b60984047864908ce00f40e98fcd06da029c5e2885f0016003c34681da803b3d3c7f285bb226900660478105055a137400f83710bb5005600a837106aa01bc7584015800600340528014800f06140298261020a117c003839701ce173c67483b906ba407a00ac01502ba000c485800c802b1f843e786e9004d003608282ad060e185426e802680131f843e780090dd20602004c009207a00447a4845d2d3244bc85f8261001a046c7ef96bd00ae00ea006c08f001240f40088f4908ba5a6489790bf04c245e4006878d00ae0742006c7e10f9e002481e86e90022117485f800d031e0b342d485b109b900360478009207a45e4006845d2d3244bc0088f49217e09840fd81d10786034a006c00908ba40f4b4c912f00223d2405890bf04c2023c08287e10f9e00347cd820703fa20bc433836d1fbe45e437481d106ee1e34166818e8023033c0008506801b039407580e5019e11cc15b400980220034004800312c6426a008c00921890036006830b020a0adc13080cf06a2283a006c30b000200341308351141e0412006d0bf020a0d741db845d20d2106c6b0400986161f5c3e7800900020d5c130800d07861ebc082845d06ba33a46738cf7087a42fa006c30b001200041308357011e041422e811b06ba339c006832f1e52106c790400d88ba04141ae8ce719d2193c01e834b001a3ef421e81ba80130c2c047824b04a600241a982b704c2033c1118095001b041422e835d0a1633a467394750876217c1b68fbc8013000c3454007830a0984082845f07a6039c67d4005820a0d8c8364003801a005437b801d000600ac0198007001219343cf858b0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34984 : (runProg 6 (evenMask 217) (s34984,get4 s34984 0) p34984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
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
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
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
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h87 h88 h90 h94 h96 h100 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3296 127),Z6258,(R u1 Z3 1)⟩,⟨Z683,(R Z4254 u87 87),Z6873,Z683⟩,⟨Z1414,Z5050,(R Z7764 u118 118),Z1414⟩,⟨Z2478,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2478,Z2478⟩⟩,⟨⟨Z146,Z3540,Z6458,Z146⟩,⟨(R u79 Z793 79),(R (R Z4600 u38 38) u102 102),Z7097,(R u79 Z793 79)⟩,⟨(R Z1737 u38 38),(R Z5193 u87 87),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2668 u36 36),(R Z5846 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3710,Z6571,(R u15 Z314 15)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4790 u38 38) u102 102),Z7251,(R (R Z1018 u88 88) u116 116)⟩,⟨Z2040,Z5348,Z2040,Z2040⟩,⟨(R u113 Z2940 113),(R Z6022 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3880,(R Z6707 u116 116),(R u90 Z488 90)⟩,⟨(R u24 Z1194 24),(R Z4926 u96 96),(R Z7594 u116 116),(R u24 Z1194 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R (R Z5477 u38 38) u87 87) u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3154 127),Z6134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,Z6302,(R u65 Z25 65)⟩,⟨Z715,Z4302,(R Z6906 u94 94),Z715⟩,⟨Z1465,Z5080,(R Z7816 u116 116),Z1465⟩,⟨(R u49 Z2524 49),(R Z5746 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z184,Z3591,Z6490,Z184⟩,⟨(R u90 Z901 90),(R Z4658 u106 106),(R (R Z7125 u94 94) u116 116),(R u90 Z901 90)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5221 u87 87),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2739 113),Z5882,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z366,Z3758,Z6599,Z366⟩,⟨Z1074,(R Z4827 u96 96),Z7322,Z1074⟩,⟨(R Z2080 u102 102),(R Z5368 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2989 u26 26),Z6050,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z4000,Z6740,(R u79 Z543 79)⟩,⟨(R Z1259 u26 26),(R Z4954 u87 87),(R Z7635 u94 94),(R Z1259 u26 26)⟩,⟨Z2328,(R Z5507 u87 87),Z2328,Z2328⟩,⟨Z3196,(R Z6162 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R Z6340 u116 116),(R u1 Z44 1)⟩,⟨(R u15 Z737 15),(R Z4356 u87 87),Z6994,(R u15 Z737 15)⟩,⟨Z1509,(R Z5120 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R (R Z6524 u94 94) u116 116),(R u65 Z226 65)⟩,⟨Z953,Z4735,Z7151,Z953⟩,⟨(R Z1893 u38 38),(R (R Z5261 u96 96) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),Z5960,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3797,Z6632,(R Z404 u88 88)⟩,⟨(R u24 Z1090 24),(R (R Z4868 u38 38) u102 102),(R Z7420 u116 116),(R u24 Z1090 24)⟩,⟨(R Z2133 u106 106),(R Z5401 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6078,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4088 u38 38) u102 102),(R Z6791 u118 118),(R Z591 u44 44)⟩,⟨(R u90 Z1330 90),(R (R Z4993 u38 38) u102 102),(R Z7691 u94 94),(R u90 Z1330 90)⟩,⟨Z2355,(R (R Z5623 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3241 63),Z6194,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,Z6424,(R u1 Z92 1)⟩,⟨(R u79 Z757 79),Z4504,Z7055,(R u79 Z757 79)⟩,⟨(R u24 Z1617 24),(R (R Z5161 u38 38) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,(R Z5818 u106 106),Z2594,Z2594⟩⟩,⟨⟨Z275,Z3680,Z6547,Z275⟩,⟨Z980,Z4763,Z7176,Z980⟩,⟨Z2001,Z5310,Z2001,Z2001⟩,⟨(R u24 Z2877 24),Z5992,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R Z6668 u118 118),(R u65 Z447 65)⟩,⟨(R u24 Z1133 24),Z4894,Z7452,(R u24 Z1133 24)⟩,⟨Z2203,(R (R (R Z5445 u38 38) u87 87) u102 102),Z2203,Z2203⟩,⟨(R Z3097 u44 44),Z6108,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4190,(R (R Z6837 u94 94) u118 118),(R u15 Z622 15)⟩,⟨Z1381,(R (R Z5025 u38 38) u102 102),(R (R Z7732 u94 94) u118 118),Z1381⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R (R Z5673 u38 38) u102 102) u106 106),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6223 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z6266,(R u1 Z7 1)⟩,⟨Z689,Z4266,(R (R Z6881 u116 116) u118 118),Z689⟩,⟨(R u90 Z1422 90),(R Z5058 u87 87),(R Z7768 u118 118),(R u90 Z1422 90)⟩,⟨(R u108 Z2493 108),(R Z5726 u96 96),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z164 u36 36),Z3557,Z6466,(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4611 u38 38) u102 102),Z7103,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1783,(R (R Z5199 u38 38) u102 102),Z1783,Z1783⟩,⟨(R Z2672 u36 36),(R Z5851 u106 106),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,Z6578,(R u15 Z320 15)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4797,Z7274,(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5352 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6026,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3884,(R Z6712 u118 118),(R u90 Z499 90)⟩,⟨(R u24 Z1198 24),Z4935,Z7604,(R u24 Z1198 24)⟩,⟨Z2300,(R Z5484 u87 87),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6139,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z6310,(R u65 Z31 65)⟩,⟨(R Z721 u94 94),Z4310,(R Z6930 u118 118),(R Z721 u94 94)⟩,⟨Z1471,Z5085,(R Z7831 u116 116),Z1471⟩,⟨(R u113 Z2528 113),(R Z5750 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z188,Z3598,(R Z6496 u94 94),Z188⟩,⟨(R u90 Z908 90),Z4676,Z7130,(R u90 Z908 90)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5243,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2768,Z5891,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z372 24),Z3762,Z6608,(R u24 Z372 24)⟩,⟨(R u24 Z1078 24),(R Z4838 u96 96),Z7336,(R u24 Z1078 24)⟩,⟨Z2089,(R Z5372 u96 96),Z2089,Z2089⟩,⟨(R u90 Z2998 90),(R Z6058 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4020,Z6747,(R u79 Z555 79)⟩,⟨(R u90 Z1265 90),(R Z4960 u87 87),(R Z7642 u94 94),(R u90 Z1265 90)⟩,⟨Z2338,(R Z5591 u106 106),Z2338,Z2338⟩,⟨Z3201,Z6167,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z6348,(R u65 Z64 65)⟩,⟨(R u79 Z744 79),(R Z4364 u87 87),(R Z6999 u118 118),(R u79 Z744 79)⟩,⟨Z1516,Z5134,Z1516,Z1516⟩,⟨(R u49 Z2544 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R (R Z6528 u94 94) u118 118),(R u65 Z237 65)⟩,⟨Z967,(R (R Z4742 u38 38) u102 102),(R Z7156 u118 118),Z967⟩,⟨Z1912,(R Z5266 u96 96),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z5966,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R Z6646 u118 118),(R u1 Z414 1)⟩,⟨Z1094,(R (R Z4873 u38 38) u102 102),(R Z7434 u94 94),Z1094⟩,⟨Z2142,Z5413,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z6090 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z602,Z4120,Z6811,Z602⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z7696 u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2364,(R Z5636 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z6199,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z6438 u116 116),(R u1 Z104 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4519 u38 38) u96 96) u102 102),Z7067,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5166,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5823,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z285,Z3689,Z6556,Z285⟩,⟨Z984,Z4772,Z7187,Z984⟩,⟨Z2006,(R (R Z5316 u87 87) u96 96),Z2006,Z2006⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z5999,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z455,Z3859,Z6672,Z455⟩,⟨Z1155,Z4901,(R Z7488 u118 118),Z1155⟩,⟨(R Z2214 u44 44),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),Z6118,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z643,Z4208,Z6844,Z643⟩,⟨Z1392,(R Z5029 u106 106),Z7742,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5677 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6228 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,Z6280,(R u1 Z14 1)⟩,⟨Z694,(R (R Z4278 u38 38) u102 102),Z6888,Z694⟩,⟨(R u90 Z1434 90),(R (R Z5064 u38 38) u102 102),Z7786,(R u90 Z1434 90)⟩,⟨(R u49 Z2509 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z172,Z3572,Z6478,Z172⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4620 u38 38) u102 102),(R Z7115 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z5207,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2705 49),Z5856,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3733,Z6588,(R u79 Z341 79)⟩,⟨Z1044,(R (R Z4802 u87 87) u96 96),(R Z7287 u116 116),Z1044⟩,⟨(R u100 Z2063 100),Z5359,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2965,Z6031,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),Z3958,Z6721,(R u15 Z513 15)⟩,⟨(R u24 Z1202 24),Z4940,(R Z7621 u118 118),(R u24 Z1202 24)⟩,⟨Z2312,(R Z5495 u87 87),Z2312,Z2312⟩,⟨Z3184,Z6147,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z6316,(R u1 Z36 1)⟩,⟨(R u15 Z727 15),(R Z4324 u87 87),Z6961,(R u15 Z727 15)⟩,⟨(R Z1495 u94 94),(R (R Z5091 u87 87) u96 96),(R Z7841 u116 116),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R (R Z5790 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R Z6504 u94 94),(R u1 Z201 1)⟩,⟨Z924,Z4696,(R Z7135 u118 118),Z924⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5247 u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2777 u38 38),Z5930,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z390,Z3767,(R Z6619 u116 116),Z390⟩,⟨Z1082,(R Z4851 u96 96),(R Z7346 u94 94),Z1082⟩,⟨Z2104,(R (R Z5387 u38 38) u102 102),Z2104,Z2104⟩,⟨(R Z3012 u106 106),Z6063,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z567,Z4040,(R Z6762 u118 118),Z567⟩,⟨(R u90 Z1316 90),(R Z4965 u87 87),(R Z7671 u118 118),(R u90 Z1316 90)⟩,⟨Z2344,(R (R Z5601 u96 96) u106 106),Z2344,Z2344⟩,⟨(R Z3226 u94 94),Z6174,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R Z6408 u94 94),(R u65 Z68 65)⟩,⟨(R u79 Z748 79),Z4440,Z7033,(R u79 Z748 79)⟩,⟨(R Z1525 u26 26),(R Z5144 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z5808 u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z249,Z3649,Z6535,Z249⟩,⟨Z972,Z4748,(R Z7161 u118 118),Z972⟩,⟨(R Z1922 u102 102),(R (R Z5283 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z5980,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3817,Z6658,(R u1 Z423 1)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4877,(R Z7443 u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2146,Z5417,Z2146,Z2146⟩,⟨Z3073,(R Z6095 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u108 Z607 108),(R Z4132 u87 87),Z6817,(R u108 Z607 108)⟩,⟨Z1341,(R Z5008 u96 96),(R (R Z7715 u94 94) u116 116),Z1341⟩,⟨Z2378,Z5647,Z2378,Z2378⟩,⟨(R u127 Z3253 127),Z6206,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,Z6446,(R u65 Z118 65)⟩,⟨(R u15 Z765 15),(R Z4540 u96 96),Z7073,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3694,(R Z6561 u118 118),(R Z296 u102 102)⟩,⟨(R u24 Z988 24),Z4778,(R Z7227 u94 94),(R u24 Z988 24)⟩,⟨Z2024,(R Z5323 u87 87),Z2024,Z2024⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6006,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z474,Z3864,(R Z6696 u118 118),Z474⟩,⟨(R u24 Z1186 24),Z4909,(R Z7584 u94 94),(R u24 Z1186 24)⟩,⟨Z2229,(R (R Z5460 u87 87) u96 96),Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6125 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4224,Z6849,(R u79 Z648 79)⟩,⟨Z1400,(R Z5038 u106 106),Z7747,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5693,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z6234,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R Z6288 u118 118),(R u65 Z20 65)⟩,⟨Z706,Z4297,Z6895,Z706⟩,⟨Z1447,Z5075,Z7802,Z1447⟩,⟨(R u49 Z2515 49),(R Z5738 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z178,Z3579,(R Z6484 u116 116),Z178⟩,⟨(R Z886 u26 26),Z4636,(R Z7120 u94 94),(R Z886 u26 26)⟩,⟨(R u100 Z1800 100),(R (R (R Z5213 u38 38) u87 87) u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2713 49),Z5867,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3741,(R Z6594 u118 118),(R u24 Z359 24)⟩,⟨Z1057,(R Z4809 u87 87),(R Z7291 u116 116),Z1057⟩,⟨(R u100 Z2073 100),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2977,Z6036,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z525 15),Z3986,Z6733,(R u15 Z525 15)⟩,⟨Z1248,Z4948,(R (R Z7630 u116 116) u118 118),Z1248⟩,⟨Z2318,(R Z5503 u87 87),Z2318,Z2318⟩,⟨Z3190,Z6156,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,Z6334,(R u1 Z40 1)⟩,⟨(R u15 Z732 15),(R Z4340 u87 87),(R (R Z6989 u94 94) u116 116),(R u15 Z732 15)⟩,⟨Z1502,(R Z5101 u87 87),(R Z7851 u118 118),Z1502⟩,⟨(R u113 Z2536 113),(R (R Z5794 u38 38) u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3619,(R Z6518 u94 94),(R u1 Z212 1)⟩,⟨Z940,Z4716,Z7144,Z940⟩,⟨Z1886,Z5255,Z1886,Z1886⟩,⟨(R u63 Z2808 63),Z5954,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3774,(R Z6624 u118 118),(R Z400 u88 88)⟩,⟨Z1086,(R Z4855 u96 96),(R Z7360 u118 118),Z1086⟩,⟨Z2121,Z5394,Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6068,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4072,Z6780,(R Z587 u44 44)⟩,⟨(R u90 Z1323 90),(R Z4984 u106 106),(R Z7686 u116 116),(R u90 Z1323 90)⟩,⟨Z2349,(R Z5607 u96 96),Z2349,Z2349⟩,⟨(R u63 Z3233 63),Z6186,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z6414,Z88⟩,⟨(R u79 Z752 79),(R (R Z4480 u38 38) u102 102),Z7043,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5157 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3665,Z6540,(R Z270 u38 38)⟩,⟨(R u24 Z976 24),Z4756,Z7169,(R u24 Z976 24)⟩,⟨Z1980,(R Z5295 u106 106),Z1980,Z1980⟩,⟨Z2870,(R Z5987 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z437 65),Z3830,(R Z6663 u116 116),(R u65 Z437 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4885 u106 106),Z7447,(R (R Z1127 u94 94) u118 118)⟩,⟨Z2156,(R Z5439 u87 87),Z2156,Z2156⟩,⟨(R Z3092 u44 44),Z6100,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,(R Z4164 u106 106),(R Z6829 u94 94),Z618⟩,⟨Z1362,(R (R Z5021 u38 38) u102 102),(R (R Z7727 u94 94) u116 116),Z1362⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5659 u96 96),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),Z6218,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,(R Z6451 u94 94),(R u65 Z129 65)⟩,⟨(R u79 Z786 79),(R Z4548 u96 96),(R Z7079 u116 116),(R u79 Z786 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5186,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2652,(R Z5839 u106 106),Z2652,Z2652⟩⟩,⟨⟨Z300,Z3701,Z6566,Z300⟩,⟨Z999,(R Z4784 u87 87),(R Z7241 u94 94),Z999⟩,⟨Z2029,Z5340,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6016,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3874,(R (R Z6702 u116 116) u118 118),(R Z483 u26 26)⟩,⟨(R u24 Z1190 24),Z4918,Z7588,(R u24 Z1190 24)⟩,⟨(R u108 Z2275 108),(R (R (R Z5473 u38 38) u87 87) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3140 63),Z6129,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4244,Z6865,(R u79 Z660 79)⟩,⟨Z1404,Z5043,(R Z7756 u116 116),Z1404⟩,⟨Z2469,(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),Z2469,Z2469⟩,⟨(R u127 Z3291 127),Z6248,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3298 127),Z6260,(R u1 Z4 1)⟩,⟨Z685,(R Z4256 u87 87),(R Z6878 u116 116),Z685⟩,⟨(R Z1415 u26 26),Z5053,Z7765,(R Z1415 u26 26)⟩,⟨(R Z2479 u44 44),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z155,Z3547,Z6460,Z155⟩,⟨(R Z810 u96 96),(R (R Z4604 u38 38) u102 102),Z7098,(R Z810 u96 96)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5195,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2669,(R Z5847 u106 106),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z315 15),Z3713,Z6572,(R u15 Z315 15)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4792 u106 106),Z7256,(R (R Z1019 u88 88) u116 116)⟩,⟨Z2050,Z5349,Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z6023 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3881,(R Z6708 u116 116),(R u90 Z491 90)⟩,⟨(R u24 Z1195 24),(R (R Z4928 u38 38) u102 102),(R Z7595 u118 118),(R u24 Z1195 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R (R Z5478 u38 38) u87 87) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3162 127),Z6135,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z6304,(R u65 Z27 65)⟩,⟨(R Z718 u94 94),Z4304,(R Z6915 u118 118),(R Z718 u94 94)⟩,⟨Z1466,(R Z5081 u106 106),(R Z7817 u118 118),Z1466⟩,⟨(R u113 Z2525 113),(R Z5747 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3593,Z6492,(R u100 Z185 100)⟩,⟨Z903,(R Z4660 u106 106),(R (R Z7126 u94 94) u118 118),Z903⟩,⟨(R u100 Z1848 100),Z5235,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),Z5886,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3759,Z6600,(R u24 Z369 24)⟩,⟨(R Z1075 u87 87),(R (R Z4829 u38 38) u102 102),(R Z7330 u118 118),(R Z1075 u87 87)⟩,⟨Z2083,(R Z5369 u96 96),Z2083,Z2083⟩,⟨(R Z2990 u26 26),Z6052,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4006 u96 96),Z6742,(R u79 Z544 79)⟩,⟨(R Z1260 u26 26),(R (R Z4955 u87 87) u96 96),(R Z7636 u94 94),(R Z1260 u26 26)⟩,⟨Z2329,(R Z5508 u87 87),Z2329,Z2329⟩,⟨Z3197,(R Z6163 u118 118),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R Z6342 u118 118),(R u1 Z45 1)⟩,⟨(R u15 Z741 15),(R Z4358 u87 87),Z6995,(R u15 Z741 15)⟩,⟨Z1510,Z5124,Z1510,Z1510⟩,⟨Z2541,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3637,(R (R Z6525 u94 94) u118 118),(R u65 Z227 65)⟩,⟨(R Z964 u87 87),(R Z4736 u87 87),Z7152,(R Z964 u87 87)⟩,⟨(R Z1894 u38 38),(R Z5262 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),Z5962,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3799,Z6640,(R Z405 u88 88)⟩,⟨(R u24 Z1091 24),(R (R (R Z4869 u38 38) u102 102) u106 106),Z7422,(R u24 Z1091 24)⟩,⟨(R Z2134 u106 106),Z5404,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z6079,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z593,Z4092,Z6792,Z593⟩,⟨(R u90 Z1334 90),(R Z4995 u106 106),(R Z7693 u94 94),(R u90 Z1334 90)⟩,⟨Z2358,(R Z5625 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z6195,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,Z6426,(R u1 Z100 1)⟩,⟨Z758,Z4512,(R Z7057 u94 94),Z758⟩,⟨Z1629,(R (R Z5162 u38 38) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z5819 u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z276,Z3684,Z6548,Z276⟩,⟨(R u24 Z981 24),Z4767,(R Z7177 u94 94),(R u24 Z981 24)⟩,⟨Z2002,Z5311,Z2002,Z2002⟩,⟨(R u24 Z2878 24),Z5994,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,Z6669,(R u65 Z449 65)⟩,⟨Z1141,Z4895,(R Z7472 u118 118),Z1141⟩,⟨Z2204,(R (R Z5447 u87 87) u106 106),Z2204,Z2204⟩,⟨(R u108 Z3100 108),Z6110,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z630 15),Z4192,(R Z6838 u94 94),(R u15 Z630 15)⟩,⟨Z1388,(R (R Z5026 u38 38) u102 102),Z7733,Z1388⟩,⟨Z2401,(R (R Z5674 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R Z6224 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z6268,(R u1 Z8 1)⟩,⟨Z690,Z4268,(R Z6883 u118 118),Z690⟩,⟨(R u90 Z1423 90),Z5060,Z7778,(R u90 Z1423 90)⟩,⟨(R u108 Z2498 108),(R Z5728 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R Z165 u36 36),Z3559,Z6468,(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4612 u38 38) u102 102),(R Z7104 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1785,Z5204,Z1785,Z1785⟩,⟨(R Z2673 u36 36),Z5853,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3721,Z6579,(R u79 Z328 79)⟩,⟨Z1023,Z4798,(R Z7275 u116 116),Z1023⟩,⟨(R Z2055 u36 36),(R (R Z5354 u38 38) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2955 113),Z6027,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3885,Z6713,(R u90 Z502 90)⟩,⟨(R u24 Z1199 24),Z4936,(R Z7615 u116 116),(R u24 Z1199 24)⟩,⟨Z2302,(R Z5486 u87 87),Z2302,Z2302⟩,⟨Z3175,Z6140,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z6311,(R u65 Z32 65)⟩,⟨(R Z722 u94 94),Z4312,(R Z6935 u94 94),(R Z722 u94 94)⟩,⟨Z1473,Z5086,(R Z7832 u118 118),Z1473⟩,⟨(R u113 Z2529 113),(R Z5751 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z194,Z3601,(R Z6498 u94 94),Z194⟩,⟨Z913,Z4680,Z7131,Z913⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5244,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2774 u38 38),Z5915,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z375,Z3763,Z6615,Z375⟩,⟨(R u24 Z1079 24),(R (R Z4840 u38 38) u102 102),(R Z7341 u118 118),(R u24 Z1079 24)⟩,⟨Z2095,(R (R Z5382 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R Z6060 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4028,Z6752,(R u79 Z556 79)⟩,⟨(R u90 Z1267 90),(R Z4962 u87 87),Z7648,(R u90 Z1267 90)⟩,⟨Z2339,Z5596,Z2339,Z2339⟩,⟨Z3215,Z6168,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z6402,(R u65 Z65 65)⟩,⟨(R u79 Z745 79),(R Z4366 u87 87),Z7000,(R u79 Z745 79)⟩,⟨Z1520,Z5135,Z1520,Z1520⟩,⟨(R u49 Z2545 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3644,(R Z6530 u94 94),(R u65 Z238 65)⟩,⟨(R Z969 u87 87),Z4743,Z7157,(R Z969 u87 87)⟩,⟨(R Z1918 u102 102),(R Z5267 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),Z5968,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3813,(R Z6648 u118 118),(R u1 Z415 1)⟩,⟨Z1095,(R (R Z4874 u38 38) u102 102),(R Z7437 u94 94),Z1095⟩,⟨Z2143,Z5414,Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z6091 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4123,Z6812,(R u108 Z604 108)⟩,⟨(R u90 Z1338 90),(R (R Z5005 u96 96) u106 106),(R Z7698 u94 94),(R u90 Z1338 90)⟩,⟨Z2367,(R Z5637 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z6200,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z6440 u116 116),(R u65 Z115 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4520 u38 38) u96 96) u102 102),Z7069,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5168,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z5824,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z287,Z3690,(R Z6558 u116 116),Z287⟩,⟨Z985,(R Z4773 u96 96),(R Z7191 u94 94),Z985⟩,⟨Z2007,(R (R (R Z5318 u38 38) u87 87) u102 102),Z2007,Z2007⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6000,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z459,Z3860,(R Z6691 u116 116),Z459⟩,⟨(R u24 Z1183 24),Z4902,Z7577,(R u24 Z1183 24)⟩,⟨(R u108 Z2217 108),(R (R Z5456 u87 87) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3116 108),Z6120,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4210 u96 96),(R Z6845 u116 116),(R u79 Z645 79)⟩,⟨Z1393,Z5030,Z7744,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5678 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6230,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3324,(R Z6282 u116 116),(R u1 Z15 1)⟩,⟨Z695,(R (R Z4280 u38 38) u102 102),(R Z6890 u94 94),Z695⟩,⟨(R u90 Z1435 90),Z5070,(R Z7792 u118 118),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z173,Z3575,Z6480,Z173⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4621 u106 106),Z7117,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5209 u87 87),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z5863,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R Z6590 u116 116),(R u79 Z344 79)⟩,⟨Z1045,(R (R (R Z4804 u38 38) u87 87) u102 102),(R Z7288 u118 118),Z1045⟩,⟨Z2064,Z5360,Z2064,Z2064⟩,⟨Z2966,Z6032,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),Z3976,(R Z6729 u118 118),(R u15 Z517 15)⟩,⟨(R u24 Z1205 24),(R Z4941 u96 96),Z7622,(R u24 Z1205 24)⟩,⟨Z2313,(R Z5496 u87 87),Z2313,Z2313⟩,⟨Z3185,Z6148,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z6318,(R u1 Z37 1)⟩,⟨(R u15 Z728 15),(R (R Z4326 u87 87) u96 96),(R Z6968 u116 116),(R u15 Z728 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z5093 u38 38) u87 87) u102 102),(R Z7842 u118 118),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z5791 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R Z6507 u94 94),(R u1 Z206 1)⟩,⟨Z934,Z4700,Z7136,Z934⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5249 u38 38) u102 102),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2778 u38 38),(R Z5942 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z392,Z3769,(R Z6620 u116 116),Z392⟩,⟨Z1083,(R (R Z4852 u96 96) u106 106),(R (R Z7351 u94 94) u118 118),Z1083⟩,⟨Z2107,(R (R Z5388 u38 38) u102 102),Z2107,Z2107⟩,⟨Z3018,Z6064,Z3018,Z3018⟩⟩,⟨⟨Z573,Z4048,Z6763,Z573⟩,⟨(R u90 Z1317 90),Z4979,Z7674,(R u90 Z1317 90)⟩,⟨Z2345,(R Z5604 u96 96),Z2345,Z2345⟩,⟨(R (R Z3227 u94 94) u118 118),Z6176,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6410,(R u65 Z69 65)⟩,⟨(R u79 Z749 79),Z4456,(R (R Z7034 u116 116) u118 118),(R u79 Z749 79)⟩,⟨Z1553,(R Z5145 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R (R Z5810 u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z261,Z3651,Z6536,Z261⟩,⟨Z973,Z4749,Z7162,Z973⟩,⟨Z1923,(R (R Z5284 u38 38) u102 102),Z1923,Z1923⟩,⟨(R Z2855 u87 87),Z5982,(R Z2855 u87 87),(R Z2855 u87 87)⟩⟩,⟨⟨(R u1 Z424 1),Z3820,Z6659,(R u1 Z424 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4878,Z7444,(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2153,(R Z5431 u87 87),Z2153,Z2153⟩,⟨Z3082,(R Z6096 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z610 108),(R Z4148 u96 96),(R Z6818 u94 94),(R u108 Z610 108)⟩,⟨Z1343,(R Z5009 u96 96),(R (R Z7716 u94 94) u118 118),Z1343⟩,⟨Z2384,Z5651,Z2384,Z2384⟩,⟨(R u127 Z3254 127),Z6208,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z6447,(R u65 Z126 65)⟩,⟨(R u15 Z767 15),(R Z4542 u96 96),Z7074,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z5834,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3696,(R Z6562 u118 118),(R Z297 u102 102)⟩,⟨(R u24 Z989 24),Z4779,(R Z7235 u116 116),(R u24 Z989 24)⟩,⟨Z2025,(R Z5324 u87 87),Z2025,Z2025⟩,⟨Z2912,Z6007,Z2912,Z2912⟩⟩,⟨⟨(R Z480 u26 26),Z3866,Z6697,(R Z480 u26 26)⟩,⟨(R u24 Z1187 24),(R Z4910 u96 96),(R (R Z7585 u94 94) u116 116),(R u24 Z1187 24)⟩,⟨Z2241,(R (R Z5461 u87 87) u96 96),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6126 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4228 u106 106),(R Z6853 u116 116),(R u79 Z656 79)⟩,⟨Z1401,(R Z5039 u106 106),(R Z7752 u118 118),Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5704,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z6242,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,Z6290,(R u65 Z21 65)⟩,⟨Z708,Z4298,(R Z6898 u116 116),Z708⟩,⟨Z1452,Z5076,Z7804,Z1452⟩,⟨(R u49 Z2517 49),(R Z5740 u96 96),(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z179,Z3582,(R Z6486 u118 118),Z179⟩,⟨Z887,Z4640,(R Z7121 u94 94),Z887⟩,⟨Z1808,(R (R Z5215 u87 87) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2717 49),Z5869,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z360,Z3745,(R Z6595 u118 118),Z360⟩,⟨(R Z1070 u87 87),(R Z4810 u87 87),(R Z7292 u118 118),(R Z1070 u87 87)⟩,⟨(R u100 Z2074 100),(R Z5365 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2979,Z6038,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z530 15),Z3988,Z6735,(R u15 Z530 15)⟩,⟨Z1251,Z4949,(R Z7631 u116 116),Z1251⟩,⟨Z2319,(R Z5504 u87 87),Z2319,Z2319⟩,⟨Z3191,(R Z6158 u116 116),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,Z6336,(R u1 Z41 1)⟩,⟨(R u15 Z733 15),(R (R Z4344 u87 87) u106 106),(R (R Z6990 u94 94) u118 118),(R u15 Z733 15)⟩,⟨Z1503,Z5115,(R (R Z7852 u116 116) u118 118),Z1503⟩,⟨(R u113 Z2537 113),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3620,(R Z6519 u94 94),(R u1 Z213 1)⟩,⟨Z941,Z4720,Z7146,Z941⟩,⟨Z1887,Z5256,Z1887,Z1887⟩,⟨(R u63 Z2811 63),Z5955,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z401,Z3793,Z6626,Z401⟩,⟨(R u24 Z1087 24),(R Z4856 u96 96),(R Z7392 u116 116),(R u24 Z1087 24)⟩,⟨Z2122,(R Z5397 u106 106),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6070,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4076,(R Z6782 u94 94),(R Z588 u44 44)⟩,⟨(R u90 Z1324 90),Z4988,(R Z7688 u94 94),(R u90 Z1324 90)⟩,⟨Z2351,(R (R Z5619 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u63 Z3235 63),Z6188,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z6416,(R u1 Z89 1)⟩,⟨(R u79 Z753 79),Z4484,Z7047,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),(R (R Z5814 u38 38) u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3666,Z6542,(R Z271 u38 38)⟩,⟨(R u24 Z977 24),(R Z4757 u96 96),(R (R Z7170 u116 116) u118 118),(R u24 Z977 24)⟩,⟨Z1984,(R Z5297 u106 106),Z1984,Z1984⟩,⟨Z2871,(R Z5988 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R Z6664 u116 116),(R u65 Z440 65)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z4886 u106 106),Z7449,(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R Z2158 u44 44),(R Z5440 u87 87),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3094 u44 44),Z6102,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4172,(R Z6832 u94 94),(R u15 Z619 15)⟩,⟨Z1364,(R (R (R Z5022 u38 38) u102 102) u106 106),(R Z7729 u94 94),Z1364⟩,⟨(R Z2397 u106 106),(R Z5660 u96 96),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3258 127),Z6219,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R Z6452 u94 94),(R u65 Z130 65)⟩,⟨(R u79 Z788 79),(R (R Z4592 u38 38) u102 102),(R Z7080 u118 118),(R u79 Z788 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5189,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2654,(R Z5840 u106 106),Z2654,Z2654⟩⟩,⟨⟨(R u15 Z302 15),Z3703,Z6567,(R u15 Z302 15)⟩,⟨Z1004,Z4786,(R (R Z7245 u94 94) u116 116),Z1004⟩,⟨Z2030,(R Z5341 u96 96),Z2030,Z2030⟩,⟨(R u49 Z2929 49),(R Z6018 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3875,(R (R Z6703 u116 116) u118 118),(R Z484 u26 26)⟩,⟨(R u24 Z1191 24),Z4921,Z7590,(R u24 Z1191 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R (R (R Z5474 u38 38) u87 87) u102 102) u106 106),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3151 127),Z6130,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4248,(R Z6866 u116 116),Z671⟩,⟨Z1411,Z5044,(R Z7757 u118 118),Z1411⟩,⟨(R Z2475 u44 44),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3292 127),(R Z6250 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3316 u96 96),Z6262,(R u1 Z5 1)⟩,⟨Z686,Z4262,(R Z6879 u118 118),Z686⟩,⟨(R Z1416 u26 26),Z5055,(R (R Z7766 u116 116) u118 118),(R Z1416 u26 26)⟩,⟨(R u108 Z2491 108),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z158,Z3553,Z6462,Z158⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4606 u38 38) u102 102),Z7099,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5196,Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z5848 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z317 15),Z3716,Z6574,(R u15 Z317 15)⟩,⟨(R Z1020 u116 116),Z4795,Z7258,(R Z1020 u116 116)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5350,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z6024 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z496,Z3882,(R Z6710 u118 118),Z496⟩,⟨(R u24 Z1196 24),(R Z4930 u106 106),Z7596,(R u24 Z1196 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R (R Z5479 u38 38) u87 87) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3164 127),Z6136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z6306 u94 94),(R u65 Z28 65)⟩,⟨Z719,Z4306,(R Z6921 u94 94),Z719⟩,⟨Z1469,Z5082,Z7822,Z1469⟩,⟨(R u113 Z2526 113),(R Z5748 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3595,(R Z6494 u94 94),(R u100 Z186 100)⟩,⟨(R u90 Z904 90),(R Z4664 u106 106),Z7128,(R u90 Z904 90)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5236 u96 96),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2744 113),Z5887,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3760,Z6604,(R u24 Z370 24)⟩,⟨Z1076,Z4834,Z7331,Z1076⟩,⟨Z2084,(R Z5370 u96 96),Z2084,Z2084⟩,⟨(R Z2991 u26 26),Z6054,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4008 u96 96),Z6744,(R u79 Z550 79)⟩,⟨(R u90 Z1262 90),(R (R (R Z4957 u38 38) u87 87) u102 102),(R (R Z7640 u94 94) u116 116),(R u90 Z1262 90)⟩,⟨Z2330,(R Z5587 u96 96),Z2330,Z2330⟩,⟨Z3198,(R Z6164 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,(R Z6344 u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z742 79),(R Z4360 u87 87),Z6997,(R u79 Z742 79)⟩,⟨Z1514,(R (R Z5129 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R (R Z6526 u94 94) u118 118),(R u65 Z232 65)⟩,⟨(R Z965 u87 87),Z4739,Z7154,(R Z965 u87 87)⟩,⟨(R Z1896 u38 38),(R Z5263 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z5963,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3800,(R Z6642 u116 116),Z406⟩,⟨(R u24 Z1092 24),(R (R Z4870 u38 38) u102 102),(R Z7423 u94 94),(R u24 Z1092 24)⟩,⟨Z2135,Z5408,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6080,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4112,(R Z6807 u94 94),(R u108 Z595 108)⟩,⟨(R (R u90 Z1335 90) u94 94),Z4997,(R (R Z7694 u94 94) u116 116),(R (R u90 Z1335 90) u94 94)⟩,⟨Z2360,(R Z5634 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z6196,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,Z6428,(R u1 Z101 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4517 u38 38) u96 96) u102 102),Z7058,(R u15 Z759 15)⟩,⟨Z1659,(R (R Z5163 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z5820 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z281,Z3686,Z6554,Z281⟩,⟨(R u24 Z982 24),Z4768,Z7184,(R u24 Z982 24)⟩,⟨Z2003,(R Z5314 u87 87),Z2003,Z2003⟩,⟨Z2880,Z5995,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z6670,(R u65 Z450 65)⟩,⟨Z1142,Z4898,(R (R Z7486 u116 116) u118 118),Z1142⟩,⟨(R Z2210 u44 44),(R Z5451 u87 87),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u108 Z3107 108),Z6111,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4196 u87 87),Z6840,(R u15 Z633 15)⟩,⟨Z1389,(R (R Z5027 u38 38) u102 102),(R Z7739 u118 118),Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5675 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R Z6226 u118 118),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z6270,(R u1 Z9 1)⟩,⟨Z691,(R Z4270 u96 96),Z6884,Z691⟩,⟨(R u90 Z1424 90),Z5061,Z7781,(R u90 Z1424 90)⟩,⟨(R u108 Z2499 108),(R Z5729 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R Z166 u36 36),Z3560,Z6470,(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4616 u38 38) u102 102),(R Z7105 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1786 u36 36),Z5205,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,Z5854,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3722,Z6580,(R u79 Z331 79)⟩,⟨Z1025,(R Z4800 u87 87),(R Z7276 u118 118),Z1025⟩,⟨(R u100 Z2061 100),(R Z5356 u106 106),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u113 Z2958 113),Z6028,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3886,Z6714,(R Z507 u106 106)⟩,⟨(R u24 Z1200 24),(R Z4937 u87 87),(R Z7616 u118 118),(R u24 Z1200 24)⟩,⟨Z2303,(R (R Z5490 u87 87) u106 106),Z2303,Z2303⟩,⟨Z3177,Z6144,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z6312,(R u65 Z34 65)⟩,⟨(R Z723 u94 94),(R Z4320 u87 87),Z6936,(R Z723 u94 94)⟩,⟨Z1490,Z5087,(R Z7837 u116 116),Z1490⟩,⟨(R u113 Z2530 113),(R Z5752 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3602,(R Z6500 u94 94),(R u1 Z195 1)⟩,⟨Z917,Z4684,Z7133,Z917⟩,⟨(R u100 Z1857 100),Z5245,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2775,Z5918,Z2775,Z2775⟩⟩,⟨⟨Z380,Z3764,Z6616,Z380⟩,⟨(R u24 Z1080 24),Z4846,Z7342,(R u24 Z1080 24)⟩,⟨Z2096,(R (R (R Z5383 u38 38) u102 102) u106 106),Z2096,Z2096⟩,⟨(R u90 Z3006 90),Z6061,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4032,(R Z6753 u94 94),(R u79 Z557 79)⟩,⟨(R u90 Z1268 90),(R Z4963 u87 87),(R Z7650 u118 118),(R u90 Z1268 90)⟩,⟨Z2342,Z5597,Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z6170,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z6404,(R u65 Z66 65)⟩,⟨(R u79 Z746 79),(R Z4368 u87 87),Z7023,(R u79 Z746 79)⟩,⟨(R Z1521 u26 26),Z5136,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2546 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3645,(R Z6532 u94 94),(R u65 Z239 65)⟩,⟨Z970,(R Z4744 u106 106),Z7159,Z970⟩,⟨(R Z1919 u102 102),(R (R Z5281 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z5970,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3814,Z6649,(R u1 Z420 1)⟩,⟨Z1096,(R (R Z4875 u38 38) u102 102),(R (R Z7441 u94 94) u116 116),Z1096⟩,⟨Z2144,Z5415,Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6092 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z605,Z4126,Z6814,Z605⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5006 u96 96),(R (R Z7703 u94 94) u118 118),(R (R u90 Z1339 90) u94 94)⟩,⟨(R Z2369 u38 38),Z5638,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3251 127),Z6202,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R Z6442 u118 118),(R u65 Z116 65)⟩,⟨(R u15 Z763 15),(R Z4524 u96 96),(R Z7071 u94 94),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z5827,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z290,Z3691,(R Z6559 u116 116),Z290⟩,⟨Z986,(R (R Z4775 u38 38) u102 102),(R Z7200 u118 118),Z986⟩,⟨Z2016,(R Z5319 u87 87),Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u118 118),Z6002,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z463,Z3861,(R Z6692 u116 116),Z463⟩,⟨(R u24 Z1184 24),Z4904,(R Z7578 u94 94),(R u24 Z1184 24)⟩,⟨(R u108 Z2218 108),(R (R (R Z5457 u87 87) u96 96) u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3119 u116 116),Z6122,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4212 u96 96),(R Z6846 u118 118),(R u79 Z646 79)⟩,⟨Z1394,Z5031,(R Z7745 u116 116),Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5679 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z6231,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R Z6284 u116 116),(R u1 Z18 1)⟩,⟨Z702,(R Z4286 u106 106),Z6891,Z702⟩,⟨(R u90 Z1436 90),Z5072,Z7793,(R u90 Z1436 90)⟩,⟨(R u49 Z2511 49),(R (R Z5736 u96 96) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3577,(R Z6482 u116 116),(R u100 Z174 100)⟩,⟨Z864,Z4628,(R Z7118 u94 94),Z864⟩,⟨(R u100 Z1796 100),(R Z5210 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z5864,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3737,(R Z6591 u116 116),Z353⟩,⟨Z1046,(R (R Z4806 u87 87) u106 106),Z7289,Z1046⟩,⟨Z2065,Z5361,Z2065,Z2065⟩,⟨Z2968,Z6034,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z518 15),Z3980,Z6730,(R u15 Z518 15)⟩,⟨Z1235,(R (R Z4943 u38 38) u102 102),(R Z7628 u118 118),Z1235⟩,⟨Z2314,(R Z5499 u87 87),Z2314,Z2314⟩,⟨Z3186,Z6154,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z6326,(R u1 Z38 1)⟩,⟨(R u15 Z730 15),(R (R Z4328 u87 87) u96 96),Z6970,(R u15 Z730 15)⟩,⟨(R Z1497 u94 94),(R Z5099 u87 87),(R (R Z7849 u116 116) u118 118),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z5792 u38 38) u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3616,(R Z6510 u94 94),(R u1 Z207 1)⟩,⟨Z935,Z4708,Z7139,Z935⟩,⟨Z1871,(R Z5251 u106 106),Z1871,Z1871⟩,⟨(R Z2779 u38 38),(R Z5943 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z394,Z3771,(R Z6622 u118 118),Z394⟩,⟨Z1084,(R Z4853 u96 96),(R Z7352 u94 94),Z1084⟩,⟨Z2108,(R (R Z5389 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u63 Z3019 63),Z6066,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z576,Z4056,(R Z6768 u94 94),Z576⟩,⟨(R u90 Z1318 90),(R Z4980 u96 96),Z7684,(R u90 Z1318 90)⟩,⟨Z2347,(R Z5605 u96 96),Z2347,Z2347⟩,⟨(R (R Z3228 u94 94) u118 118),Z6182,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6411,(R u65 Z70 65)⟩,⟨(R u79 Z750 79),Z4460,(R Z7035 u116 116),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5146 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z268,Z3661,Z6538,Z268⟩,⟨Z974,Z4750,(R Z7167 u116 116),Z974⟩,⟨Z1977,Z5289,Z1977,Z1977⟩,⟨Z2859,Z5984,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3823,Z6660,(R u1 Z426 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4879,Z7445,(R (R Z1125 u88 88) u118 118)⟩,⟨Z2154,(R (R Z5432 u87 87) u96 96),Z2154,Z2154⟩,⟨Z3086,Z6098,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4156 u38 38) u102 102),(R Z6826 u116 116),(R u108 Z611 108)⟩,⟨Z1349,(R Z5010 u96 96),(R Z7717 u94 94),Z1349⟩,⟨Z2390,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2390,Z2390⟩,⟨(R u127 Z3255 127),Z6210,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z6448,(R u65 Z127 65)⟩,⟨(R u15 Z768 15),(R Z4544 u96 96),Z7076,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5178,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z5835,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3697,(R Z6563 u118 118),(R Z298 u102 102)⟩,⟨Z990,Z4781,(R Z7236 u118 118),Z990⟩,⟨Z2027,(R Z5325 u87 87),Z2027,Z2027⟩,⟨(R u49 Z2920 49),Z6008,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,Z3868,Z6698,Z481⟩,⟨(R u24 Z1188 24),(R (R Z4912 u38 38) u102 102),(R (R Z7586 u94 94) u118 118),(R u24 Z1188 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5462 u87 87) u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3128 63),(R Z6127 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4232,Z6859,(R u79 Z657 79)⟩,⟨Z1402,(R Z5041 u106 106),Z7753,Z1402⟩,⟨Z2454,Z5706,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z6244,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6292,(R u65 Z23 65)⟩,⟨Z710,Z4299,(R Z6899 u118 118),Z710⟩,⟨Z1453,(R Z5077 u96 96),Z7807,Z1453⟩,⟨(R u49 Z2518 49),(R Z5743 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3585,(R Z6487 u118 118),(R u100 Z180 100)⟩,⟨(R Z888 u26 26),Z4648,(R Z7122 u94 94),(R Z888 u26 26)⟩,⟨Z1817,(R Z5218 u87 87),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z5870,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z364,Z3746,(R Z6596 u118 118),Z364⟩,⟨(R Z1071 u87 87),(R Z4811 u87 87),(R Z7296 u94 94),(R Z1071 u87 87)⟩,⟨(R u100 Z2075 100),(R (R Z5366 u96 96) u106 106),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2986,Z6040,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),(R Z3990 u87 87),(R Z6737 u94 94),(R u15 Z531 15)⟩,⟨Z1254,Z4950,(R Z7632 u118 118),Z1254⟩,⟨Z2326,(R Z5505 u87 87),Z2326,Z2326⟩,⟨Z3194,(R Z6159 u116 116),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R Z6338 u116 116),(R u1 Z42 1)⟩,⟨(R u15 Z734 15),(R Z4348 u87 87),Z6992,(R u15 Z734 15)⟩,⟨Z1504,(R Z5116 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3632,(R Z6520 u94 94),(R u65 Z221 65)⟩,⟨Z951,Z4724,(R Z7149 u116 116),Z951⟩,⟨Z1891,Z5257,Z1891,Z1891⟩,⟨(R u63 Z2814 63),Z5956,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3794,Z6627,(R Z402 u88 88)⟩,⟨(R u24 Z1088 24),(R Z4857 u96 96),(R Z7397 u118 118),(R u24 Z1088 24)⟩,⟨(R Z2130 u106 106),(R Z5399 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3030 63),Z6071,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4080 u96 96),Z6783,(R Z589 u44 44)⟩,⟨(R u90 Z1328 90),Z4989,(R Z7689 u94 94),(R u90 Z1328 90)⟩,⟨Z2352,(R (R Z5621 u38 38) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z6190 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,Z6418,(R u1 Z90 1)⟩,⟨(R u79 Z754 79),Z4492,(R Z7051 u118 118),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5159 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2577 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3668,Z6544,(R Z272 u38 38)⟩,⟨Z978,(R (R Z4759 u38 38) u102 102),(R Z7171 u116 116),Z978⟩,⟨Z1989,Z5303,Z1989,Z1989⟩,⟨(R u24 Z2872 24),Z5990,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3845,(R Z6666 u118 118),(R u65 Z441 65)⟩,⟨(R u24 Z1130 24),Z4890,(R Z7450 u116 116),(R u24 Z1130 24)⟩,⟨(R Z2159 u44 44),(R Z5441 u87 87),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3095 u44 44),Z6104,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4176,(R Z6835 u94 94),(R u15 Z620 15)⟩,⟨Z1366,(R (R Z5023 u38 38) u102 102),(R (R (R Z7730 u94 94) u116 116) u118 118),Z1366⟩,⟨(R Z2398 u102 102),(R Z5661 u96 96),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3259 127),Z6220,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z139,Z3525,Z6454,Z139⟩,⟨(R u79 Z789 79),(R (R (R Z4593 u38 38) u102 102) u106 106),Z7081,(R u79 Z789 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5190,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2656,(R Z5842 u106 106),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z308 15),Z3706,Z6568,(R u15 Z308 15)⟩,⟨Z1010,Z4787,(R (R Z7246 u94 94) u118 118),Z1010⟩,⟨Z2038,(R (R Z5343 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u49 Z2930 49),(R Z6019 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3878,(R (R Z6704 u116 116) u118 118),(R Z485 u26 26)⟩,⟨(R u24 Z1192 24),Z4924,Z7591,(R u24 Z1192 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3152 127),Z6131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,Z4251,(R Z6867 u118 118),Z677⟩,⟨Z1412,Z5047,Z7758,Z1412⟩,⟨(R Z2476 u44 44),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),Z6254,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z6264,(R u1 Z6 1)⟩,⟨Z688,Z4264,Z6880,Z688⟩,⟨(R Z1420 u26 26),Z5057,(R Z7767 u116 116),(R Z1420 u26 26)⟩,⟨(R u108 Z2492 108),(R (R Z5725 u96 96) u106 106),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R Z163 u36 36),Z3555,Z6464,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4608 u38 38) u102 102),Z7101,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1782,(R Z5197 u96 96),Z1782,Z1782⟩,⟨(R Z2671 u36 36),(R Z5849 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3718,Z6576,(R u15 Z318 15)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4796,(R Z7270 u118 118),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5351,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6025,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3883,(R Z6711 u118 118),(R u90 Z497 90)⟩,⟨(R u24 Z1197 24),Z4934,(R Z7603 u118 118),(R u24 Z1197 24)⟩,⟨Z2295,(R (R (R Z5480 u38 38) u87 87) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6138,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z6308 u94 94),(R u65 Z30 65)⟩,⟨(R Z720 u94 94),Z4308,Z6922,(R Z720 u94 94)⟩,⟨Z1470,Z5084,(R Z7827 u116 116),Z1470⟩,⟨(R u113 Z2527 113),(R Z5749 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3596,(R Z6495 u94 94),(R u100 Z187 100)⟩,⟨(R u90 Z905 90),(R Z4672 u106 106),Z7129,(R u90 Z905 90)⟩,⟨(R u100 Z1851 100),(R Z5240 u106 106),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2745 113),Z5890,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z371,Z3761,Z6607,Z371⟩,⟨(R u24 Z1077 24),Z4835,(R Z7332 u94 94),(R u24 Z1077 24)⟩,⟨Z2086,(R Z5371 u96 96),Z2086,Z2086⟩,⟨(R u90 Z2995 90),Z6056,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4016 u38 38) u102 102),(R Z6746 u118 118),(R u79 Z551 79)⟩,⟨(R u90 Z1264 90),(R Z4958 u87 87),(R (R Z7641 u94 94) u118 118),(R u90 Z1264 90)⟩,⟨Z2331,(R (R Z5589 u38 38) u102 102),Z2331,Z2331⟩,⟨Z3200,Z6166,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3443,Z6346,(R u65 Z63 65)⟩,⟨(R u79 Z743 79),(R Z4362 u87 87),(R Z6998 u116 116),(R u79 Z743 79)⟩,⟨Z1515,(R Z5131 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2543 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R Z6527 u94 94) u118 118),(R u65 Z233 65)⟩,⟨(R Z966 u87 87),(R Z4740 u96 96),(R Z7155 u116 116),(R Z966 u87 87)⟩,⟨Z1911,(R Z5265 u96 96),Z1911,Z1911⟩,⟨Z2829,Z5964,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R Z6644 u116 116),(R u1 Z411 1)⟩,⟨Z1093,(R (R Z4872 u38 38) u102 102),(R Z7432 u118 118),Z1093⟩,⟨Z2141,Z5412,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z6088,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4116,Z6808,(R u108 Z601 108)⟩,⟨(R (R u90 Z1336 90) u94 94),Z5000,(R (R Z7695 u94 94) u118 118),(R (R u90 Z1336 90) u94 94)⟩,⟨Z2361,(R Z5635 u106 106),Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z6198,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z6436,(R u1 Z103 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z7066 u118 118),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5164 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5822 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z284,Z3688,Z6555,Z284⟩,⟨(R u24 Z983 24),(R Z4769 u87 87),(R Z7186 u118 118),(R u24 Z983 24)⟩,⟨Z2004,(R Z5315 u87 87),Z2004,Z2004⟩,⟨(R (R Z2906 u116 116) u118 118),Z5996,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,Z6671,(R u65 Z452 65)⟩,⟨Z1148,Z4899,(R Z7487 u116 116),Z1148⟩,⟨(R Z2212 u44 44),(R Z5453 u87 87),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z6112,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4204,Z6842,(R u15 Z634 15)⟩,⟨Z1390,(R (R Z5028 u38 38) u102 102),Z7740,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5676 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6227 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z6272,(R u1 Z12 1)⟩,⟨Z693,(R Z4272 u96 96),Z6886,Z693⟩,⟨Z1428,(R Z5062 u96 96),Z7783,Z1428⟩,⟨Z2504,(R Z5730 u96 96),Z2504,Z2504⟩⟩,⟨⟨(R Z167 u36 36),Z3561,Z6472,(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4617 u38 38) u102 102),Z7106,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),Z5206,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),Z5855,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3724,Z6587,(R u79 Z335 79)⟩,⟨Z1037,(R Z4801 u87 87),Z7282,Z1037⟩,⟨(R u100 Z2062 100),Z5357,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2961,Z6030,Z2961,Z2961⟩⟩,⟨⟨Z512,(R (R Z3938 u38 38) u102 102),Z6718,Z512⟩,⟨(R u24 Z1201 24),Z4939,Z7617,(R u24 Z1201 24)⟩,⟨Z2304,(R (R Z5491 u87 87) u106 106),Z2304,Z2304⟩,⟨Z3182,Z6146,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z6314,Z35⟩,⟨(R u15 Z726 15),(R Z4322 u87 87),(R Z6944 u118 118),(R u15 Z726 15)⟩,⟨(R Z1494 u94 94),(R Z5090 u87 87),Z7839,(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3604,(R Z6502 u94 94),(R u1 Z200 1)⟩,⟨Z922,Z4692,(R Z7134 u116 116),Z922⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5246,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2776 u38 38),Z5922,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z383,Z3765,(R Z6618 u116 116),Z383⟩,⟨Z1081,(R (R (R Z4850 u38 38) u96 96) u102 102),(R Z7343 u94 94),Z1081⟩,⟨Z2099,(R (R Z5386 u38 38) u102 102),Z2099,Z2099⟩,⟨(R u90 Z3009 90),Z6062,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z565,Z4036,Z6760,Z565⟩,⟨Z1287,(R Z4964 u87 87),(R Z7670 u116 116),Z1287⟩,⟨Z2343,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2343,Z2343⟩,⟨(R (R Z3225 u94 94) u118 118),Z6172,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R Z6406 u94 94),(R u65 Z67 65)⟩,⟨(R u79 Z747 79),(R (R Z4436 u38 38) u102 102),Z7026,(R u79 Z747 79)⟩,⟨(R Z1522 u26 26),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2547 49),(R (R Z5807 u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z247,Z3647,Z6534,Z247⟩,⟨(R u24 Z971 24),Z4747,(R Z7160 u116 116),(R u24 Z971 24)⟩,⟨(R Z1920 u102 102),(R (R Z5282 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z5978,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3816,Z6652,(R u1 Z421 1)⟩,⟨Z1108,(R Z4876 u106 106),(R (R Z7442 u94 94) u118 118),Z1108⟩,⟨Z2145,Z5416,Z2145,Z2145⟩,⟨Z3071,(R Z6094 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z606 108),Z4128,(R Z6816 u118 118),(R u108 Z606 108)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5007 u96 96),(R Z7704 u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨Z2377,Z5643,Z2377,Z2377⟩,⟨(R u127 Z3252 127),Z6204,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R Z6444 u118 118),(R u65 Z117 65)⟩,⟨(R u15 Z764 15),(R (R Z4527 u96 96) u106 106),Z7072,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z5828,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3692,(R Z6560 u116 116),(R Z295 u102 102)⟩,⟨(R u24 Z987 24),(R Z4777 u106 106),Z7226,(R u24 Z987 24)⟩,⟨Z2022,(R (R Z5320 u87 87) u106 106),Z2022,Z2022⟩,⟨(R (R Z2910 u88 88) u116 116),Z6004,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z472,Z3863,(R Z6695 u118 118),Z472⟩,⟨(R u24 Z1185 24),Z4905,(R Z7579 u94 94),(R u24 Z1185 24)⟩,⟨(R u108 Z2219 108),(R (R Z5458 u87 87) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3124,Z6124,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4220 u38 38) u102 102),Z6847,(R u79 Z647 79)⟩,⟨Z1399,Z5032,(R Z7746 u118 118),Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5690 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6232,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R Z6286 u118 118),(R u65 Z19 65)⟩,⟨Z704,(R Z4288 u106 106),Z6893,Z704⟩,⟨(R Z1445 u96 96),(R Z5073 u87 87),(R Z7796 u118 118),(R Z1445 u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z5737 u96 96) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z175,Z3578,(R Z6483 u116 116),Z175⟩,⟨(R Z885 u26 26),Z4632,(R Z7119 u94 94),(R Z885 u26 26)⟩,⟨(R u100 Z1798 100),(R (R Z5211 u87 87) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2712 49),Z5865,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z354,Z3739,(R Z6592 u116 116),Z354⟩,⟨Z1048,(R Z4807 u87 87),(R (R Z7290 u116 116) u118 118),Z1048⟩,⟨Z2066,Z5362,Z2066,Z2066⟩,⟨Z2976,Z6035,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z519 15),Z3984,Z6731,(R u15 Z519 15)⟩,⟨Z1247,(R Z4945 u106 106),Z7629,Z1247⟩,⟨Z2315,(R Z5502 u87 87),Z2315,Z2315⟩,⟨Z3188,Z6155,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3413,Z6328,(R u1 Z39 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4336 u38 38) u87 87) u102 102),(R Z6982 u94 94),(R u15 Z731 15)⟩,⟨Z1499,(R Z5100 u87 87),(R Z7850 u116 116),Z1499⟩,⟨(R u113 Z2535 113),(R (R Z5793 u38 38) u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3618,(R Z6512 u94 94),(R u1 Z211 1)⟩,⟨Z936,Z4712,(R Z7143 u118 118),Z936⟩,⟨Z1885,Z5254,Z1885,Z1885⟩,⟨Z2806,(R Z5947 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z397,Z3773,(R Z6623 u118 118),Z397⟩,⟨Z1085,(R Z4854 u96 96),Z7354,Z1085⟩,⟨Z2109,Z5393,Z2109,Z2109⟩,⟨(R u63 Z3023 63),Z6067,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z579,(R Z4064 u87 87),Z6775,Z579⟩,⟨(R u90 Z1322 90),(R (R Z4982 u38 38) u102 102),(R (R Z7685 u116 116) u118 118),(R u90 Z1322 90)⟩,⟨Z2348,(R Z5606 u96 96),Z2348,Z2348⟩,⟨(R (R Z3229 u94 94) u118 118),Z6184,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,Z6412,(R u65 Z71 65)⟩,⟨(R u79 Z751 79),Z4468,(R Z7036 u118 118),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5147 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3663,Z6539,(R Z269 u38 38)⟩,⟨(R u24 Z975 24),Z4752,(R Z7168 u118 118),(R u24 Z975 24)⟩,⟨Z1978,(R Z5294 u106 106),Z1978,Z1978⟩,⟨Z2860,(R Z5986 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z3829,(R Z6662 u116 116),(R u65 Z434 65)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4881,Z7446,(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2155,(R (R (R Z5434 u38 38) u87 87) u102 102),Z2155,Z2155⟩,⟨Z3089,Z6099,Z3089,Z3089⟩⟩,⟨⟨Z612,Z4160,(R Z6827 u118 118),Z612⟩,⟨Z1355,(R Z5011 u96 96),(R Z7719 u94 94),Z1355⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5656 u96 96) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z6212,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R Z6450 u94 94),(R u65 Z128 65)⟩,⟨(R u79 Z785 79),(R Z4546 u96 96),Z7078,(R u79 Z785 79)⟩,⟨Z1712,Z5183,Z1712,Z1712⟩,⟨(R Z2645 u116 116),(R Z5838 u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z299 u102 102),Z3699,(R Z6564 u118 118),(R Z299 u102 102)⟩,⟨Z998,Z4783,Z7237,Z998⟩,⟨Z2028,(R Z5326 u87 87),Z2028,Z2028⟩,⟨(R u49 Z2921 49),Z6015,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3873,Z6700,(R Z482 u26 26)⟩,⟨(R u24 Z1189 24),Z4917,(R Z7587 u94 94),(R u24 Z1189 24)⟩,⟨(R u108 Z2274 108),(R (R Z5463 u87 87) u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3138 63),(R Z6128 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4240,Z6862,(R u79 Z658 79)⟩,⟨Z1403,Z5042,Z7755,Z1403⟩,⟨Z2468,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2468,Z2468⟩,⟨(R u63 Z3274 63),Z6246,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,Z6298,(R u65 Z24 65)⟩,⟨Z712,Z4300,Z6900,Z712⟩,⟨Z1454,(R (R Z5079 u38 38) u102 102),Z7814,Z1454⟩,⟨(R u49 Z2520 49),(R Z5744 u96 96),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3589,(R Z6488 u118 118),(R u100 Z183 100)⟩,⟨(R Z889 u26 26),(R Z4657 u106 106),(R Z7124 u94 94),(R Z889 u26 26)⟩,⟨(R u100 Z1845 100),(R Z5219 u87 87),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2738 113),Z5872,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3756,Z6598,(R u24 Z365 24)⟩,⟨(R Z1072 u87 87),(R Z4812 u87 87),(R Z7305 u118 118),(R Z1072 u87 87)⟩,⟨Z2076,(R Z5367 u96 96),Z2076,Z2076⟩,⟨(R Z2987 u26 26),Z6042,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3992 u87 87),Z6738,(R u79 Z539 79)⟩,⟨(R Z1256 u26 26),Z4951,(R Z7634 u94 94),(R Z1256 u26 26)⟩,⟨Z2327,(R Z5506 u87 87),Z2327,Z2327⟩,⟨Z3195,(R Z6160 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R Z6339 u116 116),(R u1 Z43 1)⟩,⟨(R u15 Z735 15),(R Z4352 u87 87),Z6993,(R u15 Z735 15)⟩,⟨Z1508,(R (R Z5118 u38 38) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3633,(R (R Z6522 u94 94) u116 116),(R u65 Z225 65)⟩,⟨Z952,Z4733,(R Z7150 u118 118),Z952⟩,⟨(R Z1892 u38 38),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),Z5958,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3795,Z6628,(R Z403 u88 88)⟩,⟨(R u24 Z1089 24),(R Z4858 u96 96),Z7413,(R u24 Z1089 24)⟩,⟨(R Z2131 u106 106),(R Z5400 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3035 63),Z6072,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4086 u38 38) u102 102),Z6789,(R Z590 u44 44)⟩,⟨(R u90 Z1329 90),(R Z4991 u96 96),(R Z7690 u94 94),(R u90 Z1329 90)⟩,⟨Z2354,(R (R Z5622 u38 38) u102 102),Z2354,Z2354⟩,⟨(R u63 Z3239 63),(R Z6192 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z6420,(R u1 Z91 1)⟩,⟨(R u79 Z755 79),Z4500,Z7052,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5160 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z5817 u106 106),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R Z273 u38 38),Z3670,Z6546,(R Z273 u38 38)⟩,⟨Z979,(R Z4761 u106 106),(R Z7172 u118 118),Z979⟩,⟨Z1990,Z5307,Z1990,Z1990⟩,⟨(R u24 Z2875 24),Z5991,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R Z6667 u118 118),(R u65 Z446 65)⟩,⟨(R u24 Z1132 24),Z4891,(R Z7451 u118 118),(R u24 Z1132 24)⟩,⟨Z2189,(R (R Z5443 u87 87) u96 96),Z2189,Z2189⟩,⟨(R Z3096 u44 44),Z6106,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R (R Z6836 u94 94) u116 116),(R u15 Z621 15)⟩,⟨Z1369,(R (R Z5024 u38 38) u102 102),(R (R Z7731 u94 94) u116 116),Z1369⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5662 u96 96),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z6222 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6456,Z141⟩,⟨(R u79 Z791 79),(R (R (R Z4596 u38 38) u102 102) u106 106),(R Z7096 u94 94),(R u79 Z791 79)⟩,⟨(R Z1736 u36 36),Z5191,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R Z5843 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3708,Z6570,(R u15 Z309 15)⟩,⟨(R Z1017 u88 88),(R Z4788 u96 96),(R Z7247 u94 94),(R Z1017 u88 88)⟩,⟨Z2039,(R Z5345 u106 106),Z2039,Z2039⟩,⟨(R u49 Z2932 49),(R Z6020 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z3879,(R Z6706 u116 116),Z486⟩,⟨(R u24 Z1193 24),Z4925,Z7593,(R u24 Z1193 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3153 127),Z6132,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z678,Z4252,Z6870,Z678⟩,⟨Z1413,Z5048,(R Z7763 u116 116),Z1413⟩,⟨(R Z2477 u44 44),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3295 127),Z6256,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34984 ok34984)
