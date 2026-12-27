import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s35618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 909817289648767012) (lf 57349)) (node (lf 1351843) (lf 927820693713305616) (lf 1351843) (lf 1351843)) (node (lf 62127843434513) (lf 105015306608690) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275))) (node (node (lf 1188963496839159812) (lf 107212048072720) (lf 909820588183650346) (lf 1188963496839159812)) (node (lf 62125695688721) (lf 688172) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 1044912086343999500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 7748299118475156291592) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 123158389325868) (lf 9002902918560800620594) (lf 10403094675)) (node (lf 1116998273120780440) (lf 138554572243056) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925283) (lf 945860936114782244) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 8707601870102859120652) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1532059) (lf 136352529055828) (lf 1062964968028782672) (lf 1532059)) (node (lf 1630405) (lf 9150449851752004452406) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 129749620613168) (lf 16846250187) (lf 16846250187)) (node (lf 3375405) (lf 8707628896098669903892) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3211625) (lf 8117396144929766834212) (lf 1597579)) (node (lf 819750800901554310) (lf 9150593946049359642640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361377491) (lf 1004400582565707784) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 122610311200848) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 1098971775352045610) (lf 11476787339)) (node (lf 1089973376418857106) (lf 136351119769646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605909) (lf 860285395295158292) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 828737101985349640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876933) (lf 107214598209590) (lf 8707755016679445807160) (lf 10268876933)) (node (lf 1581243) (lf 1080963973643681836) (lf 1581243) (lf 1581243)) (node (lf 15906709733) (lf 860285396503117862) (lf 15906709733) (lf 15906709733)) (node (lf 17249018097) (lf 1062926485121531916) (lf 17249018097) (lf 17249018097))) (node (node (lf 1810573) (lf 1117015865977405536) (lf 1810573) (lf 1810573)) (node (lf 129207314800843) (lf 1116998268757901376) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554371817700) (lf 1062972119552196658) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522875) (lf 7748434233061047418900) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 990882084149657636) (lf 10000343173)) (node (lf 1053944579064422562) (lf 819738698689380376) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135043605) (lf 1062924286098661384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1099000918718709842) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 12215148598) (lf 990893079265738800) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 138550948364346) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 990873288258060308) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 909801896888844296) (lf 17249050861) (lf 17249050861))) (node (node (lf 7896026202252887867526) (lf 1135014320964337722) (lf 909834882237677636) (lf 7896026202252887867526)) (node (lf 11806492703664705568816) (lf 119852807913516) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6912794663) (lf 860285396771553322) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 9002893890470824935436) (lf 3383707) (lf 3383707))) (node (node (lf 1826977) (lf 100065222246416) (lf 1826977) (lf 1826977)) (node (lf 7315480589) (lf 9298122896727891165262) (lf 7315480589) (lf 7315480589)) (node (lf 16040714415) (lf 909834883244310596) (lf 16040714415) (lf 16040714415)) (node (lf 3227975) (lf 8117450179329202356244) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 1098969576328527910) (lf 10134560903)) (node (lf 26941189349415) (lf 7896134288639582126104) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843415) (lf 1004400582834143244) (lf 1843415) (lf 1843415)) (node (lf 136905775554793) (lf 5460866824533992112136) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 82209907429036952849072140) (lf 16107724912) (lf 115454224498736) (lf 82209907429036952849072140)) (node (lf 4362543159) (lf 14630469716) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 122606552743972) (lf 876647) (lf 876647)) (node (lf 909407) (lf 6789068428839538032652) (lf 909407) (lf 909407))) (node (node (lf 101715631349909) (lf 113262784577614) (lf 9003056050843736145988) (lf 101715631349909)) (node (lf 1613893) (lf 7600923345159537033262) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 107764957872176) (lf 16175145191) (lf 16175145191)) (node (lf 3359007) (lf 9003056020057410568204) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 981863889644126224) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 9150566962934502342742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 1098986069003329604) (lf 141303419347177) (lf 141303419347177)) (node (lf 3260753) (lf 9003056024455457079316) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1044925280483147812) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150512881256066826256) (lf 1351717) (lf 1351717)) (node (lf 62128917192721) (lf 120959097626716) (lf 62128917192721) (lf 62128917192721)) (node (lf 16309182643) (lf 990902975072010314) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268778629) (lf 1008913528579162128) (lf 1062942977795948586) (lf 10268778629)) (node (lf 62126769446929) (lf 16107044908) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003407855819) (lf 1098983321835044876) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 878301994572759086) (lf 9003001997752602951730) (lf 14161207443)) (node (lf 1531963) (lf 864786790262095916) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 990882084351082532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 765688905688498188) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1008923977362178134) (lf 1098999263142838352) (lf 14698373275)) (node (lf 1630345) (lf 8265105215404137693238) (lf 1630345) (lf 1630345)) (node (lf 1941613) (lf 882810542271004722) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 882786895388868628) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7453367401470543560740) (lf 1089541)) (node (lf 8486322024707295297670) (lf 10200907800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 1004410478170505224) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 129749620613200) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624500363) (lf 963877532842246168) (lf 9003074050948594499626) (lf 13624500363)) (node (lf 7852204083) (lf 113261912113206) (lf 7852204083) (lf 7852204083)) (node (lf 8389402717) (lf 882810540257738772) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227553884) (lf 945830694041813000) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 8707773031077955321912) (lf 3691192343)) (node (lf 16913006778) (lf 927847081589604396) (lf 16913006778) (lf 16913006778)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413)) (node (lf 17248952513) (lf 9002812825677532119052) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 1135039060579942512) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 9298122889031309770816) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211047) (lf 1004411580903374904) (lf 7584211047) (lf 7584211047)) (node (lf 3440961) (lf 7305739396888977145876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 8117513238520078680100) (lf 11074117765)) (node (lf 26941055131685) (lf 83568521216024) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 1099000913752653832) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1062972122370768988) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892722831) (lf 12886237248) (lf 909834881834975280) (lf 13892722831)) (node (lf 135802102669491) (lf 119859653066816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1062954525352886292) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 945830694042075144) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759285257) (lf 963877535526600768) (lf 9002920942854914785348) (lf 31337759285257)) (node (lf 12953526433) (lf 138546787287084) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 1004411579963850794) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 8707773006888699510796) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 9664364560) (lf 1826971) (lf 1826971)) (node (lf 7315628113) (lf 9298167932724164952142) (lf 7315628113) (lf 7315628113)) (node (lf 62129856946225) (lf 945863686705791044) (lf 62129856946225) (lf 62129856946225)) (node (lf 3162443) (lf 7748542319452104507412) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355835527) (lf 123156241842243) (lf 7453367402570055188518) (lf 13355835527)) (node (lf 131403384971407) (lf 1008889885857841176) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 882782499154460684) (lf 1761433) (lf 1761433)) (node (lf 136905775456441) (lf 6789032397843495747592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720655664502898824) (lf 16913031292) (lf 134148203872304) (lf 720655664502898824)) (node (lf 66524816023607) (lf 16912449620) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 1004403882979688484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 8559955859918876213260) (lf 2105583) (lf 2105583))) (node (node (lf 12416393365) (lf 1008919579315667022) (lf 945866977925791818) (lf 12416393365)) (node (lf 15369543813) (lf 8265006131814288850990) (lf 15369543813) (lf 15369543813)) (node (lf 16712081641) (lf 111063492804656) (lf 16712081641) (lf 16712081641)) (node (lf 3178789) (lf 6567779561946705330196) (lf 3178789) (lf 3178789))) (node (node (lf 1581217) (lf 1134986279256424464) (lf 1581217) (lf 1581217)) (node (lf 131405532717199) (lf 9298167937122211463254) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 108858027147334) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277139) (lf 747687703466000420) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 7231925407792333471780) (lf 1335429)) (node (lf 125355399856260) (lf 1080943082922999824) (lf 125355399856260) (lf 125355399856260)) (node (lf 63227757764691) (lf 1004384089891045384) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159701) (lf 1062960569982378058) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1006739467) (lf 1134996725959720976) (lf 8707691958588081111082) (lf 1006739467)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 738671709124853780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 7453223270889304653832) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 963877534318641198) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 12550824107) (lf 1008901980485435436) (lf 12550824107) (lf 12550824107)) (node (lf 7047258181) (lf 1062954526426628132) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 9002776796880513089548) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832328845) (lf 1008926174237950042) (lf 8707854110164899299410) (lf 14832328845)) (node (lf 15637979273) (lf 8855301948771138011194) (lf 15637979273) (lf 15637979273)) (node (lf 8389500973) (lf 1004411580500721714) (lf 8389500973) (lf 8389500973)) (node (lf 3424565) (lf 990873288056373268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 58827026571307) (lf 113259898847256) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327672045651) (lf 909832137216704520) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105316) (lf 990907373118521426) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3020038157) (lf 1080953530968047640) (lf 1044932977064558640) (lf 3020038157)) (node (lf 3825508373) (lf 131953610063926) (lf 3825508373) (lf 3825508373)) (node (lf 15101305051) (lf 909808494965243924) (lf 15101305051) (lf 15101305051)) (node (lf 16980599029) (lf 1098953083654111240) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268893319) (lf 878307492936286266) (lf 1062950674377605176) (lf 10268893319)) (node (lf 516143) (lf 1008911876090232876) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 1004418176765280294) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 8117396131735627300876) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 6715299469142098378768) (lf 188431) (lf 188431)) (node (lf 6241787979) (lf 9150666030031676768320) (lf 6241787979) (lf 6241787979)) (node (lf 16175194347) (lf 1004418177973239864) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 8117396136133673811988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 8707908128071660404772) (lf 13221798021)) (node (lf 59926403964965) (lf 1134990677302935576) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134471) (lf 860277698176778252) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 1062977062656868447) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 1335380) (lf 1062957271447273520) (lf 13892706439)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1098959680724262932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 9002956938666584981512) (lf 1056887) (lf 1056887))) (node (node (lf 10330428900450345582600) (lf 1008913531800387648) (lf 1062957271447371844) (lf 10330428900450345582600)) (node (lf 565315) (lf 1135026961187029036) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 1062942977796333610) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 1044912086343876620) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 131951059927056) (lf 1564815) (lf 1564815)) (node (lf 6241689613) (lf 1080981565829988436) (lf 6241689613) (lf 6241689613)) (node (lf 62129722695729) (lf 1004423676336767044) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391821) (lf 1044916484390387732) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 89619861700624) (lf 1062940778772955174) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 8265123213309972791320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950489) (lf 909804096918732812) (lf 16711950489) (lf 16711950489)) (node (lf 16712114409) (lf 9002641686692668473352) (lf 16712114409) (lf 16712114409))) (node (node (lf 87970662170760) (lf 102265520603180) (lf 1098999263142838320) (lf 87970662170760)) (node (lf 8120639513) (lf 138552827412566) (lf 8120639513) (lf 8120639513)) (node (lf 1876163) (lf 891802892548751396) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 738667307924226060) (lf 2056431) (lf 2056431))) (node (node (lf 12416393353) (lf 1117005970372755534) (lf 1098989367538090058) (lf 12416393353)) (node (lf 12027664488512300269574) (lf 927837186387722286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 14965932080) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 7453223277486374420500) (lf 3326245) (lf 3326245))) (node (node (lf 12953329809) (lf 9150404794865009737744) (lf 12953329809) (lf 12953329809)) (node (lf 1071978770998050958) (lf 9150593986731289870426) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 990900776048754758) (lf 7852679251) (lf 7852679251)) (node (lf 3408215) (lf 765702101975515172) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 7231952429390097743908) (lf 1335431)) (node (lf 10847144907794593103878) (lf 8855401004873196158992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 860280996443275272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306045013) (lf 1099000918181838922) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9597722763) (lf 107212584615960) (lf 8707773023381373927466) (lf 9597722763)) (node (lf 133602945163411) (lf 117659421818926) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 860280997248581652) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 9002749773083725561864) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677893637) (lf 1080971124630487086) (lf 8117450199120411656248) (lf 1677893637)) (node (lf 16845856939) (lf 864791188308672556) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 1098968476817285156) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 909804095509233676) (lf 17249050873) (lf 17249050873))) (node (node (lf 1810593) (lf 1135026965952036954) (lf 9003074085033454960744) (lf 1810593)) (node (lf 6107553867) (lf 8855365002464456196160) (lf 6107553867) (lf 6107553867)) (node (lf 1135039063399416036) (lf 1044940128856637490) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 6789203541226405904404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 909817290051633188) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 131951596797976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 990896930509520904) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 1062964968028889170) (lf 7986667575) (lf 7986667575))) (node (node (lf 79174300680324) (lf 548908) (lf 891813885987192880) (lf 79174300680324)) (node (lf 1387172460663029780) (lf 12482936890) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1826911) (lf 945860935041040404) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 882780299124572168) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642899) (lf 1008913531397734458) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 1564847) (lf 113255335444524) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 1098983323579875366) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 882782498147827724) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 8855121781696298680336) (lf 1319067) (lf 1319067)) (node (lf 7315480645) (lf 1008919572671791182) (lf 7315480645) (lf 7315480645)) (node (lf 16040943823) (lf 1099000916973879352) (lf 16040943823) (lf 16040943823)) (node (lf 3293509) (lf 7305793440084505690132) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 828753594659766310) (lf 2617319431)) (node (lf 59926672416781) (lf 9150404799263056248856) (lf 59926672416781) (lf 59926672416781)) (node (lf 16577650839) (lf 1004396184787566604) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515448) (lf 1099005867393450088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26939175837705) (lf 14631329882) (lf 111056043720752) (lf 26939175837705)) (node (lf 9076653869361651925142) (lf 131955220676686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564941984) (lf 860280998322323492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 9003074032256896827400) (lf 1007727) (lf 1007727))) (node (node (lf 101715094462601) (lf 1135012670153392192) (lf 9002956971651933814852) (lf 101715094462601)) (node (lf 1614019) (lf 1117024657037197356) (lf 1614019) (lf 1614019)) (node (lf 1621357445551800420) (lf 105015306240048) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153))) (node (node (lf 2214797329) (lf 837748699420786704) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285802479628) (lf 1117015860944044116) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 111225898279995991999184976) (lf 1062957277017636932) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3457359) (lf 9002956945263654748180) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9739988966106397196292) (lf 837759150552727568) (lf 801734195516145706) (lf 9739988966106397196292)) (node (lf 26941189365777) (lf 12214255660) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398278219) (lf 945832893937762316) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 6789068426640514777096) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 13086916652) (lf 828760193340211250) (lf 3422724115)) (node (lf 136901614297241) (lf 131956428636256) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 1004413778584485924) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 7305649320498383061004) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 119859854393428) (lf 9003002010946742485066) (lf 6107389979)) (node (lf 13893165191) (lf 1116988373153251374) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 122610311200816) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 8707601874500905631764) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 7583965263) (lf 105012756471820) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 1062958370959122502) (lf 16577896691) (lf 16577896691)) (node (lf 3359067) (lf 801730896981262372) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 90165322580004) (lf 155653)) (node (lf 1368227) (lf 7896134284241535614992) (lf 1368227) (lf 1368227)) (node (lf 7584096337) (lf 105015709261880) (lf 7584096337) (lf 7584096337)) (node (lf 16577880243) (lf 111057050402890) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731907719) (lf 963877532305375248) (lf 93463857463338) (lf 9731907719)) (node (lf 35737416605713) (lf 14362001452) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733439179) (lf 1044957718492545036) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 8117233999950018412552) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 136350381572140) (lf 9002920932959310135346) (lf 12013707411)) (node (lf 136351858475160) (lf 138555109113976) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990851) (lf 945846088077295652) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 9002749775282748817420) (lf 2105473) (lf 2105473))) (node (node (lf 1794203) (lf 138551552344148) (lf 1098993765584617552) (lf 1794203)) (node (lf 15637995717) (lf 8265069186607118663734) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 134153237332016) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 9002776801278559600660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3309929) (lf 8560118002699601379364) (lf 1335443)) (node (lf 1035927981531652258) (lf 9150666003643397701648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410953375891) (lf 1004403881100640264) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 127556167467088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 927848735823216664) (lf 8707809052178392956970) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 138550143057966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369947) (lf 1004400583371014164) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 882780298319101960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83572884127876) (lf 963877534855512118) (lf 9002902921859335503928) (lf 83572884127876)) (node (lf 16980123835) (lf 1116992771199516716) (lf 16980123835) (lf 16980123835)) (node (lf 16443580645) (lf 1004400584578973734) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 1098955282677366796) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889287708812) (lf 1135030262339436640) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 120410416439435) (lf 1135012667535818816) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168868) (lf 1098983324385181746) (lf 138554573168868) (lf 138554573168868)) (node (lf 3350935) (lf 8707664924895688933396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 1044925280483409956) (lf 11074084997)) (node (lf 1053937981793255562) (lf 837753097467297816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509879364) (lf 1062972116733624328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 1044956066809110620) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 13087719478) (lf 1044936275599491120) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 113262583201856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1004423673115541524) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 7748542312855034740744) (lf 17249050845) (lf 17249050845))) (node (node (lf 1253401) (lf 927847087293972544) (lf 7748542345840383574084) (lf 1253401)) (node (lf 11806492703664705568800) (lf 123151745450028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 860288695306485802) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 909804095912099852) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 102264245534736) (lf 1269911) (lf 1269911)) (node (lf 6241787973) (lf 8265123242996786741326) (lf 6241787973) (lf 6241787973)) (node (lf 8855513644349823500462) (lf 1004413780731969604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260743) (lf 9002893894868871446548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 9002812839971183280166) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 8265069170114444247064) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16711950551) (lf 860288693293219852) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 6051162634893771505672) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429036952849072136) (lf 16644333688) (lf 120952453726256) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 15033172052) (lf 3825655833) (lf 3825655833)) (node (lf 942183) (lf 860285396368900132) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 7231790286609372577804) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780629) (lf 963883583041880142) (lf 9003074065242245660740) (lf 10805780629)) (node (lf 6778691653) (lf 864786791604420654) (lf 6778691653) (lf 6778691653)) (node (lf 136905372803301) (lf 107758515421232) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408159) (lf 9003074034455920082956) (lf 3408159) (lf 3408159))) (node (node (lf 6510092321) (lf 1008885487811002384) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 9298140915524447191126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 1099000917779185732) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3293521) (lf 9003074038853966594068) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1062939679261065252) (lf 1106053)) (node (lf 10773348923200854310916) (lf 963849490866536464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396716473473078771728) (lf 1004379691844468744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056519836713138) (lf 1004423676739420234) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268844169) (lf 1080953530431176720) (lf 1098971775351783466) (lf 10268844169)) (node (lf 11216124835161333678124) (lf 16643981356) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 138003407855771) (lf 1098955282677751820) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 6272631650169745866760) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 8707908135768241799218) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 927837185984806956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 1004423674189283364) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 6789167508031340363788) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094669) (lf 1080981571400237142) (lf 1062977062656868432) (lf 10403094669)) (node (lf 15637995657) (lf 8265123229802647207990) (lf 15637995657) (lf 15637995657)) (node (lf 8389533805) (lf 882803389875388466) (lf 8389533805) (lf 8389533805)) (node (lf 3244337) (lf 909808493555744788) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3375473) (lf 882795692287361060) (lf 872488965)) (node (lf 1400875) (lf 95667712540696) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 891817738707189768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 138555110105330) (lf 129757338239056) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7453250302387237781643) (lf 981891931351760920) (lf 828760191729549360) (lf 7453250302387237781643)) (node (lf 3422855189) (lf 12214501430) (lf 3422855189) (lf 3422855189)) (node (lf 8389369941) (lf 1004410478975811604) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 990866690986606600) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5838675991) (lf 1080963977066709046) (lf 945857082321141816) (lf 5838675991)) (node (lf 532543) (lf 105558753935404) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1004411579695415334) (lf 15906676933) (lf 15906676933)) (node (lf 17248821441) (lf 7231952416195958210572) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 1053962173196812426) (lf 8265123235300205346880) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 105015709139000) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 7453313349478921994260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 9002956954059747770404) (lf 13221601413)) (node (lf 26941055131661) (lf 1008889885857513496) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426781003847) (lf 860268902083624972) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 1098999263142862940) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 13087801408) (lf 107757508788272) (lf 11745222795)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1062930883168428052) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 990866690986868744) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428900450345598996) (lf 981890282822516800) (lf 945863679390908484) (lf 10330428900450345598996)) (node (lf 17248559289) (lf 1008923970718318636) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 93464864358442) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 9002920912068589207564) (lf 3293453) (lf 3293453))) (node (node (lf 1237135) (lf 117657408552976) (lf 1237135) (lf 1237135)) (node (lf 6241787917) (lf 9150666037728258162766) (lf 6241787917) (lf 6241787917)) (node (lf 62129856913457) (lf 945863680263340100) (lf 62129856913457) (lf 62129856913457)) (node (lf 3244363) (lf 9002920916466635718676) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 878285499884830736) (lf 882796791798988838) (lf 11208417415)) (node (lf 131403384938639) (lf 8043744270026546003992) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868569) (lf 1004410478438940684) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 630578719991365640) (lf 16712130745) (lf 16712130745))) (node (node (lf 720655664502898824) (lf 95668450738220) (lf 990907372917112880) (lf 720655664502898824)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 882810541331480612) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 8707529812508821061644) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349897) (lf 1080977171206242382) (lf 990902974870585418) (lf 101715631349897)) (node (lf 125357547602052) (lf 8855301942174068244526) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 122609103093808) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 6789140490831622602772) (lf 3195173) (lf 3195173))) (node (node (lf 1843361) (lf 7084333429808762830864) (lf 1843361) (lf 1843361)) (node (lf 131405532684431) (lf 9150666042126304673878) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541480) (lf 122608834707526) (lf 140753663541480) (lf 140753663541480)) (node (lf 3424597) (lf 765702099828031524) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 7305712384087305895972) (lf 1597573)) (node (lf 125355399856260) (lf 1116971880478834704) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834460741651) (lf 738665112055087112) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121131123) (lf 1062972121162809418) (lf 8121131123) (lf 8121131123))) (node (node (lf 2885787659) (lf 10939990040) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 3959873587) (lf 105564793733166) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1004392886789505044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 738665111048454152) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 981891932828155950) (lf 7453367412465659838520) (lf 1220629)) (node (lf 12550824091) (lf 1080959575597105196) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 1062939679261450276) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 801717702841729036) (lf 8657969249) (lf 8657969249))) (node (node (lf 1810587) (lf 1008926176385433690) (lf 9003002015344788996178) (lf 1810587)) (node (lf 1908873) (lf 981886979388637242) (lf 1908873) (lf 1908873)) (node (lf 110016824881924623630630956) (lf 97862910869554) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359031) (lf 1044916484390125588) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 8707745998485074772004) (lf 1409392645)) (node (lf 58827831894059) (lf 10201235480) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995624981) (lf 74773166686216) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1004423677276291154) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 1080971123154092056) (lf 1062947375842476080) (lf 9887652990688889487364)) (node (lf 7852204069) (lf 136351656640566) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 1004413777510744084) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 8560090965708674318344) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282175639) (lf 927848738104918074) (lf 1098979471933440056) (lf 12282175639)) (node (lf 1581247) (lf 1080969471201902636) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 1004423674323501094) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 8707691942095406694412) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 7084234350616960499728) (lf 778263) (lf 778263)) (node (lf 7315529803) (lf 9298239982621621616704) (lf 7315529803) (lf 7315529803)) (node (lf 16175194343) (lf 1004423675531460664) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 8560117993903508357140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 9003074047650059616292) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 7084333434206809341976) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650899) (lf 738667311078342668) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 1062977070374420584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892968591) (lf 1597524) (lf 1098986069003108400) (lf 13892968591)) (node (lf 135801968320663) (lf 13825114190) (lf 135801968320663) (lf 135801968320663)) (node (lf 106390194929471084095471648) (lf 1099000914557960212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056879) (lf 9003001974662858768392) (lf 1056879) (lf 1056879))) (node (node (lf 84122774184073) (lf 1080969474624847936) (lf 1098986069003206724) (lf 84122774184073)) (node (lf 581699) (lf 1080987063388209196) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1062972119015325738) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 1062926485121794060) (lf 3522833) (lf 3522833))) (node (node (lf 1826959) (lf 136349106503696) (lf 1826959) (lf 1826959)) (node (lf 7315431437) (lf 1117010363385823316) (lf 7315431437) (lf 7315431437)) (node (lf 62129722499121) (lf 1044942878508122180) (lf 62129722499121) (lf 62129722499121)) (node (lf 3457357) (lf 1062930883168305172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 107212047745040) (lf 1098969576328790054) (lf 1122313)) (node (lf 1071961176664227982) (lf 8855446045267516456984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2039961) (lf 1004413776973873164) (lf 2039961) (lf 2039961)) (node (lf 136905641238713) (lf 6051198663690790535176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 87970662154376) (lf 105564055535660) (lf 1062977062656868400) (lf 87970662154376)) (node (lf 66524816023577) (lf 131956025983066) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876131) (lf 1004411579561197604) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 6567779557548658819084) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 1135020366734786638) (lf 8117513259410799607882) (lf 6789122479188201341064)) (node (lf 12027736546106338197510) (lf 9150512897748741242926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 122609640030256) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 738671708118220820) (lf 3162407) (lf 3162407))) (node (node (lf 15100813457) (lf 7600923328666862616592) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998018190) (lf 9150666047623862812768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 1004423676470984774) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 8117333094534983532580) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 7305739405685070168100) (lf 1597575)) (node (lf 10847144912192639614982) (lf 8265123208911926280208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 105012487651336) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131109) (lf 115455096930384) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 878297595049787416) (lf 9002920928561263624234) (lf 10403029131)) (node (lf 837769598262853778) (lf 119858445107246) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 105013292957716) (lf 6510321755) (lf 6510321755)) (node (lf 16846119099) (lf 765686706665242632) (lf 16846119099) (lf 16846119099))) (node (node (lf 5704458261) (lf 1116999921649516590) (lf 8707746009480191049784) (lf 5704458261)) (node (lf 138001260109995) (lf 100061195714604) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 1099000915631702052) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 76971183046668) (lf 17249050865) (lf 17249050865))) (node (node (lf 1220749) (lf 1080987066810892384) (lf 1220749) (lf 1220749)) (node (lf 58829174300683) (lf 963875879145603136) (lf 58829174300683) (lf 58829174300683)) (node (lf 1135039063399416036) (lf 1044957721042681906) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359035) (lf 7231925398996240449556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 8117477209723059650596) (lf 4630683653)) (node (lf 102816082649227) (lf 136349643374616) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 1004423672310235144) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 1062972121699680338) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 1597484) (lf 909828284765110320) (lf 1171471)) (node (lf 1387172460662915092) (lf 123157785346106) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 7748515291257270468616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159239) (lf 1080971125435793466) (lf 8707908139066776682552) (lf 12282159239)) (node (lf 1581121) (lf 1008919572671741996) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 8117450174931155845132) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 9150269686876188377104) (lf 1319063) (lf 1319063)) (node (lf 5033730061) (lf 1080977167783460942) (lf 5033730061) (lf 5033730061)) (node (lf 16040943791) (lf 891820484734795844) (lf 16040943791) (lf 16040943791)) (node (lf 3342661) (lf 7453367392674450538516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 909818389160394790) (lf 4764803079)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804116164807) (lf 105012756086796) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872496543863466164280) (lf 1099008064269221996) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 44531361882121) (lf 15033720928) (lf 990902974870536240) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 136353267253326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 6051198665889813790732) (lf 1007711) (lf 1007711))) (node (node (lf 10268893321) (lf 1135014321366990912) (lf 8707854102468317904964) (lf 10268893321)) (node (lf 1630403) (lf 1135043453861691436) (lf 1630403) (lf 1630403)) (node (lf 1621361843598311524) (lf 122607492284464) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424537) (lf 8707854071681992327180) (lf 3424537) (lf 3424537))) (node (node (lf 4362346521) (lf 864770297587662864) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 1117024657037197396) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 1062957271447494724) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490127) (lf 8707854076080038838292) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188959098322862084) (lf 864780748316999696) (lf 828755793683021866) (lf 1188959098322862084)) (node (lf 62125695688749) (lf 12482723884) (lf 62125695688749) (lf 62125695688749)) (node (lf 50033349713947) (lf 1004418175020449804) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018041) (lf 7231790284410349322248) (lf 17249018041) (lf 17249018041))) (node (node (lf 5570207763) (lf 119857706909740) (lf 8707691962986127622194) (lf 5570207763)) (node (lf 136902151184537) (lf 136354475212896) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892515) (lf 105014366961700) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 7453223273088327909388) (lf 1958111) (lf 1958111))) (node (node (lf 10404369013426299748362) (lf 123156241842260) (lf 9003074068540780544074) (lf 10404369013426299748362)) (node (lf 14430036103) (lf 9150593962542034059310) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 127556167467056) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 9002749779680795328532) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 5436465169) (lf 105013293342740) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 1062972120894373958) (lf 16846332147) (lf 16846332147)) (node (lf 3391835) (lf 828752495148138532) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 945846087204601892) (lf 548869)) (node (lf 1400995) (lf 8043708236831480463376) (lf 1400995) (lf 1400995)) (node (lf 6510223377) (lf 107764958093380) (lf 6510223377) (lf 6510223377)) (node (lf 16846315731) (lf 122609103142986) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268778631) (lf 981891930814890000) (lf 990885382684278826) (lf 10268778631)) (node (lf 62126769446957) (lf 14630469676) (lf 62126769446957) (lf 62126769446957)) (node (lf 138003542139083) (lf 1062926485121916940) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 8559955857719852957704) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 136352529055788) (lf 1098976173398556722) (lf 14161191059)) (node (lf 1116998273120780440) (lf 819750793317302316) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990819) (lf 1004418176631062564) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 7231871351402665394188) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 1044956066809086032) (lf 12550627475)) (node (lf 13356277897) (lf 1008906378532257846) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 134155384815664) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 801722100888240148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8707691955289546227748) (lf 1597587)) (node (lf 1035923583015338118) (lf 9298239956233342550032) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970954113218) (lf 882810539452432392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028069) (lf 127550328922192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11476885643) (lf 107212584943640) (lf 8707854088174666743850) (lf 11476885643)) (node (lf 3825623077) (lf 102266795671606) (lf 3825623077) (lf 3825623077)) (node (lf 6510321749) (lf 828743701672427540) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227619436) (lf 909801896485978120) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1237015) (lf 981891933365026870) (lf 909828285167910968) (lf 1237015)) (node (lf 2072763) (lf 102260219002924) (lf 2072763) (lf 2072763)) (node (lf 15638241477) (lf 860288695038050342) (lf 15638241477) (lf 15638241477)) (node (lf 17249018049) (lf 8560090967907697573900) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 1135030264486920288) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 8043744292016778559552) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1099000916571226162) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 9002812830075578630164) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 1062939679261327396) (lf 13221568645)) (node (lf 1053944578863022218) (lf 864774695634173976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509879316) (lf 1098983321566609416) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 1044957723861254236) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 12483584058) (lf 1062950674377408560) (lf 9731956871)) (node (lf 101717107957927) (lf 12885590080) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1044916484390510612) (lf 1827035) (lf 1827035)) (node (lf 139104664527069) (lf 8707773004689676255240) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 927848738507571264) (lf 8117477227315245695044) (lf 13745439023113)) (node (lf 11806492703664705503264) (lf 131948912214060) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 7748542315054057996300) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 105562780467216) (lf 1269903) (lf 1269903)) (node (lf 7315529797) (lf 8855446074954330406990) (lf 7315529797) (lf 7315529797)) (node (lf 1974385) (lf 107758515519556) (lf 1974385) (lf 1974385)) (node (lf 3293511) (lf 7748524305053594992660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 96218744414351) (lf 8855364980474223640600) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255833) (lf 1004403881369075724) (lf 15101255833) (lf 15101255833)) (node (lf 136905775554745) (lf 6272523563778688778248) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 79724190736521) (lf 16644595832) (lf 127550328799280) (lf 79724190736521)) (node (lf 8120639543) (lf 16107044948) (lf 8120639543) (lf 8120639543)) (node (lf 843843) (lf 1004400584444756004) (lf 843843) (lf 843843)) (node (lf 2105595) (lf 7748299120674179547148) (lf 2105595) (lf 2105595))) (node (node (lf 101715094446217) (lf 981897981551394894) (lf 990900775847329862) (lf 101715094446217)) (node (lf 5704818693) (lf 7896071250339426730030) (lf 5704818693) (lf 5704818693)) (node (lf 16175145189) (lf 122608700391472) (lf 16175145189) (lf 16175145189)) (node (lf 3490079) (lf 6272631656766815633428) (lf 3490079) (lf 3490079))) (node (node (lf 1319065) (lf 1080943082922672144) (lf 1319065) (lf 1319065)) (node (lf 131405532717255) (lf 8855446079352376918102) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 909835982755938374) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3162451) (lf 747687701318516772) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1098968476816900132) (lf 1138821)) (node (lf 11074289796) (lf 981863889644453904) (lf 11074289796) (lf 11074289796)) (node (lf 1728595) (lf 860268901815189512) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1044946171204460618) (lf 2007157) (lf 2007157))) (node (node (lf 684626317392527492) (lf 1080971122617221136) (lf 7231952432688632627242) (lf 684626317392527492)) (node (lf 11216124826914795126800) (lf 16912449580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956933029675210) (lf 1099000914021089292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 738665108900970504) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 927848737299611694) (lf 9003056040948131495986) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 95663149137964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 1044940127917113380) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 765688907835981836) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269909) (lf 1117010368419266646) (lf 1099005860212703312) (lf 1269909)) (node (lf 1908933) (lf 8855446061760190873654) (lf 1908933) (lf 1908933)) (node (lf 68727060930605) (lf 1004410480989077554) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 81369229557780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 7748515306650433257508) (lf 1409359877)) (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929206034056095482002) (lf 891787499385962504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136355885498596) (lf 134148203995216) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1155085) (lf 1008895936929988632) (lf 97861903990832) (lf 1155085)) (node (lf 7852154917) (lf 117659958689846) (lf 7852154917) (lf 7852154917)) (node (lf 12839492374438441861204) (lf 891794096455729172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025498824900700) (lf 1044909887320358920) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 990893079265935416) (lf 5838921751)) (node (lf 516155) (lf 963875879145439276) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 1004413778718703654) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 7453313345080875483148) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 83572547584016) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 8855419045659984740416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 101161445752888) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 828743700665794580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8707854084876131860516) (lf 11074183301)) (node (lf 59926672416811) (lf 1080947480969183256) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248672278) (lf 666609717040283660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 13826023502) (lf 945863679390810160) (lf 13892706443)) (node (lf 135802102669479) (lf 131954281152576) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695248) (lf 1062972117538930708) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9445872513900345131228) (lf 1062924286098538504) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428896601853558792) (lf 981891934036115520) (lf 990899676335702084) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 1080981565829988396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 990885382885965866) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 945832893065330700) (lf 3375377) (lf 3375377))) (node (node (lf 1564823) (lf 119856431841296) (lf 1564823) (lf 1564823)) (node (lf 7315529741) (lf 981902372551442516) (lf 7315529741) (lf 7315529741)) (node (lf 70926084186217) (lf 1004418178778546244) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 945837291111841812) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 909818389563260966) (lf 13355901063)) (node (lf 855780147877691534) (lf 8265105198911463276568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2040033) (lf 891789698409218060) (lf 2040033) (lf 2040033)) (node (lf 141303956283625) (lf 8117197971152999383048) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 79724123619464) (lf 100066497314860) (lf 1098993765584617520) (lf 79724123619464)) (node (lf 4362543129) (lf 131955757547606) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 882795693293994020) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 9002677717688710758412) (lf 2105535) (lf 2105535))) (node (node (lf 10805780617) (lf 1080977173353726030) (lf 1044946171204337738) (lf 10805780617)) (node (lf 1630279) (lf 9150449847353957941294) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 12818448432) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 7231862348601457147924) (lf 3227941) (lf 3227941))) (node (node (lf 10805780625) (lf 8855220860888101011472) (lf 10805780625) (lf 10805780625)) (node (lf 1071978770998051014) (lf 9298276023513268551766) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663525096) (lf 945864779774967878) (lf 140753663525096) (lf 140753663525096)) (node (lf 3490133) (lf 6567806592340562624548) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 801730898994544676) (lf 1138823)) (node (lf 1368103) (lf 1134986279256752144) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 1004392885984198664) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 1098989372571549770) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033385995) (lf 13087473688) (lf 882798990822244394) (lf 5033385995)) (node (lf 92487031319406406267060242) (lf 113261375242286) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9224371956382669815962) (lf 860278798225293332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8117306057544056471560) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893651) (lf 1008901984982138926) (lf 882806687403638840) (lf 1677893651)) (node (lf 16845856947) (lf 1116988373152940076) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 1062972118612672548) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 828739301008605196) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319061) (lf 1080983770423492698) (lf 9003074072938827055186) (lf 1319061)) (node (lf 127556637982856) (lf 927847081992372288) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091627) (lf 990896933328093234) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 1062930883168043028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 9002893903664964468772) (lf 2483134469)) (node (lf 58827026554891) (lf 117657945423896) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327135158341) (lf 945860934235734024) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1044950569250971730) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940491) (lf 360483) (lf 1098976173398310960) (lf 9731940491)) (node (lf 7852204053) (lf 138550679928886) (lf 7852204053) (lf 7852204053)) (node (lf 16980386013) (lf 81370236452884) (lf 16980386013) (lf 16980386013)) (node (lf 16980599021) (lf 9002812823478508863496) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429659287) (lf 107214866645050) (lf 9002956965054864048184) (lf 14429659287)) (node (lf 1564859) (lf 1116998268757737516) (lf 1564859) (lf 1564859)) (node (lf 9003074085041038983332) (lf 1044957720237375526) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 9002839847275296391180) (lf 3227907) (lf 3227907))) (node (node (lf 778255) (lf 7600743184681767469072) (lf 778255) (lf 778255)) (node (lf 5436432397) (lf 963883575726997582) (lf 5436432397) (lf 5436432397)) (node (lf 16175194319) (lf 1062972119954849848) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 8707691946493453205524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3441021) (lf 765703199339659302) (lf 1105927)) (node (lf 26941055082509) (lf 7084369463003828371480) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134423) (lf 1004392886252634124) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 1099005865245966440) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7600842263877932630150) (lf 14362632278) (lf 108857020432432) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 119860592590926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450596896) (lf 860278799299035172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056863) (lf 8707908112678497615880) (lf 1056863) (lf 1056863))) (node (node (lf 101715094462613) (lf 1080971125838446656) (lf 8117513256112264724548) (lf 101715094462613)) (node (lf 614467) (lf 1117015860944044076) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 1098983323848310826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 1098955282677628940) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 138548129792016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628045) (lf 1008926169741606996) (lf 7315628045) (lf 7315628045)) (node (lf 70926084153393) (lf 1044942872669577284) (lf 70926084153393) (lf 70926084153393)) (node (lf 3359055) (lf 1098959680724140052) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271623) (lf 878297594512916496) (lf 9003001991155533185062) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 9150666008041444212760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354475983000) (lf 76972189941772) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712114361) (lf 666607514862911496) (lf 16712114361) (lf 16712114361))) (node (node (lf 1204243) (lf 107215269134380) (lf 1099005860212703280) (lf 1204243)) (node (lf 106115288719513) (lf 136354072559706) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 909832139095752740) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 6789140486433576091660) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1135020368882270286) (lf 9002956974950468698186) (lf 1269787)) (node (lf 12027736550504384708614) (lf 981880382318870574) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 120959097602096) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 7748371182666264117268) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 864770298930003984) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092016033906830) (lf 9298240000213807661152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332435) (lf 1044943972181205062) (lf 8255332435) (lf 8255332435)) (node (lf 3490135) (lf 8707628904894762926116) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 7453313358275015016484) (lf 1204363)) (node (lf 100617059360903) (lf 8855419019271705673744) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020455122562727954) (lf 122604673695752) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121131093) (lf 122609640030288) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 1044928579018293290) (lf 11476770955)) (node (lf 1089973376620322978) (lf 123156980039726) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 81370236190740) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 8707628889501600137224) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981044251920580612) (lf 878307492667850806) (lf 9002893914660080746552) (lf 10182981044251920580612)) (node (lf 138001260109979) (lf 963870381587218476) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564517) (lf 1004396186532397094) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 990868890009862156) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832279693) (lf 1080987068958376032) (lf 14832279693) (lf 14832279693)) (node (lf 58829979607051) (lf 1008911876090396736) (lf 58829979607051) (lf 58829979607051)) (node (lf 131957302051044) (lf 1062954527366152242) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391803) (lf 7305712375291212873748) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707773020082839044132) (lf 4630814725)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995510293) (lf 1044909887320743944) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1098993770618060882) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 11678277678) (lf 101160438923312) (lf 3154255887)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 17249050869) (lf 9002893888271801679880) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 7453376426261984362564) (lf 14429642887)) (node (lf 35737953509409) (lf 1080977167783411756) (lf 35737953509409) (lf 35737953509409)) (node (lf 7047274567) (lf 105014769352746) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 8560172032700990390284) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 9664036880) (lf 1319055) (lf 1319055)) (node (lf 7315628107) (lf 8265105228598277226574) (lf 7315628107) (lf 7315628107)) (node (lf 16040911055) (lf 1004411581708681284) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 882786896194338836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 91264834207782) (lf 4765048839)) (node (lf 11068262641749675245580) (lf 8855301930079440338968) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135804116164759) (lf 122604942131212) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417144) (lf 1099008059235991647) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44533509398541) (lf 15033983072) (lf 1062960569982206000) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 105014366699556) (lf 876645) (lf 876645)) (node (lf 974959) (lf 6272559594774731063308) (lf 974959) (lf 974959))) (node (node (lf 12416393367) (lf 113255335444515) (lf 9003002007648207601732) (lf 12416393367)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 1621361844068098148) (lf 105015708942384) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490073) (lf 9003001976861882023948) (lf 3490073) (lf 3490073))) (node (node (lf 6509830169) (lf 927820693310373904) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 1135039055815114836) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991730552880) (lf 1062972120760156228) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178833) (lf 9003001981259928535060) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1188963496369373188) (lf 878307490117713936) (lf 882798990016774186) (lf 1188963496369373188)) (node (lf 35737416622097) (lf 12885426220) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626072694811) (lf 990868890211549196) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712016057) (lf 7453151213295266594824) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570453523) (lf 119859854393388) (lf 9002839868166017318962) (lf 5570453523)) (node (lf 105565532897432) (lf 138553498501216) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990891) (lf 90166329475108) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 738667310071709708) (lf 1958079) (lf 1958079))) (node (node (lf 1269907) (lf 123158389325908) (lf 990907372917112912) (lf 1269907)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 127550328922160) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 747678905225494548) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 9150449830861283524624) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 122606552866852) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 1098987173548294214) (lf 16443662547) (lf 16443662547)) (node (lf 3440987) (lf 882795691481890852) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 990882084149395492) (lf 155655)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 7583965201) (lf 122608834625599) (lf 7583965201) (lf 7583965201)) (node (lf 16846315699) (lf 1004418179181199434) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907717) (lf 1008895936393117712) (lf 1044928579018031146) (lf 9731907717)) (node (lf 62125695672337) (lf 15033172012) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 8707529810309797806088) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 138549404860460) (lf 9002956961756329164850) (lf 12013723795)) (node (lf 136352328261784) (lf 837765192095219756) (lf 136352328261784) (lf 136352328261784)) (node (lf 1597603) (lf 990896932388569124) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 747674509326467084) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1008923975214694486) (lf 1062970465587003472) (lf 14698111123)) (node (lf 1908935) (lf 8043744286519220420662) (lf 1908935) (lf 1908935)) (node (lf 9224444023324234301610) (lf 860288695843356722) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 828743699055116308) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 9002839860469435924516) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 9298275985030361579536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 882780300131205128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 127558314950736) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624369291) (lf 963859940656201752) (lf 9003001993354556440618) (lf 13624369291)) (node (lf 3825623061) (lf 105565330604086) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057749) (lf 1004403881905946644) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619420) (lf 74772159791112) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1677910035) (lf 1008906383028650038) (lf 8117477220718175928376) (lf 1677910035)) (node (lf 2072769) (lf 1116994970222805036) (lf 2072769) (lf 2072769)) (node (lf 15638241445) (lf 1004403883113906214) (lf 15638241445) (lf 15638241445)) (node (lf 17248952545) (lf 8707664920497642422284) (lf 17248952545) (lf 17248952545))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 8855401031261475225664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 1004410481391730744) (lf 7584211051) (lf 7584211051)) (node (lf 3408193) (lf 7231952420594004721684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 1098968476817162276) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 927825091356885016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 1098953083654496264) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 1062970465587028060) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745239183) (lf 13087752250) (lf 1098979471933243440) (lf 11745239183)) (node (lf 101717107957911) (lf 117660629778496) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 1044957719029415956) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 9002920909869565952008) (lf 16980549869) (lf 16980549869))) (node (node (lf 18143619751945) (lf 107215269298240) (lf 8707773037675025088580) (lf 18143619751945)) (node (lf 96718788228421268019740704) (lf 136347495596076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15638257831) (lf 882798991828877354) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 8117477196528920117260) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 113259361976336) (lf 1564827) (lf 1564827)) (node (lf 5436383245) (lf 9150593980134220103758) (lf 5436383245) (lf 5436383245)) (node (lf 62129856946281) (lf 122608700489796) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342663) (lf 9002902902068126203924) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 1335363) (lf 828753596270444582) (lf 11208351879)) (node (lf 131403384971431) (lf 963853888913047576) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040023) (lf 882810539720867852) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 6567671468958578475016) (lf 16712130793) (lf 16712130793))) (node (node (lf 88520417976457) (lf 16912769148) (lf 129749620490288) (lf 88520417976457)) (node (lf 35737953558553) (lf 16643981396) (lf 35737953558553) (lf 35737953558553)) (node (lf 843811) (lf 860288694903832612) (lf 843811) (lf 843811)) (node (lf 2105591) (lf 8117234002149041668108) (lf 2105591) (lf 2105591))) (node (node (lf 10268876937) (lf 1008919577168183374) (lf 9003002008747719229510) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 8043645202929371578414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016101) (lf 122608834625584) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 738671705970737172) (lf 3522847) (lf 3522847))) (node (node (lf 1319057) (lf 1116971880478507024) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 9150593984532266614870) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 1004413780866187334) (lf 132507124990184) (lf 132507124990184)) (node (lf 3195219) (lf 6789149506826970382372) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 6789203550022498926628) (lf 1204357)) (node (lf 15302172834) (lf 1008885487811330064) (lf 15302172834) (lf 15302172834)) (node (lf 50033618231379) (lf 666607518017028104) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 1044957722653294666) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1138699) (lf 1116999919636250640) (lf 828755795293700138) (lf 1138699)) (node (lf 11216124835161333661712) (lf 100067235512366) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8191345281055680184474) (lf 860277698713649172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 6567779555349635563528) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 107214061338670) (lf 9003074055346641010738) (lf 14161436819)) (node (lf 11585104751532957843482) (lf 963865983540641836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 1044925280483532836) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 8707628891700623392780) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269901) (lf 1135024766928781398) (lf 1099008059235991632) (lf 1269901)) (node (lf 1613961) (lf 9150666024534118629430) (lf 1613961) (lf 1613961)) (node (lf 7584194605) (lf 891817741525762098) (lf 7584194605) (lf 7584194605)) (node (lf 3391797) (lf 945837291111579668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 8117450188125295378468) (lf 2483101701)) (node (lf 25841543503883) (lf 105563317338136) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995625029) (lf 1004411577682149384) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754148) (lf 134155384815696) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 24740152582155) (lf 1008913529116033048) (lf 990889780730806320) (lf 24740152582155)) (node (lf 7852154901) (lf 123157516910646) (lf 7852154901) (lf 7852154901)) (node (lf 139103322218715) (lf 1004411578487455764) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 1062924286098276360) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 864793393975787578) (lf 1044936275599687736) (lf 10268893331)) (node (lf 516151) (lf 981890277923356716) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 122606687223846) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 828739302619283468) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 684626311150501904) (lf 221199) (lf 221199)) (node (lf 5436432453) (lf 8855446067257749012544) (lf 5436432453) (lf 5436432453)) (node (lf 7449731119) (lf 122607895183416) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 7748461254658811691028) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 9003001990056021557284) (lf 13221666949)) (node (lf 24741897609229) (lf 1116976278525018136) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 1004384090159480844) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1062977068226936936) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 688163) (lf 990899676335603760) (lf 11745222791)) (node (lf 135802102669463) (lf 136352327729216) (lf 135802102669463) (lf 135802102669463)) (node (lf 12986944728738600452128) (lf 1098983322371915796) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056891) (lf 1098953083654373384) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598984) (lf 1008911880586788928) (lf 1044942872669454404) (lf 10330428900450345598984)) (node (lf 1597507) (lf 1008926169741606956) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1004423674591936554) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 990868890010124300) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 123154966773776) (lf 1826967) (lf 1826967)) (node (lf 7315628101) (lf 1008923970718318676) (lf 7315628101) (lf 7315628101)) (node (lf 62129722695761) (lf 990899676537126980) (lf 62129722695761) (lf 62129722695761)) (node (lf 3375437) (lf 990873288056635412) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 1044926379995037734) (lf 13356032135)) (node (lf 1071961176664260774) (lf 9298122867041077215256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843353) (lf 1004411577950584844) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 8707493781512778776584) (lf 17249018101) (lf 17249018101))) (node (node (lf 87970662170764) (lf 107214597963820) (lf 1062970465587003440) (lf 87970662170764)) (node (lf 8120705081) (lf 136353804124246) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 1004410480049553444) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 6272631652368769122316) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1117005968225271886) (lf 1062960569982255178) (lf 12416458905)) (node (lf 12027736550504854511682) (lf 9298023799943902789678) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 6375997488) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861))) (node (node (lf 12953329817) (lf 8264961079325340647440) (lf 12953329817) (lf 12953329817)) (node (lf 999912930287337614) (lf 8855446081551400173658) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1004418178912763974) (lf 1990771) (lf 1990771)) (node (lf 3359063) (lf 6789167521225479897124) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 9002812838871671652388) (lf 1204359)) (node (lf 56628540203047) (lf 8265105194513416765456) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 1098989367538212938) (lf 8389599349) (lf 8389599349))) (node (node (lf 5033517067) (lf 89620398571544) (lf 9002893906963499352106) (lf 5033517067)) (node (lf 102816619585683) (lf 11677630510) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 1004393986301149204) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 8707601867903835865096) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704425491) (lf 1008913530592428078) (lf 7748515317645549535288) (lf 5704425491)) (node (lf 12550758555) (lf 1135002771930857516) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 1098983323445657636) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 882782497342357516) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319053) (lf 1117012567442522202) (lf 9003074078436385194076) (lf 1319053)) (node (lf 1663051) (lf 7896134310629814681664) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1004423675128807474) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506487) (lf 1098959680723877908) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 9002902910864219226148) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 123155503644696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 1044957723190165586) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940485) (lf 1335340) (lf 882806686598234160) (lf 9731940485)) (node (lf 7852040213) (lf 105565599039546) (lf 7852040213) (lf 7852040213)) (node (lf 138553499295962) (lf 122605479264276) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599005) (lf 828737103596027912) (lf 16980599005) (lf 16980599005))) (node (node (lf 12282159251) (lf 1008908582051905594) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 1564855) (lf 1135012667535654956) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7453367388276404027404) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241738821) (lf 981897974504915022) (lf 6241738821) (lf 6241738821)) (node (lf 16175194287) (lf 1098983324787834936) (lf 16175194287) (lf 16175194287)) (node (lf 3260741) (lf 9002839851673342902292) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 801731996492890150) (lf 1006706695)) (node (lf 59926672416805) (lf 8855256894083166552088) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036119) (lf 1004393985764278284) (lf 14430036119) (lf 14430036119)) (node (lf 113643749955258445950943288) (lf 1099005860212703327) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187857) (lf 14362894422) (lf 1062958370958917680) (lf 1187857)) (node (lf 9076653869361651925158) (lf 123159127523406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 1004393987374891044) (lf 17248821469) (lf 17248821469)) (node (lf 1007735) (lf 9003056017858387312648) (lf 1007735) (lf 1007735))) (node (node (lf 10268893333) (lf 1116999922857476160) (lf 8707809066472044118084) (lf 10268893333)) (node (lf 680003) (lf 1135030259721961516) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1099000916034355242) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375385) (lf 8117513225325939146764) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 783705503087034384) (lf 1318945) (lf 1318945)) (node (lf 12249124504285802479684) (lf 1080987063388209236) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 62129454063665) (lf 1044957722250641476) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408207) (lf 8117513229723985657876) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9739988966106397196292) (lf 878301992559493136) (lf 9003074048749571244070) (lf 9739988966106397196292)) (node (lf 35737416622125) (lf 11677319212) (lf 35737416622125) (lf 35737416622125)) (node (lf 1794139) (lf 122604942393356) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 6567707497755597504520) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812111379) (lf 113260637044780) (lf 1099008059235991600) (lf 1812111379)) (node (lf 136902151184567) (lf 138553095848026) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 909817291058266148) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 7231862344203410636812) (lf 2023647) (lf 2023647))) (node (node (lf 6107127819) (lf 117660831105108) (lf 8707854105766852788298) (lf 6107127819)) (node (lf 14430101703) (lf 1008901980485746734) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 120952655151152) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 8117306064141126238228) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 7896071233846752313360) (lf 1335331) (lf 1335331)) (node (lf 6510223439) (lf 9298276037806919712880) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 1044957722384859206) (lf 7718199347) (lf 7718199347)) (node (lf 3539287) (lf 9002776810074652622884) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 828752496758816804) (lf 1335435)) (node (lf 127005875364007) (lf 8855446040869469945872) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 860285394489851912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566549) (lf 120952655151184) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 1062942977796210730) (lf 13624254603)) (node (lf 1089971177395601554) (lf 131953073193006) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869909) (lf 122605479002132) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 801715503818473480) (lf 2072701) (lf 2072701))) (node (node (lf 10268876947) (lf 927848737836482614) (lf 7748524324844804292664) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 1008906378532012076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 122606686961702) (lf 6778560549) (lf 6778560549)) (node (lf 17249050817) (lf 1044912086343614476) (lf 17249050817) (lf 17249050817))) (node (node (lf 1810581) (lf 1117015863829921888) (lf 1810581) (lf 1810581)) (node (lf 99740291233317385788735498) (lf 1080969471202066496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573168874) (lf 1062947375842844722) (lf 138554573168874) (lf 138554573168874)) (node (lf 3506491) (lf 801722102901522452) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9002920925262728740900) (lf 9463472261)) (node (lf 837765199679471754) (lf 783709901133545496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045589) (lf 1062954524547579912) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1098993765584724050) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 13087653934) (lf 945857082320945200) (lf 5301739535)) (node (lf 31339772796967) (lf 136351925076026) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 990896931314827284) (lf 778327) (lf 778327)) (node (lf 141304224653533) (lf 9002902895471056437256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429905047) (lf 1135009371618508858) (lf 9002902928456405270596) (lf 14429905047)) (node (lf 11806208975238511067168) (lf 117653516222508) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7047274535) (lf 122606955397162) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 8707745985290935238668) (lf 3482023) (lf 3482023))) (node (node (lf 1564833) (lf 95667175669776) (lf 1564833) (lf 1564833)) (node (lf 6241738765) (lf 9150548944137946316878) (lf 6241738765) (lf 6241738765)) (node (lf 16040911023) (lf 909834889686761540) (lf 16040911023) (lf 16040911023)) (node (lf 3211591) (lf 7748515297854340235284) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1062940778772693030) (lf 9597689991)) (node (lf 1433647) (lf 9150449835259330035736) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 860285394758287372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 1099008066416705644) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 44533509398537) (lf 16107462768) (lf 1098989367538040880) (lf 44533509398537)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 90166329212964) (lf 942181) (lf 942181)) (node (lf 974943) (lf 666609713886167052) (lf 974943) (lf 974943))) (node (node (lf 88520954912905) (lf 113260637093966) (lf 8707908145663846449220) (lf 88520954912905)) (node (lf 1728707) (lf 8264979110216524578862) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 122607894986800) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244315) (lf 8707908114877520871436) (lf 3244315) (lf 3244315))) (node (node (lf 4362346513) (lf 79170474704912) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107241) (lf 1098986074036666436) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244369) (lf 8707908119275567382548) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496839159814) (lf 927831143100301328) (lf 891806189405732906) (lf 1188963496839159814)) (node (lf 62126769446959) (lf 13825065004) (lf 62126769446959) (lf 62126769446959)) (node (lf 104576584825608357357961242) (lf 1004423672578670604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 666607517010395144) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 123156241842220) (lf 9002893911361545863218) (lf 10134659219)) (node (lf 136352328261814) (lf 136355548954736) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 122606553006116) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 8560027917512914272268) (lf 1827007) (lf 1827007))) (node (node (lf 1269899) (lf 131954482479188) (lf 1044950569250865232) (lf 1269899)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 129755190755376) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 765693303735009300) (lf 3195179) (lf 3195179))) (node (node (lf 417827) (lf 9298023783451228373008) (lf 417827) (lf 417827)) (node (lf 53331750412305) (lf 122606687084582) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 1098987168514957382) (lf 16443662515) (lf 16443662515)) (node (lf 3473755) (lf 891802890870849572) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p35618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e400d8224a57f0cdc320813305b14af625d871709a110a61af8428a5770ce406391c2a57310e48aa47f18e1e12fc23f840f0ff21fec42d885310121fc426881a708994a760f1929c88ff05e4344840f08fd49f60f68172a05b49f48168f6d086640ba26ac4bb09a94ade2d985b10a110b5619b813305a9195625d870f09a2195495ac80d1087211442152b3912a0bcc46552b1958a2b1c2078ac8975b2e7c5d3840f17594abe2a3856aa55b010404652ab87720f4c7a552a98a66493a953cfdd22ba10dc8c952a58dce1bbc36644298c1210a2951ccd31c8210dc6f152a1a1a63e5c21b90ec8853043c214529f8e3647e49418508a53b12ec38b84d123fe0d1294dc35d0b0a142294cc4f90036089a94bc1b9038605ca94ac04300c60232949c1c1039e05ca948c10508554a3e009801b01194a369419286a517005c0465289898e130c23a528780c6089a942c4c5098e1092941c54f0a961c02940c1e502e549fe1af8105085149f693e8f75085e3dda93ec43d086e41228fcc71b23f149ee1af8428a4f314f402d855b00fa49de4118747900e1d1a93ad13f22920f748a952738406151c11152718b0a02a4122526f8e0a185c3534273867209ca109c2010a62084a936c5110ab549ae13792678b7e16ec284423983fa024c11c434d8e560d32932d26524ce3cec1dc8f5aa4cf499493383b71e7d49a62888366a4cf0ef4932cf491e8e0f3c79b526387960f1c1da9144a4c3498475080db1e29498606e80df1cd1497e38386a6a4bb0efc1dd915aa4b707f404b82388f73201c3dc420d8092083292cc67502d218ac92bc327060d495629486c70c51494e364862aa4a31eec3aac7a30ea9493e02891b28e8315443a0524d8b5a0cc414080bd04c5492e38386830b16128c35485db24932144429882ca48f031c07752458b5a16342ed52438e160d0a920c4bb0e261024269523f8efa1da291ed21f0e321c0290dc35b0992131c1bf467983e6486a334c6690cf21c023c6c84b0f1903ce2c7858b16ad03b607981bd01d948ee100804d042148e606480ea8a2b145428e851922c514568198515206948de28486230b3148d6087842c85830cbc16047458e8a1ed2919c527236547f619591fca4630d6c03480d306fd48be1628740a45b149c915c049236548a604f83a6a44f060c0bf83a6a44b131c09c9223804e05f40ea478390b61e0a910c1bf03a203aa3e4c7c90fa9487e346868b0a1148760f8921b818e03c2112c2030449486604f83a88e83080c3a05217a1ce0ee486c521586661c9417b834ca427484c8a8920b2281484e90983bb07723d4a909d16f07a63d0a760ceb91d9a0ee4760521186660d32907c5230ce615aa906c35b03e203c403480c906fd482e1e083b91e710fc626480d307e1482604f83aaa40f481c8a883d11ea5481e1e783d51e7148167a7918707a64532901c5210af21672900c4bb03c647f426991ff8f5a20464098810a3fb078c1a351fb8d1205e41864699866a1a648fcc5b10e0147de26283350d361c028fac609021e0a7a8f9c0c703e203a28f8c5f90a1218f431651ef8a8201741ba51ed841647ae03d91e98ed61d164268744a3cf16dc2f451e58f66207c1b3861d0ab5478e3488700a3c31c6c36651df8e5e1eca8eec6cb0b3d476e124820aa3b3018402f819723af0c5c0ea4827907a209a8eac18f03a9474e325813f05b147460af815303a9473e28184ef06d547362f085df0e0119b6303869b05411986330866d0e01472e0a7865d23931d744098846a38f16d42f451c5837a06ec13986f505b5470e2db8272a3830cbc0948637058619743c9885b107d39be293820e8cef19dc12b82551cdd19de73182591d2d199e33386770e0104061ae81008bdb151c165806b044d179e2f386e90bd904062c280a9075103fe08080ff03a946ee100820c8ee746ec3b943f18b820fc28dfc33904e1458626483f08ef7149c29891608e7b1cf43bd47c5900e1f123e4c85b10551ef642587c88e5f1cbc3de51bd8f7a46ee425881e8fa720c43e951b786b246da3bec84b0ef91fa61de90ce826b04d40ea47378e6e1fa2002c0050002208629e83728e671ccc41051b98ab6138c31047bf8e661efa3bac84d0ee946de297836a84db0ce4136477f8eea21343bf51b590961dca8d9c201042546c6407874f90621d3a2d1c1e7016e068a09cc139027a009a2cfc5a309da167a8d7c13b026e009a8d6c131025e009a844c68f030612425c0c59101620f6252fc5e90a4217aa3a0c06f044d0d1619583448e7f16b42018713097a02f40f084d31012203c3a0873f0ff21d3c417848101c20f042ed463182060a7a315c63109de18aa52cca5905de0b845594a59959e0b945534a5594b2297c17882e514a9297e52c8b8105c6297a52cc2ef05c20bb452c4f099e1e3c2412d90889e1f095c12a82491e1d46ae778900b04a63faa8d4d053201a0964781513b8bae174c89d5127a35244641dd9126a3530efc1e89112a34f05fc0c183aaa34b469489483d3222546961e083bb2235082e0fc820aa347468c4aa887d0502242a8d1d1a3123209f4446510ba34a42cc2eb910aa34b174c2e790b0a34709fc1448874a3431bb4375919f80ce01ac0ea519d80960daa730d19d1cc200ac0178eda9cc3467473980351cc1467601680330072398a8cdc1e30685) (ReplayFast.packedGroup 6 0x4dde090811f004d4dd6116830ea6e71cac0f584d903424bca99dc71d26754dc626a92df029d4dbe13682730b7609129b6c7710f754dae3c1874ca6d3072c0b953678d124d961cc8480a6c70d0c987814ea6c346bc16d535f8d3612529aec1ed01d14d6e09982d8a6b33bf478682491e354d5e13e80bd264f0d1499380e0a6ab03140785353819203c29a8c1790d120c3a9a7c17909014d3609982daa697022c967534980c608929a3c25120a94d1606483f30bd60e2e1c580f0a6871c24254859126834bf4269533f8a8e089299ec12b029d4cee0f584b509b14ce6296820ea66f060c24953358b560f82999c1c501d54cc63418480a6230e24078530d83c216ac42ed3110bb520ae342885d0b5a08b441587830f364c34131532f86ee0fba996d32326571eb440884d4a6531c541a253278ea21eb2992c0c7237d4c8e38b8344a643010c8d9531f818e4c1a98ec717068a4c6e8ff84d2a633433c1e38f1ca62f0f1478b53158f5e20d2989c1f309b148ce0219232a6234c2c26a530f8eba1eb2986c1af061d4c2e4088832a6131f543a653078b6e46fa982c5c1237d4c0e39b87b6a6030eec81552ffa5ea4bf635492fb9072202a97cd1b101c50d36199834ca58f1eb440892bca5670134919529fa18a42dc1e98f14a51b07a4908526b80be01840ea52698e721d8292ec5210ad549160f792108ea703842ed87531069490e2da83f2a46f0054046520b8b6a178a903c5b50bd5481602191baa40310d47c451f98b6e09ba3d0c7a1102947963cd830ca3b7043c30482a0a38b20e435651c184064a7a8dcc51b23c9466e19c92c690cb14a491b48638a1e46e239fc49b0e7d09c610182708fe318d43f84861867249aa42fc2032519134638784d090bb1c1c922485b86564802429c2eb23812146903920488ff12f423f484d87824972425c03124d11a3634691f8908b4acc472436b86ba0daa41ec32b248520c639485e8904306fc8e2481386a62082403c3b32415200628991da868f0cac1a342638662098a11bc1fd046d0e7e1aa839e89a712ec269436f86a60dba1bac35306e90b0e19782c2843707ec10d421983f60862185c32d06150a560ff82948f630cac8cd434386560d0a1a0c32b06810cfe195833e88370d5c20d437186a60dc21b9c35306e5105e1ab8416883f0d5c20f441986ae1062240c4bd09010f8626083e08ebf1ec43af47af8f621eba3d0c7b10f411e663d887988ea71ec43a941b7902606da3f6c8130fd91f6e40987da8f47204c400475190261d423aec8130eb900263d180088ee31e8c3b847498f461d2239cc8070e711f8e40387e28e97201c3a5482f906220ba3ecc8310fb11fae42287ea8f2321143c847f3908a1fca41cc85310a11fee42987fa8fa3214c3e8479d90a61e723c7c8530f1d205e42d88168e77216c39d47f990b61fe23f7c85b0fdd1f5642d87d48f37216c3cd479390b61e4a414c82910712016414880482f720f40bd47df907a1f7a3e5c83d0f951e2e41e878a8f1321343c4476790961d9a396c84b0e591f9642587e48dc72184371485990ca1b8a40ec85d0dc5206e43186e29033217c371481790b21b8a274c81909d11d9e40b84e88ecb20742744761903613a20dbc765036d1d7e3b381b68e771d840db417b8ebe05ea004c73b00111ce639c80088e6b1cd400447318e620022396c72d00114bde02792ec861b0cb4186430f865a0c3a226c4bf0899113e25f844e87c713041f1441d86ae107297ac4bb09a1133625d84cc899f12ec26752cb86b24b2a95ec1e325790d360fa834ca50f080c943519d86b2467294dc20525354a461af9290a45f1544917420d84020832920c1e1248147f638b91fca4b715cc92d52f383e2491a913c35d244d48a61ae9228a46b182491a520986ba4822336c2070cd947ee19691fa9cdf0804737521986ba48628f7c35323dd473e02591cea3870ce48e15089896642223bdc5330ef54bc602691ba84df0ce41374275867209d2107c201041d0fd626483f4847f081411f4243840a090a120c20504814bbe1ae919c891b131424652ed86b20daa1d6c35d07590e9e1ae83a6874b0d741d24631840e18c21f7c4c907dd0fb626483ec87e713241f942d7866e0b5a16dc33705b50b7619b82dc884b0d7c212431f866a0c7a113c203044d088e10182228453080c1144245840a091214dc20705350a7e103829e885b0d7c216442786be109a110c2030441117e263845e85b30cdc16c42a3840e0a8a14ec20705390a8610382a0848f0814123437f86b60dfa1d4c35d07510eae1ae83aa88570d7c2154495898a1252248c4c50921123e262848e8927131424951a786ba469a26cc4c309b14b161ad92c4a57f0be495f52998a5a48aa942c35f250949c610292708a0f141c94c52eb8a6248ea8fac20723e9474e19b91d28bdb080c2f652e9809e46da973c5b70bd54b9607892e380ce0892970c14b25bf20343adc8450eb509c611082270a9609c296ec26d019e031c04647638ec606da96dc18d03a94b6601d8366a4a349441b347f590261fd23cac8450f294b5e03381d4a5ab16dc2f252d381164b4606392cf83da03c2108c2210446002c2758210a59b05a4183483b8f7220ea965c52b06d54b262ca85970a114b1e380826b03a94b16037855106fd4b0e06780cb004d0d9e1a88366a583)) (q (ReplayFast.packedGroup 6 0x8866ce8221044613d401e8335067200540318247183e35042e382510415088e19b8339044530e619a8337067230d614e829b09ee005c1144c31866a0cdc6ef94831b1130ae19a83371b1e520c6fe41ff866a0cdc72a94831b31015602a81ff1ba5306604e824683ff393c1e28e2280ab52c402a94631849015602a9463187d01561dc8c2b295e01542b89463183101561dc8c2b00aa17dc0ff4c2ba8c630c20ffc337067208841119463002a13d461a83ab09060f3c61c405587720d44a5981ff09d21efca4f833706720884111946300aa005427a8c2b18620ea41ed8812a967527c19b83390a6e14f41148063185552c6039949f0729171e01883c507a60ee42e35309850e1d4a2e3c53d00b61da43b7876b0e5e1d1c399881300fa01ec2ac81d9017e17442e39308a95f0cd419c94ad8b0a02a412354ab8ba21562a50cc95066e0ce4a5084eb044552a600792eca94f1b2431354a1a9423252a52c7370f851cfe0bc86890e7d528e8f4820aa9430cdc19c92ed00160882a4fc337067215440378228a93b15e4904549b8a7a0dbaa4cc4832411164e2e88592a92f14bc8ce47978f2e1d740a5549582d20c12a49c5fd0c4d524619a8337291f043c30482a2a91b15e42cc548b8a4a4672a44c335067251eaa43cb3505ce2c8aa42c33506724e02a41c5ff0539520619b833302d219d4180547f8bfa51f6291862ca8f7027411f54798c9e0c02a3bc53d28eb016c1ba54738a7a49b2a38c45124fd51be0828122a8db14bc69c546b866a0cdc14e829b28d313bca32c00f2365335666a82fe9a7301149764d258d8e0ca2690c5fd2521335637683370df20ccca36867e992b519469083370666325466a82a5055a3494a348d38992b51946908337066651ac69c82af05523254692946d82d20bf2a35d4651a420cdc19992eb192a0a9c69294698cea0bfaa33c0430425519619a8337053a0a6c9f484ef0bfe003c64a91b31a720adc66a5463866e0ce4a30c0630441517e1968685102d517638a81df05124c9aa2dc205040609ba9c9c60727251aa634286a8a8b33eb489982b7203d1cfe140873ea8af1c9c989539581824e52a2ac6e70dea1792a29c6350256113aa28c8110f46134c0d28480a7e3078405f93f109a9513e31a812b0e1e07740a587570eba1fbc423844f0cba0db42a98394a89b062434d8490a7cb1c249f2544b8186031401353d783ea4f5aa24c49b07320fdc8b551a18dd2468413953af83c20ffc9d7544786424dbaa22c12b0c6a1132a1dc51f06cd1e863d092f48f3313541618799102903cea1d80f316a550ae175942a85870bac09486370585510ea21825b04b24022a21cf1f04ae3bfaa20d4411e2a095c77a544184b609647fd543f9e660954812543da0a243cc12a8f5ea87703cc2c88bf48cab185432a54398c6a50b442388110fea1354a1bc1a7089950d609f845ea8674b7c26a54318d064d02a17c1dd029d50b631a8658963b04a40958b1ca85704a4a115429a4ca21348a283d322ed0436086810903a9509e3429342a84b162c54654238e1e4dc60ee9370a4bf1a0c250925ea843076c38582ed06854dee385868309464deaa0fc33503020752a0ec4b109b14ede06885b5276d506e2e080d307e520ee41d8620a833093c66e53db825a4f6a9a8c22d26a1505e0ca80fea82b0c3ca098344a64708b4344817926460c3ca09c79d0f4d504604e940f8af6090aa06c24301420274077540b83c64c8a510d40b1442100c511540b880a101c5f954098bfe18b2926c1df249a1c543c187a5068d4f4634493d0a36346c40705407825a18e40db879705815016067821d04e5500e29486288437016410d53df8b824f7a9ffd3ff15fd500613681cb05b94ffe9f3858b080e1a7c2cf90e6a7fb160c12253fb835a0c3a9fcc6830d514fde1568eb08cdb1bbc33682d8a7eb09b411d91aea7e70a5c96153f187c24fbe3ec880ea7db0a4c8fd53eb894e07749f24859825a21629f4c10305354f9e1438a8aa7cb4bd497dd2fb0d4d216625f832d0c720a4c160879910b14d063849340a7c74b0c13953e186be0d7424753df81a609ca9e8c22d249a4f4418753dd8bfe49529edc63905814f661f8927126094f5e39584d8a7ab1b94374849327a707148b053d18f3a1e123cfc7a30f3d4f3e0e28492a60b034c98253cd83d64e0a9e5c04b25954f26020926b004d4f1e935808ca78b4bec97a53c3838a03c298ec1e32639485e90b90caa78313b427e862ca77f14c410753bd80864eee29691b2a7731fcc4065309a6120f829dbc37907e54ed68d691af0605473e7e9918f088210e48a89181239e4ece2308424a7631fec40553af817e03829b6d36d06cd4eb605f8752a70f162c9c353ab80e60e529d4c7ef101213529d3c0b5244b02dc91253a582fa05fc01347d78ff61f5a9d1c4d525be05429d0c52f0c594e3e2d680bd1012203c3c1874f105e49349c780e0a73f1c2c9bc539d9e3a3c5c1db8f18a7370eec86853998c861c029cbc399272b16bc1f053938c061c029c8c5af04c54e3e12985daa71b1ccc3b5538ba7160f441df90c8a717433c1dd90daa71305d439d5387817a16b43a95309a61203829c2c809099d4e0e39384d8a70315ec1204f0d84aa3c3209ac4c702694dfe385937aa6fb1ca42f5537b868a1aa441c87a6a6f3077c14180b1264d) (ReplayFast.packedGroup 6 0x320c7078479141a10cc21794eb198d28366418e0f03a6130c0e084c509922f545db8e2707ba0ffc6fb93111419540e05681c10392044c0d155018a564bda6ebc4c7098a13241d383a5003a13f42164c83898a13246eb9229190553fe26284c9015216141d654fd8bfe0a826ebcdd729b2394a6ebc3d329f6375a928c0fb24a204726cdcd9b198e0abc72c54fb898a13241d383a5001a13b497654f988062992a7bc6d309a553d6421865ca9e7536c94c81a2a9e314c491554ef898e1314a6e54ed809e048a9c8c0c1272153ae9748dd6a9d34c2c2ee43418e2a0d02a73c02b01b20954a518080a75b1eec3a493aca9cb13f42d053ada75a30e2a71c6c5096d537e26384c529bd53862fe9284a9bf041421354dd86be48d2688c5591a2201ea9d6c7b50e661eec3a487b30e5e14f4a5f943500b6156403d85ab050e07649d64c6f98de4b1462b54db8a5a48eaa69d4d929a6535463f54d9898a1324a6bc5790749535626184c50d9612daa69c3b707a231ca9cec7090d594e2e9c5939ca99312a432c92b525e94cce0f782fb2421478e25d84a70c2a1344763d2b50cb13a4638d91e29d1f043493d4e8783724cca741c05d043139de2a38d949ce739dc15682af1ce539de73b82b71d1d39fe2bd8ebe9cfb0f745004e5b808a013c7488e89008a013c72d8e87008a013c1e68e7e9cb70144022804f1ce6003c73e804f008a0da472d8e83079639fa73ec4fd0aee15e42ba8e7d077e3a0ca64840d092a062476354c98d96304460682ad056639dc73c829f0592167ca6487009d8f0a841568e769d7f0c441224e958d965332748cebf1d8e014402282b706d23a54a688e91076a3a4aa68c5791cb53a560228051056e3a541e58e92a99f1a3c24654cd8af61682769c57b0b393b1e0228ebf06d23b1a767c6470a113b1e7678ed31d9e15e41da8ec69da70f2c72d8ed2a99715e41d44ebf871a01140288ebf056e3a5c1e68e92a9931b0c39384b6a98f16141d54ebf808a01440148ed91dae3a6412d8ecf07023afca62c50d297a4e3410554b582de52460ae81d4a907060c25b548183061252a35c311054150d629e805b06e5367629e94b49b2b0b1411347658a7e086a39ec73d0ec91dd629e855a8e631dd43984cbf858a0a7a631c64b28691dde10c828d0f161dda62fcc5f054a52046314ca189064a42625cc8f16ea312c647946b16ea32fc61f8ca0999f0d0c664ccd90cb132866678ca0997f06846ce8d95199232faa35cc8f16ea36241558ca8a6db007405c4c4b98be0aac6254e558cea494a664c3cf1991328665082b71b45333e15682ab199d367666482ab1b39365615583cf1b293556294862e9a2f15e42d04d1185020862683c6750c59340633a862a99eb1c4432c8ce3868e33663d7884899731ebc1a34c998e220d1a647cb7519c633ac628833506660ca40cd81a1191e32e468886c7193132e61e78d0699330abc68b422189da088260cc73d0f752e4e0a48a2c96eb3064a358c5129220cd419b833906660a6c9f4829d003a13f42ff824719b20ca46808ceb191e10dc37983350dfe1bb419c81a12112341c366949d19ea11e45c98b75045a2d02618d1b5043130661488c190a3e14746184c199aaa3854a628c19193238f46444c99a98a38546aa8c19056e312a60ccc1919320adc71e8e549933326415b867d1971326664c82b7197136de00a80b899730cd419b82b11b6d326619b833305fd306619a8337053a524465c8e3d199e10d464d84fd1832326401e824926d9396e36585a09b6f520c6db4e3d866a0cdca414e15866a0cdc9f44c19866a0ce460c4d55866a0cdc9f494c529220cd419b8d551972385421a9483199d385601e8335066e0ce414d829d003a13f41238c9906ce1eec3b8880119353556a62803d00aa14fca488335066e0ce415b829b053a03d400e85ef09fa17fc1238c891aaa38f421b8e151002360a70ac35100aa07ec3b487e50ece10742b8857308ee396ca4e8e14a98b0a4419a833727d230c4a61c2b71951530612d820aa97f14f402d855900f610041b954b580b652d2a5ec53d0b9e1562a5dc53d296d52e603d92770ab152de2eb8558a96b0f741b9532384ee4c8a5b5c27905062daaa59c53d0ab152c62fe927a992b0b9c5824055992a0cdc19c927300a9529e29186710bfa529a3a2c74506cd52be01e936da6da082a108c03106ce1d1403d4055992a084402a54a18f8a1d82a4fc0310f761ed43a4873300fa0bac9364dd385d60bcc58c4d0d89ea1682108c203066e0ce41084055a942015468685130a2233aa686cdd30a3e343202ad4a100aa3252a3cca7704fa29f2727c6fd0dda17aa711c4f50b3137f627e85989b3304aca168d8fa392052a6c3c5792431339e29486c50c4d07fe241842480ab07fc02a4cd58d8e18aa61cc05b00f9088627e862883ff30e41108ce319aa339c61f8d17055e07fc6474d25828651e267dc5fd24fd335619a83330552349468b4221866a0ccc1108cd505560a946928ccf03fe36da66acc391b4630fe19a83331a49088661c860d055a0adc1598d87194207fe19b833319a9015602a8c39187e07fc68682ad1b3107fe11081ff1a21088661c949f066e0ce415682211b1d30fe6758223855a36220ffc3c519f5015602a822303fd30ae02d814900f9088ea4f8337067230ac6188c3919c6))) (q (q (ReplayFast.packedGroup 6 0x3e42168def0c120242272c1432a6111ee6958065185e00bc289951f298209446378d1d013a0c4412282a109ea005c90d4065871237ac1c48d670bae1bac2a986fb0bd6019427a84c508f602cc1aa8c6f29be067c71d8def1be6379c23c8af288f70e2423d8d2b28ce33cc031806509ee1bfc0e982ab0562024469382c5053a138e1888270885b131c26280f501f610b46f7447b871211ec6798d2b2a1e019427b855309c611ec67982b72a1d138e1aa82ad0566024469382c50c6111ee03284eb264101962a9806509c602442728d2708f633cc4139467056a543a23dc0651a56154c23d8da889c701946958063039e1bdc14884e305b2089a271c0651a564d2427184e719e6519c157950e89cf0aac271c6fb03a6154c8df8deb2a4a53fc6fd83b31bcd015e29b853f0a7a015c617806509c654ba272c0652a55138e29f853d00ae30bc29b8d2b08f64c3c990946709de543c15a82af1a4e0454048447b85560ac404895291a4d045637d81d31a560b1414f829d002e0c448df822880af14f429f85531b5214f429f8c972a1e3644a88803109b6110415783670f761d5404894ef1bde015c07d811c80af14fc29e8c972a1e0abc04894ef1bde3644a88803109b611041b387b30fca138c08a841d028e14f429f8d912a22325ca878441056e4c3c08a805717fe051425c853b09c600c426d83670f661f94157809129de37bc20d844f0fee1d7c3f987b50e6614e423d847d2a262064a6c86510e9617342ae4091898e1324a9340578062136c1b387b30a7a14fc27284e700ae1cb4048820d18dd325e29e853f2a5a333464b86751b22544401884db0986131ca7084751bde050ca9a552daa5e14f429f8d27029214f429f952d2a1e3644a88803109b653846f79535886e4942a99c7bb0eaa04726c8c53d0a7e3644693952d2a1e14bca9782b1249e4c3aa96c55305660ad4a964d91aa5e0e0429e853f2a6a543c33a852f0c5a17fc6c882ab2a6554d615b9533a5524c3aa98c4c3098e19d423a552f8a7a14fc2a98da9816636a41aa4c07888210dca8794e11bdd2ffe26384c9180e4b145ff552d904e4c3aa95cd2b2a53018c6ca55279b224b146914def898e132469892c51bdd36a60cd8c6e985f131c2648c2f258a305a693c4c7099236a49628d26aa4b534c659950f104e5494413950f2a4e335aa92c4c709924b14a928cf2aa4f0ab46915525855a3642637c4c7099231baa69c35502d2534aa8cd1b50e85534e1aa810303360d5405994d329da31aaa84c4fd09de168275fc09d1d7d4c3e26384c92a31397e04e8242999b19d46664cb3989e0d54059819b1965375e3a487c69a7f19d42398c6502460a940818c60999b05a49444cb3a9a631aa627d2e906ab02cc6278d3f199a0d549e58cab098a527465983b71bee330a1aaccd31bae13140598c4f1a7e3334a4e8cb306aa28344138c930a2607e464b8cb71cbe32ac295930f09d21ccc64f94b78a2652da987cd3f199a1bec375856d0bd6167272fc4c5293a0ebc6594d3f8166313c26284c91a7e0ecc65b4e3b898a132404f83ac9a7f48a465948279a7e06844134dd7898e13142f885f3197a53746514d53904e067469fc8270166067c6274827a5e2209a5eec2ed02964c3c1a14827904e02cc26284c9189e33346619229077a32ca413c0b329b64a6462740b3aa125364059459387a633ba059c0b32a1253ec1e983cd1b8d08e630e8bdc8167542466680b31a2a131426483a509da48ea059d509141a164c41380b3199a1d2c11c8dd71c751d2e26384c90a7e14f4a8e42399a7e53fc3a5851303f2131426482390ada0e9269fd4ff0e9600d42898769041508e61ab877d0ece08e42fb85f106123684a838e5e816702cc64f95090166131426483a509da0f4c97b8d64904f5424a7f80b31a7d1d2e12d824f1aa5164ea6c950881675424a6c9509016653ec2c98e4907a237722c9c3d307aa3742059ca0d2a1a1db4413876f0e96095401a85130986131426483a7096e0e94047869f0ada02cc06e85931c55543601a851304aa082a6b5c3dd1c6d28766b580ad03a6131c0e084c51c0a03bc06e8a1caa1354340cf95088aaf155c3da552380824a2c09155218a7e016410c4a1d942228742078a18aa3f144c105551d9bf64b1469b551b8af60912a8cc53f0a7a545e66b92c519e554561ab843510954b1e0f18717258e0d1a729c4c3098a394aa86d509196653541e08cccaa135434a844c97898e132429f853d192e4b146574a0387ba036c501550daa1a0efc1e58e04aa27131c264853f0a7a34b49628de6aa23131c264853f0a7a36f669492c51b79543e26384c91a764b14700550d9c16543ca80950caa1f0f04724550d87763742a85c57b0b354c2e98585daaa1332cc1df8cc28aaf1ccc2ab55078bfe541608182a0a9d714a436394cca9c713142649228a8d7210c40c4e5981b60f745018a009ca71b2425b4e458d3e12da71bc05d0a820dca502c427250a005c27b921a9407131c26284c91406103c5024e2783ba1c3c97a8e0fa56a19726cdd2e125e934362ff810328d5320e276824480cb019490d4a0d9c4e320c70783b31419331e2758d0c941b131c2628a0d1c6e0d7c91a94df29c2366a506ce53141a53547224a0d998e39646418e0f08f210c45064cc79ca637dc6638e449bef130c26294e2998f) (ReplayFast.packedGroup 6 0x51e0a2839d0a22015c2a98827023b045c01d80fb06ce1eec3da87550e66156c178811c828b03e42888553028a00f40a38c650166045c1b387bb0ee254346af4147828a00f407c85110012154c33a8ccd06aa045c1b387bb0ee20aac0a383752982543429b8c2127ba310a1bacc610736302a0a3c145007a14440328553199a0d5408b83670f761dc402b87b50e66156410587b3073a03ec0fc80f906a6016c108872d050e02bc62e414581f201942888553028a31544139467022e00ec60583670f761ed43a487330c6105162a980b3022e0514674814728ce308a0a3c0570a22154c059803306ce1ed4399855b0c9e044c03992932511051603280570a22154c0598033022e0d9c3da87330ab6156438687bb0e921ecc3f2872f073a03ec30684b9277e2ff42728c1500b650d461c8375042216ac0a28147089650b405f883f10921d7c40b847d0bea1072328d46b285918c602b855b0c9e30e4271c14325110e7607c80650a22538430680570aa631ec0598033022e0d9c3d987bb0f6a1cbc3a487710e660e742ad85590e1a138c6829467186e016c61c8375288a50b43f7883e89c754346b9439d8aa602cc01980650a22045c1b387bb0e9200cc6158c370562519c68240f98aa60e74a7880f909c514de1cd8d5a89c700ec288811706ce1ed439980ad00ae156c2ac864f0b8a10b403280570a2200ec08b83670f6a1ccc2ad85590e1a1eec3b880091a2a082c15882ab275a36d46d0839b188510b629492550d8e37f207cc55301f233341aa803b0a22045c1b387b50e6619d402b92530ab217441e78d78882b2eec5eb83ff142103e6032851100ae154c07c8827022e00ec1b387b50e661564a5e85d11ae103e6032851100ae154c20a80f906aa00ec1b387b50e6615642e88ce10562357a07cc42d079e03e2216c51100ae00f41b387bb0f6a1d243b887330416156c12b864f2512050c0b38c39183910562a98117073b066c1aa40f9833e342a004c553001202cc1aa819b18ad002608b80091a52154c216851106ce03e43dd8755023a045c03280091a52154c216851106ce1ed439981432512193ca39400989c634c407c811700ca1314264853728da305c697802d29f634b41ee8009176e143423c8d3729aa34ca004c05b06a6015c26384c509920f744ae8bb5176e50d420a87c70f7e00241ce84e88a6f138c698811700ca0d4c02b84c91a76143c2f88d2f29f634b41ee895d071e305c29b94350ada528229bc02d00ca016c2718d310be2143c07c811706a6015c26284c912ba50d45db87c70f7e0024274808f073a0eb469644e3898e13141af92351a4653841578d3a81f3131c26280fb01f234c4a6e8d22885b00ec01e882719ad0e6e03182c51b2a13dc14e82c50dfe074c271411780ca045c1cd842d0562046c3188da709ca14da318d4e1087a10dc7198e551b6114dea7080390a263734614843324f23744327925289cf0fe456b44e58986131c33a817108e910b61cd8117085a0adc6f1442d8736045c08984c7098a1104951835f246a14da1cdc117073610b42728cef0882346a272c113098e1314273844109ca4a8a273c4c7098a3734272c42728d24a12221c4ef236510b61cd94e1277e34121cdc11700ca10dc219843919de378c6e894671caa0e6c2868df71bb910462988d06873730a401681132526369c94481490c9e49e208bc065073614cc27792850a5e18c40d0838f022d0e6e69c8065098e1314927842d233a045ca548426822f045c61b84391ca6312208bc1131cc253ec1b081d30382045c62a8cf91a0a03ac5018cfe822f016c24b835300ae07e4289811b187249e43a187490c9e1cbc412943506ea156431a870d056e0ac408b86590e5a211c3f6844308221d9c1cd92531c3110b62738631085a10cc6828c371c3a00bc02d84e500fa050c0a495311b6113963a1872f286a0f74a7d8e06885b18c402b8d0b18763884289802f085a1d0c3a4872f104a50d41fc8558885b30ec02d842d09ca01f2318c6311c9a10e47194631887e10cc72044e786b2131c262923529c2139c21f85cd9a3614de1558da489cf342c72682ad1b2d11ee3e2876e885b36cc61d8091805a30aa032c091022a019428884e700a2142c97640658aa6024408a882700ca4aa460384e680cb024408a92a909ce0d440328c2f10961ed4399842d0122045402b93390a6e52ac6b3442d8aa6024408a882700ca30bc2e68def06ae10b4a87853108f6194400580512436139c27b884b0f6a1ccc318862c8ca3024408a842d0426543a318c0570c9e49b223dc5cd1bde10dc23d442d8b9a37bc2a98091022a209c21c85cd085a37ba2e6c4c7098a2812216c55301220454413842d00ca30bc01683570b9a193c94481430702139ca99884a8b9b019461780570ab6208c3dc884b08f70e042734115898e1324a8b4091822a543c23d8065185e015c2a9853b0a6e0ab415b82b30122534c693453b805e144ca5582570a7320943b8951e8a6f131c264951c822b154c08a8da888f7131c2648d67258a347a08ac1150556024208ac2b11a4e13941588d270bfe19d426384c908f64b1408a447b8bfe495428980571a3e34dca55938d08f504560328c2f005e144c6958d67022a0b14a7384f5053a31bc71d83090622379c6a48801049248fc92d44e7898e13246de442d81f6)) (q (ReplayFast.packedGroup 6 0x410a9d1c05b04214e5e9cb8b3494830ba4520539784fe2c529c7ca8b266640942e9901e9f3b07cc27684eb0cf23e729b3c0df04214d5e18b80a526dd4a4e18b82448bab17545444e85868653d43d44c4f83b646e22eacc4f0a4e14c427786e90dea175433f9357234246ec1069289001e01340218e85252626f29abcdf7237608349368043018e35ca999c2f314f94c9e37e86fb053e0a74189810703a94c3e08d8d988ef70c8412245d58baa313c3bd52d781924b3a942c1cb235a3d8604e826c9e4b4b8426a4ed789aa3ace08d92e08ef7149c29892f1237608340078043250a1dec7924e859dae3a1430b82af151a3acc774c32305411dee27785310a4e08348dd800f0ba614cc3bd8617151a0c8c1508ee907a6453a3bdc5270a621dec1e98f60a52703647b08ee90c2e0a841918a8c9e4b13bc1a48e3b25120bdc14f8f251d663b5c1578e84a5134f9c4f34f2589de0a7c77480d913793ba67b08ee9055e3c92942d1bb008608346fb81e71c7549b653e827f14ed313e62785d4a4b7078c8dc524d87820f8276ac1ed1c7517562ea8ed4a483079c0774ed58a4e46ec10680431ebe3b5406c80ed137917562ea8a889c7738ec91fc1cb01d148d690e8f9ca3c703242e151d9a57a47fc3d851b98e2e4cac3d84ecda4ee01ea2eac5d5240a3b348d8c20d01d946860f892109d9b149c298820d1d99427614489e69d9b1bd4374867f0bae2a2c6fb834d24222a1c0dd81ef14523b34039929528560b6c53c4ecd9d9a26f2844c19724213b367a980d91d9941de5ad93ff13cd3e769a985c29db30c8429d4da99692185c5a349d793ae0a0413f89da93af2c2414489d68bab08348dd80430baa0d247ce8da90a6208348dd80430baa47cc8378a8b137a185c7b180d91db136a62758531041a46ec00580430baa0d2429982f7044e3e746d4906f864e2a327cec4ed09d6170c53b8281247226f26d4c25f1b523a4630f8a809b53458c83b8f631db203646d445d585be17542eb8df714fa09fc53b80c701d2075c0f9834326562a1a71dc4ed09d61bf474380e912ba031c2e14e338c6e197270ece1d205e0ef48144e1d87720f3c81d4e07831212526fec283159937ee1ff8b3c9bef26f41448a7c9bdf031c13645d9901e20bc2ec4deb84fa2c4a6f3c28504f62db26eecaff050a2b3a6e6c5d7208936f606381e701e136ce1e283cd1ded36c604e80b89b5f458c8bd83bb1ec536a60188da580b25484a8c807a9b4300fc05c4d97951236462c88b009b1b04ac9b84d7189da13ac6b84d7383ce03a2688c0590f661eec3da91b50e921ccc6884d7184ce089400a82429acf099c1204d6582fa04426afc351237101de01780769ab753847474d57897e501a6a9c1dd27453526143938e9a7f077c9934c5f96ea317a69dc70523c534de24e94309a6b0ffc9f84d33a88650f2698c70927d534be0ef935690bf518c42f4d2d98ba21b2603c543180d1d2e0f0874a9a57144496c4d29866a3a42693c2892499348e06791a09a3f03049cb4d1d82f24d9a268c4bb09a1343639492109a0f00bca8f4ccd83d65072425c35110951ec638b87b09967044c6a94c978192490a63dc4c5211100260048d3498df4274130906e98d706e40e280ee98c3037406f8e6298bb09e445b4c59919209dc45b4c578a6648aa627c5d11511310e24183aa80bf027402f806323b230de9b7823e985f126495e4c2b8082059c0914c298a86151438042c18c6e0b02611c4b12799308604e8099237d307626993ef07c5305e0c184908c171bd4378860b256d302e0e181bb0345301e2ba85210a112ffe03481d497fb079c06281d4976f14fc10c4a1d943a0aac15b9104943b3f541568f9e940b281415682ab1f8d28167ce82b7220101dea51807682634a0c113813125ad280e9c982a092bb132406481d48b47070c2d148a983b6052a453c8a71152142242dc4bb097e2f9a40cc29305711fde2c280a909660eaa3f6cfcf20820adc8c447558b7214223a5c281017a10248d892408b47079c0d185a3016a46b237fc71710b518c62c687070bb517d605f84010b560f8a2e3c0a7090e0eaa29dc09d048914de37486f10d991396392933288fb07cc077444b8e1e50b21cece1929fe355a0a3c70f03ba4ea4a224145856e0abc67240f98aa603e40a281471bba32cc0a280f9028e377429493bf19de1b1c15882ab1b4e363433a83758bfe18a20a3c0f9028a371c07c8145098a13242a98147016631ac1d992291b85051e07c93bf028a33bc0328039298a095c6b24145a77e019437d86eb098613242a9814500b60dd408b802d073a162428685e3028e52f42e7882317762f5c3a383ff00f5051e02b8146873b0dd40a2852f28da4efca70839d19fe38ac1588daf0cea33521cec11700ca074c0e0919d01d60e741ee94fb0df61bac261855318e6381c06d8a0f07fa17ac50e439d80ae130c26494351772280439780db0812207c62a85130ab10dd62a98c4e828f33fc29d8d70828b154c627946d0a5e4bb40258c0b1ca6540a08ecad315c60ff457240f9828a03e42a9814708960dd423e8145073a144402b811c88fb130c26380b306aa315402081671a7e11d2225c0650a22154c018844b01660d546598c55190e171c10582a504a231846868c58889700c40328511022e1d1461543758aa6302c60a82b10165) (q (ReplayFast.packedGroup 6 0x36cc2e08dcd15b2274457c83ff06d129d61c98a74971f3bbc14293b494eb3fd429a9205036e2e3c6b880c7275203bc0f688211ddd1dfe2b3805f0dd242241c985d500be159c10685351fea039407393a90efe4ea429a8acd01160bb451c477f84be00fc278850b09d61bf437d9025204609347f78d71013a05ec7f381d50a7e04e43bf901b0ab2017440f91b5176d27c638890368acf017c2ea856714e926c64f882f105ca26c24f8c9f105c626ea53acde714e93e764e9828715fd379e374928c971f51048124a7581da14d22b3c05f0dd24a342b34a5794ea0bc41728a5694eb2e3c1718a7496fb0a1c4e44a5d93a2271c4f6c3fd139d27ae4f68285050e09ec4f54a5394ba0a1413d8a5294bb297413b82ef16f9297652e82f11761294e6f382f114a53a4e89d91310ba244ba2b3c05f0baa14d47ce8e930a4a149c2b38ddd0a6a3fd406385c109da03c40f6901914aa4d5c410828528d24f9e56183fd159540668129019078a407a9dacaa705c628ba749c5d5041a14d47ce8ff50b82097c9d48e93275b2b649b1c3f715f14d5e51c82f31599478e03582269ddf28e456682e715613186142858d15a106de7778c6080bf06dc1c9805ea36313b427592f323c603ba81bc1db26c5404e1578f649edf40dc7b782af202503de07b8a22a087027c05c4f0194460a0c5d84dfda066096477b4d9194722c046c88af915e634de0ee8d369b9b34cc2e88dcc9b674fd4143827b137d14d68d88dfc80bf06dc27884ed09d6017c78083491b66170c9a480c901de00fc04580830a6a50c26d9c34909e21bf437d80c725e600fc0458535060650740ea82cb1b664ed2780c05f036e022c29a83069b6702746f74535a40a4f9a02fc4ed0baa06dc90293a91bfa14d49fa805f071e36ca02fc3490dfa1bec01f8f0102f6017c0ac81d5019602e2780c6f10df61ba442f806305ea023229ac3210a6936ce6d99033078e3c021b4d04504b23bf20dbc5d506d206dc2b384ed09d6410c2e180c901e207c47facff5209b0a1413d8a92a087031c90e80f103da0c1a81ecbaf07ee2e620dbc1b706d2175427684eb207a170c7fa80c9069203c281ed21d2085387670e903d20660edc82650438b823e7416f8acd15b22be41fb925a9feb2b3413b8a9e9fd301bc1124f618cea0c1a74cc06b27d506de0db93a886d306dc1b485d498c33fd41258f0086d313b49ab943906d2148c33e8f6113a2037c6308aff1d320c8c11c4f61a08e14d4191823915fd318663080df0a76528a29ad0452866096429d8efc86d34d5c9fa8fe9275a14d41b480b901963d8229ad3ad28724d5c9fa834909d614d41ca867524b2494c821877ea75b50e49ab8fe927ea17041a484eb0de21bec37486f5275a0da40c780b9233600549f553ad8a6a0e5433a925924a64b14821c451205a2b927f4d3ad13a13a4e276850b1d26410ca348fe90ee714fca9087730ab1528e74b8e8b849a3a2a777c259049a3bbaa39ce731d3151a6822943304b2099c72f8efca8734d5c6fe5433a08a09347f853ff83b63a129abc2df050e09ec9d485230cfa46c44df89d30b82271ca1c89ad28d2273c4e493d70c3a046c0cf8f7aa3630a1c14289c4836f46c40db4ed58c6e187476384d4836f3b5429385330baa13ac1ca81b708c246ec9fa800b0b820dfa0dbc5330a4e0e5429884eb036d08e630b82388e6b18dc69d41b7a5e246ec10693f5001617041bf846708d206dc51189b91422046c30e8fe304b23bb20dbcaf914722bfc56c8ae507fe046c30e8fd482f707149ab826c81ef4ffc5fb40958c2e1c1405f84c103b21964423883f0eba1f6c0db945f102e052c0a783e101ee0254341811900ea05ec39a53f593a209e454f53f386260a827efcfdf03964fd27efc6fd0df61bd40ea93f305b92dae0ee8fde93db2dac4fd827713d93f7e31b81290e1e3f7a6fecdfd13a13b5676a85d49fbf135440687958eb61e544218fde9b4b00b46d2477f8b821bf437d837f246200543bf4fdf8582052c15786589fa73f4c2eb85d31fbd3f4e7e985d11fa13b5613d8287050a0b7c978820d28663b541a48e3b137e274c2e089c728e650e6386846f08d2273c4e589c907fa18742259439108e2104408878f099a10cc15d547393a6149c29889ad139251ae08d861d1fc217447f154698e1a07741fe84d5101a1e444e494438236187415d4ed5938a3b54183543385be11b4239944306920bdc71d89c1137e273c4e489ad0252170438981dd0236271c0a583fd2865510e07689c4a87b1c1430b8658a8630c0ca18809f07120fbaa18c6fd0dea4ed401382dd02162572a0ec18f25e5017e37e86fb007e023402f92dca7cf0e3c9f354078bda07529d6cc611dfa0364749538f8e1e077426a45d58baa2a223e2c3f7189d17562ea93a9072617543e2938f0dd248440f791a12752148c2b39289275a501c812538f8baa1f149d48df724da031c2b3938f259e28a29f8c2ed14f94eb651482f125111f162ea93ad27520e4c1a487c527524fc42b392890a46501e2e990470c2e41ba9f8ce97208a037c4de52358dfa1bc437d86e9031e04c23e2c4ed09d648d23bfc06d26de475c13642198efe08623bcc7790f8a47ba9f5c2cb044d4f9e33a8534a7bb26f41408a76a75b37dc9d6856724da4b4c18353ad8baa4ea69d48dcd9b9a41429d4c5d30ba2) (ReplayFast.packedGroup 6 0x3e749444a1d8e1e2bfa4f5ca1d208e3dcc157901480bf27ac6c6805ea847016ca3b913b9bae01ea739ce7328e51d6630b87050eb21d7441c88471fdf1a9436b86589e173fbc77a82491e153fbe12a824b1fdd40f630b8b568ef31de40844e3b82521c34a15942f0bae1d744238e329b1b0c9c2cf49eb9c7636346b889eb011628e24f5cd7100be1ba44f581f323ba13624f5d03d0b4617046c68e3b00e6017c29085290dd21bd44f5867f08ce0b7c56c8af915da1c5c09583f726e127ae6b88e3b0286168c2e080c71b1a01cc02f85210a521bf45448ddd15b244ec57c9423025627ac576542387ee508a81ece3b1ae2168c2e080c71b1a017c59994d300e6148429486e90dea2ebc0ee94f50cfe119c16f8ba7173e04aca17875b101a40f4a81550f8e12129c97a5503894a133aa7acbaf028601cc6ee93570e1e53d45d3812b207a4dc2a7ac6fd13d7020c4f554e783ce2572a6ac2f3189d363671d807300be148429486e90dea35c42d185c129aa0a1438a8a7f011628a4a738a8b0cfe11b423382df150e2a0c1fe8d8ca9cf53541428e3b1ae2168c2e08a7f018e53d4a738a86a9eb534c02f54e7811628a4999808300e61bf41fe9423025627ac54154d59ae2168c06385c11c7601cc02f85210a521ba437a8a7d011628bca738acb1a6e5354389867f08ce0b7c6c68ac6a9cf2b0c27784ed03e61364077859f08c212bc90c83f915924ac4212839922d1535637e8d3700e62b3c0458a2f1596020c4f58ac702560bc4a1149eb83ce27ac07754d3a676167aa60c2e91c6552f62308b2ca2771ba437a82df26ae19fc6ee4e3b8b4635c402f859f09e6079c89d8e3aa957496c5434eb38e2604ac25281dd1d66134aa54ca2929474ccc62754699b7a168a0c3c493091a061c93d543990722102a18c1dd0f314e9e38984d49edf1c4c2664a05940a3dba7c1cf8304923dea4f5c4f309e24e9a4ebc9eb13ae27946f5cdeb166550765228a3f04fe293202fc4f300bd4fd60bd81d4a7d7016c76694b2a7cf18dc175865c8bb31c4c2ec84d4a6df12ac3565363821607528e2d1c50f4d4d061fe942aa34b46947998f2b07723cb28f2c02f1a0e016c8f551c98e1e46c60a791c90cb12cf61fd8b3ca0e309848384e83827e0b6a618cc310ed1069e1cc909a82131504741405f834e042402f81f123611e263c4876b0415017e08481a700be479412b8f0f04aa3fd413485c126822b640778f5303e64d8a9a0c25504ae3fd42e0828515860fe47a951e59512069c08491e4a4db29f41768a28a3cb49b47edc0c72481168e7fa926d151104262d192850b46069c02f81090492095c27691e515f23f6c72f832703422c0425490a4a3cb168c02f81090492095c0d384ed04f63f6c72f8a9d0806427a7edc4eb1b23063c05a8fda8b47069c8f285a29a6f0a149f345a3834e04247fa80c70b82017c12b84f109da1bf437886fb03ce486489d818f0342066c0ea84930b4634dc56c8af907ee364269bc28515962b0c5178ad115920ff469b528583424f5a739c2091ce63a241558eb49fb707c437491a1018e4ed4a234109834e2a243748fdb234204248f2c1f30dd2068426c4109821249b489dc0c709e213ac37e86fb03ce02d405b8657031e0c940ea91e326dd04265438a8d24da170453f83fd14fa078c0638715015a13c427784ed0dfa1bc437d81e7016a02dc90c858b0952134c40587d107b20e645428183092a0754084813924f53f6e544805f250a0c8419381a1033629ec546913b0b161c1c342840309524d043548fdb034a213c15591e4a50b2a240d3926d018e13c427586fd0df6079c05a818f016e4ed40ea8657250a0bf280cc2fd08e60bfa32bc6fd0df646bca0f81d526de05f410e8026834f017c80c865682a305440d3814ca7bb11bc54350779b323c9e2308a828caf195c7938d70a04747ec5424f27864e1ba40f48d012421195e6b886e9251a35c41908f27151237342e08d7106423c9c53f84c1064e0b7c27785a5151a408c27282f50cae41da793c4ef09da095c7878255048a3d8c00e82ad05423c9a811cd7106420c9c1a482df1b9a170427784eb0b4a1bd44de8a7f1fce28a45468a7b03b21c1c34293dd0226067c0c69505276a408c54393eb20ee0c0c30b8d9905ba04fc54153eb85be0bdc2318a7910b22a0a811c685145226f49f590770c2e408a9f5c2f714f20a4c7489104a7bb35c41938a8d145237342e08fe7064213bc9ee90770c2e3f54514811b15014f7653d82f714f20a7454082930c3e046c7d250199ae21ba4844901900bd4ed637886fb0dd21bd474c919aa03340646b883271a0140660cd84ed20322a2412b82491f473e8c15b82ab21523afc8874fa39fc63e04156853b06223e8a80ccd7109da0c840cd853b2032095c1248f81056e42a280cc19b0342063c6b88321064e0b7c6e685c109de16944de8a7f1fce2a3453d84c10e0e1a1480c92890c2e195c17a8a29204644ee9eb8a86a047076437885a51a6a4f941cb849d09262a1232bc6170e0e29ec14e8a790c6e0a4ca2f910f107e174432b501989de0bdc14e8a1c9fcf26f42008a7e9bef2df45404dcd9b664f745444d718a6a37dc5444a75a58a48c413649b193620a1c52b477f850a0a1c4fa45d5850a0a1c4fe4567849a3fba02fc56700be1754374877f14ea0d348d092050726))))) (q (q (q (ReplayFast.packedGroup 6 0x5340f7921109d605a455a808b1f3b0e54234920c956b017c29685290996053437481ef24220bd42da85b709de4c9c4f581a7880a27720a6c05f2a82069c0a6805f0b2e28f2367c0a10485069e0d3814d00be16dcaa08597051f2a34551827715a1069e147846d00be069c147814d0b6e1ba48d094571caa13b4aa0852d0b2e2a345818ae9033e18747ce428f851e1ba40d391a105be07c40a6805f0b6a16dc27684eb238a158c17b85e725ca14a4296852b0b2e50e45468afd156a4ac4367812915d254460ee84a508824b828e2c28f034e053402f85b50b6e13b427595410a5214b42cb9439238a2a32a1ccafd07ee2b728e2c1f125ca2ba4581861d0d9d1f5e68e87d71a3d41ce24a81c308bd0a3e02f8565051d28d612b9510851f053402f85e70b2e16dc551414d80be1594147907300be16dcaa6805f034e053483986e923420b7c2f3858908da118451d8a35238a28ca958d02b04920954aa59094a38b1c14a1c507380be15940a6846d051e47140a690732561552e72f8f38a56309dc02f85e70a5216d42db84ef09da551c5618461158a185461183a5084a2b24958839922e947160a6846d00be069c0a69073238a0a3aaa4cb6d0c2a2d8a8e2c5e70b12515c24b85b72a8e2a5c30a8a930e0a076c8e286aaaa8704ac81b4b798c2e187c5bc5073829a11b402f856520e5544684f8249208941ce02f81a7029a179c29685890dd24684a2b828f0b6e13b472a846120e6067c573861f1f3941ce16f86ad8e0a125c0cf86170d5a2154421942d15be3e7608d8f831cbe544a3b1c79d0ec51b3e823907304aa397c7aa414d829a017c3678a370ac6179c2c485b50e1228c425483f7099a202c41c954f14651b3e0a68a3700be159402f814d051e16d42f385290a5a28ec51883f70952185c823918904aa3e720a6c28f00be053436785630dea1ba42f385290cfe0b7c29585b50b6e1694557870903ba544413b8ac301820fdc2548c1d06da119c1ca8ac700e6550aa88c70909524bd440a87af068616dc54946cf829a0a3c02f85b70d9e2abeaa58a9c8d9f053414781dd0e12017c2db954709524bd440588392a550c2e342830a8d570bcc41e414d834e017c2da86e923420b7caac856305ee179c2c4852b2a922b5c55784c10252119c5758ae30c7212ac08d861f2ab61b3c35588550eb61fcc0a69511089d556e2d2954f109e517c1908abaaa2301cca88554983ba1c2402f85630bce1624254953325ea202c41c86a90c3e5522aacc28f00be5564aad85b709da2bec30b95410a5214ac1908241157608b48509097078e0f0c78881a1214d556e2db8a9caab3017c14795578b6a55562c894a303ba2b6c1fb93430d0a554e1908abeaaa3210c41c8feeaa9f12ac30f86aca8a30e6434193f928a2215a7f7c6171fdd55365158277145d552e13b8acaaa930c8455c5547954209dc5674e918c2e54fa147c28f08da3a4454555459cbe090c05080e8aa8704aca9ec70926e10a3e02f95410a5614a42b28e910b6a16dc37485a50dea0a3c3858a292a72076c53b8a7f15162a0454380c10cfe12ac60e82df08ce0db45418395025601cc9b8553785de0bc45224ec79d8e1332a51c6172a753a4602f81a72a82162474884612a6e28a499994a2aa6f1ba48d082df29471c145418a81287318549b7943928593a4602f85b52a7a54dc514953929462a1a147c05f034e550406b85b5150e3a4452383f7051e187c5244e918b12017c2da87091d220fdca99861f16713a4602f8e91051d55062b285e6aa7f1c1425481dd29934f9436b94c8aa7b54dc53e553b8e0a54caa9cca8707ee29fa972d34925c954de51481a70dd254dc8d05533895207749e2428f8a5a14a42e2850b2a66411c147803d0f1154de16f8a871a762a0274ec2491d394dbe382861526dd54d678781b6aa6714a429591529a77077469d86150dae34c2627c2ed189d54c608d8444966f12cc99b4b0b965209f45854b17962e09f459b4a3f947e09f45224b11966209f458849dd93ba0fdc4f1552f9b1e1962a96c311048154ae38785910c2e12a435655298e1e1352993c29f264e51e600e801701a94b8697084ce834f017c2db81a7137f51e44de89bf04ee2712a3cd479050609e45494a91827e0b720d3c05f0aca069c2f34859939e09e454e41a790b2017c2db85970a5216d427681a70b6a16dca93952906422a42a94d52904f2274c23689ceaa532a842368a9c834f549c30b832104822a44a9489bf138e273c4e18c23045a0e940d389ccaa5309e454e8a9527ae0fec0588f9d83423d52548c4cb152226b44e389c31f3a509e1fb9426952309e40f08405284e2a42a93caa304f2275242cc4eb00be16dc2b2852b2a4e165c29485b509da1ba42d2832103d2090490882df2a522a2ca81846d08ce2a3453d8a79150e2a0c342870910b154a64de8a8d14ee29fc30b83fb20e742841309072aa4f4d247f48394a78b4f149ce52d781164b5aa92ca2904f628aaa8eca29050e26b2a8cc12d0899545e30e811b2a273dec12a8eeca8e71b2c9eb4da59b4a3c926fbc40928e52ab67ce8aad023637da556d01528561c4c1fe84d5101a1d6c0a5812902562ab2a88c36d0729540e37486f505ee19faa7acff704963c0aa69cdfb13c951ce1fe89dca857271c1438a7ea02b273c1438a869f3b07740ec89ce9b1b) (ReplayFast.packedGroup 6 0x20243ad88430ff2052c32c81ad0dae4d9251fc42118f51e3691591b3008603b21bdd4d50b6a54e214ac3f71651049e0d38b0f00be0dec5a98b310e222d5c0938a3f163d049e15e8b57166250843d488430f221d6c81e88ff12024adc2f781db05e62d0c32d811b28860ae40a581511a0e0ca4093876906121e3414a437b834e54dc1bd4a3f8c6e2c521bdc1a7029e3a44147413b85b20b5c09d8224834f0c9c1bd8a51161e29342da8a471496293c37481a723420b7c25483f725610dee51f837b064e2d6a1bdca3f0dd2069c8d082df16aa0dec5918129168e2c9e384939686f728fc0d38b0f16b207c41bd4b11839603c251fca3f150d0dee0a781a70b664b9402f837a96170c0c8d046518c6a1942521c1cb01dd0dee23a85b30b621bd409f82dd040e225c631835b26224adc1bd838901860a6401380b701d928fe37481a723420b7c193933287c72c3c54441a7961e053c5218b11161628fc1f181a6962b0bcca10861719910f8e0a78a43161654dc0a783e3147f28fc4d74b0b962a2cd20d3c9e513b616d40d394d487c7053c588814f161e37ac2da8b0b07fe16940ee952910121f5440688430f221c3ca6a8b0916562ca405e811b0c3a051ca2183e31aa6196c683847b28ed292662e88ea94870c9c1908a43164e293a521c6e903d248441908327150e48344d78a4914a2290c0f084a70d0a18749f2520d85be4cca587c14f161e4f727f3c40309a92c3e7f3814f161e11bca924fe78dd23f9c1908327029e2c3c8d093f10b4a54945458a81150e2a3417a870d0976129c90653f185f65492587c14f161e4f762e285a2961f2c3c2368b0f0dd23f9c8d082f714f204a416f8a870e260c9c5468a81272f077408d84a71b352c3e2e2814f0b462a2c3748fe703e2053c58784f70b8a13f42e180c9272e13640d080eea72f3f9c374832723420b7c54393339d222a32944c19f232d48d62ba859a964f2d545a38b5b164e34c630f86851a6138ee0948e3aa447080c10382d6a0df54fc5434b0f829e1bc491a906f272e488c9448b0e8d4f1a1442786a6a61f1fec40e52898e1a050ca9b811b0c3a50b46cc884703b607743fa8b31288a10342078b2f0962305a587cb0f04fe2cb2837cfe70b8a053c02f86e915022a2c8378a870c5a046c30e85432512067c9eb52899fc2497e2eb8fd48a87150c2b55235a46a118454352359fce053c374906ea3d700bc8f58d06a4472c3413f8b2aa3ab15d42ce506f8b8a168c8d082df15022a2c69d906e96d70bac5b547558b7a1d527f3c14f1daf17146e64ed585d6369271dc6371b4938ce38286150cb1374e8d692229b4b046c30e952e955b374ca434905825238eca188da51c65225e103835f0c12142232fc897113214222fac903120a14220bdc8ff120214220a7c14f0b6e05ec9698d70829f16dc54485b702f635c42fa8a2908da118433c8a8b00e605ec999870d14fa2a0454181db0256053c3ae88470c3a50b22fac5b702f617045448a2914fa2a1c53f8a810e2a0ff42fa8a7d03b6119c541812b27e23b5a0a3c12b028e50b421c8f248beb05ec54385b71512170453f83fd151628a4a6a8a7c82f717d432f86e923420bd40f880c70dfa1bec04591f3246a05eca484779840a080c6f7465f8cbe4dcc2fa46d18bfa18b232fc6e90bea07c48d082df018e16dc2e086fd0df62a245148a8714fe2a0438981dd07fa046c6a98f2500e604948ea91f28beb17d49ee86e903de484417a82df0b6e13942e08fe715024a2438789bd14f2078476a45f58bea11b42db87790be9196e32f86d10cb51de6944834d05be50cc79389bd03b22a243868a8120de185498745f58b6e50cc54385bf00be2a042fa856b0b8216dc7f386e908ce2a0c095928d05be1de2439c87310e214223ccc6350cb917d619385f48ef3077454487131dad17d62fa84670b6e50cc5438a8103ba17047f385bb0b7e017c37886e90b4a22dc544942b137a22ec5468713274e34d4284880b072e20e43bc860d0cea17f490881b924be125454247798b6e170437486f52a0619fc16f8aac8beb16dca198a871502170412f8475251207747f3952910121f5440687eb0e1e1124544942b137a2a342fa84a70c2a0db43bc879914f2318c2069530a873017c2ce4fe79fce534aa19d51d14992ab65448aad14514a269448b5896df55245b7531b952e09dc5624b1593ce09f458a4b119622278a51aca352865471638491c49f3b1a1430a86a69d8f03540ea48598e1e18742528ec6834f132c0d3414d89524c6c41e405f829a017c2da8859156b13ac2b29541011611a429592cf072a03141bf485980be16dc42c89be954b0bbc92d4859864e2a9455a805f0b6e05342378f9d10b1471625484cc954b2ad40a684e500be16dc5528f9d21432a8413c89d29f3b15942759541011614ac7ce4aa9811603b2552c14d09ca1ba40f792110c561c3c02f84cb156a0bd416f85b50b6e13bc27691c5264e0c84120829d154a18dc5548659108e210440888392a561294a1c84cc95532b4c55c83f705264412552caa5155208b41fb90a0a64f187430b8ae8a38b1c3c54a8a9715460fdc254861d23892ad655a93dd029936a630e8da8a5631c3c30b91c4a41b29e453d86370d0a517c427926e956b017c55a9540a38b1334406880b108620e432c86d724dd2ad629585210dd2)) (q (ReplayFast.packedGroup 6 0x118433c8aed00e6069a50cc5b70b76170437885a517622ecc3828b99098207cc0638b9f08c203bc9ab8615174e486431a942d108e20fc3fa945f288a2e442068e07175927ee07985b7057603dc0938f0105e227ec1418a2503b61aac3d4884314221c4430a942d08c228624fdc5b7057603dc5d981271e0203cc5cf89fb08c22e9a4fdc9fb03b21c145bec12b0c6a0bc46d240f3857603dc09f85b717e62fd45d7870505e6076c1a187a90f4e20e4079884316b71c147f742bb85764cec093828501ee04fc5654b0f9b1e197215dc12701ee0a1456886e90576017c093813f01ee0a1456585b7246a16ec2e0858d03ce031c0778ccd1586486456489ff87f20e648b742bb81ee017c2db9235024e0a1414389ff0b1a17544fa936f10aa1e4430a862b05e2046c5ad82ba81ef2c3c07b813f26e628da5aad053049209547d18f62961f03dc2db8a392a3a03de09f85b7161e2d545f9832726e603da5aacb0f027e2d549b98afa96ab16dc6c64b0f827e2c3c5919373161e017c2db8327246a2d540934b5b824e095c12a8fe303363d8a5aac3270c5608e41f1814f0236164425592891fc52c8e2db8af8963f095c12a8eea86f718541bd4b0f961e04fc2db9015024e0d3416f870d050e0c9c19083e31386163430b86850d4a2154421942d08c2272a0d3c12b13e104fe2db8b1f147216dc093813f034e377232bd441287d069e09f8b1f0b6e17049ab8ad90f8a2b3209fc1a7027e1ba48d081f1018e141428185bb0b7e487404383030cae4ed46f78fdf0a764bca32bc5050a0605fc32b4b1f963e28ec0938b23163e16dc6ee4b2f84ae09247c04b23963e170419381272aaa2c0a482c1dd2a522034421871312092c7e0938285034e2c7c51785c10dd2468451882df07fa0c9c5918a3c965b0b144f54b23a562129c5194b1f963e07743898127050a132c2e08d372a520bc4406880b108620e45918325156e2b14594c1dd2a5220243cd880d10861e44178861d0236510c32c8f2504921b5c9fd4b23850a2b446308fee963f069c587c5bf1b224bca528c2eb03ba1c3c3ca8a50834f069c2db81271bce14d23cac1290c6e1e520d3c5b705be2c3c51c81270b6e0b7c0d34b0f824e16dca8e81a7829e35c40d38b0e963b2284175891c962f18dc42c4b15aa5218d470748cb91c20a1446548eb86064842458d28f07292116437828711c11cd61028203040e500209fc05f0b6e132c09386e90dea2c5439a87792342499c6ee835f06b62114469889508ea04fc22f88eb024a18dc38781dd1b491cd602f84cb0e6a22c447547358b6e28fc39a82eb2a3a28e258ac05f09960c0c458c13f08e91cd62db812700be053c51f87352a3a22c445992668e6b35c40ee8735161f0c9c1f14a3f9b1a2bfa475c8c11186499a09fc6f5027e23ac631835b24ce080c10382dc91d716ec2df86f506be225c933820305b90f8e580828713a9069e0ee8709094e4bd44058839101a1e4408d861f273a095c15d414f96fa2b92093c12708e6053c4808126829f28a41f181270ad2069c2f385890b6616c40a7805f0dd21bd40ee8a3f234219fc54088eb0c1a188c1478a498e12129c9e24a3f834e28fc52482fc94a31ea43d84a4985be28fc1f185b1029e07c4a06814f07c616d40938a770de2294452484671505292654081dd0976046c0a587570f260cc453f8a7901824e245244a51824e119c58e4a49a7b60a44149831f14f528fe1f181270ad216cc2d8814f00be1ba437a8a3f234219fc09d85ff11d528fe09382f715020b7c2338a830256077408d814b0eb61ea43d88a7c834f049c0d3890188da2a1a0d3ca2912022a040a789bf0dd24a3453c812903ba0b7c08d814b0eae1e4c3f782df07c6069c2828503024e017c33a8467150618e49ed8b23089924060a783e3034e26fc2d981270dd21bd417b813b0bfe15a433f42958d8a1682093c29508de049a14ac295151523ae45d850918b223aa14ac295150d19460f083ff09a90a561f1865112022a042da829503c654e48dc42959202053c38785b30b6a16c402f8b0911e623d45948509052a29242528859099a18d44048b2d0faa28fc68f8b2e9493240414784a7256124061778a7c8ca32a2c09381ef0dd24844190832705be16946d48a8d08d21942439c4a723b1049e5148127151519463828a7b15060cb43428650824f0bc4093887307c6017c2d89457096a16845284873829e2924093933b120236a44398b1503b22c3a58aca4713b52c3e382811b148e3664a5e4a518342179c525c39301d929261938a8d0e0a0c9c6d483210b4a29ec19686851492194625f865094933c9c09345c389ee13f42e14a4783b61c4441e84ab162a1e9c36b883924dd27a62608d1d0d124c3a480cb2b161a09f44ef4873962e27a20d3c8bb034d0dee09486372a5d069e2d985b1029e017c4398a49256d049e58781a7024e29345278a4b148a16d452383f72951049e54581a7161e017c093837b16a62d0c47f8901256e2cc40ed82f30e22187408d8d99169628fc5aa85fd14a238ec58f4a5198c60e1c5284b558b6a2cec5a783991686127c2d883a51f96067c8bc4b23881a0a443054a518d8e179a1bdc127034e54dc528837b161e2d1425291d894a32c3c02f8b3311e623d42da92b716522cac38781dd0c3a046c6cc8b2d147e2cbc24c92f5101a) (q (ReplayFast.packedGroup 6 0x111402f85b7024e14d40f786e92422083c521815d120a066c51f85bb0fd5290e079812d088a049c2db86e90a6a07bc908805f041e05744829535064e48d2482c6fd0df6099c13493f4888b04b40938db30de21bf437d86f500be03cc4df8445148647340f785b11cbe1ba4908820f214224144df4a53952e09e44e44a438b62179c515c3270b41289637e86fb0cf21b3c8eb4445825a049c6d980f3137e07bc02f86e92422083c2d886fd0de21bec37a8a25239a1112512c12d024e36cc2f380f3137e07bc23786e924220bd42d885b30b6a017c0b48a2b034e005c10785a106461b1c5124a2b8dd203cc09689bf03de48440b481271b6611bc17a85b10b6a017c10785a125da0c8c363800f144b0a6c4f58e7301be28664e383f7139d1766005800d01a90c4e085831305351116a9a867904860c5c0509490825b03cc04580f325a2049c0968277067603cc0f686fd0de21bec37a84450b462abc2da85b30b622a54aa28a1901da03c406285d9239a0fdc51a4a1980be083a096c0f308de04b2222c46f01e504b6079812d25a61112226ce9d1d2d111637480f30b8a4b5c093827b0b462a8454e8a9523420bd41fe82df151e18dc42c8a96825b111457f80f3011611149688af903da022c374805f041e28642d191a105ea0b7c55880f1038a11a457686370de204b4572861d0896211c3fa844d081a103c0d0849115e52866093805f01d2030c8ea953513f715fc121444581e6022c96b81ed024e017c37e86f10df61bd42db85b30b622aa4aa2922b01e203142ec91cd146a111456d83f715f511160798aa903da16dc04585b12a8a1bc437e86fb0dea4b5c2d980f1018a17648e6844501e61ba48d0805f245616c4093890582d21fae193862b264e2d5412682571fed1aae14993da888b017c554922b024e07b42db808b0b62551437886fd0df61bd496b85b301e203142ec91cd146a111455745d98bce4f2c0d3c39508d20dfa07bc0a503a903ce07980f7034e549451c41a781ee069c079812700be16c4aa681f10bb2503419386aa8bb3049c07980f70bb20c9caa645d9824e03cc07b85b5146e1764aa6805f041e16c42d083210cf228d22ecc3f7146106e60dc93c2827f15f490c40f781ee03cc09f83270b4504fe07b813f01e6017c91a85a316022bfc30b83210cf2365c31585d881ef049c0d380f300be16d42d880f72a8e0c9c1908b030cf21aacaaa8afa836316c42d040f781ee069c07983250fd60c9c2da8127036209dc98d8ac3155e2adc38783f716511f164a883f7128911161fb8ac2836f0bc474840f78b62049c0d380f300be11140f881b701ed1aaea2b81a10f1a1684a9a444581e60a3c2d88127034e03cc02f844503e606dea2b940d0b42179c0d08f0f01da48cc0db4445824e06c413b86ab173a12a422246ab824e03cc55782f11a7511165ce81dd05e2111215dc70509524bd20d8c1b1027e03cc54f41b183620c9c15d434387ee133a15dc34301e62dfc093805f036216442d885a105750d0e0d88327034e06c407b945701e616c4093805f0b4207c4a06878d034254d20d8c1a701e61aac0d88b6d06861fac5bd43438b6a2dcc1fb8c4e83631aac0d380f303621f1417981db0e220d0c3d487a50f361fac5bb88430f221d6c093811b0c3a510c0a58659049206b436b830f064a2d7a3e2c1b10b6a0bcc8ec87c5094a2dc20d8c0d703622da43f5c4b528ad06c60d88b628f2b51245b341b183ba16d45b083f72a52203442187eb0e1e1694178879516fa18745ae81b10cb51aae07981270d56551a356c1bb14851aae079828f0b62017c2d085b5034e03cc09386e90d5a24140ed82f30d561ea442180f30bce154c5bc865a920b2d845b481f328ae1644666940d074a2d9c1cc9099049606847a446ad81e6049c35682f309524762356cb6f0b2254ea0d3c6ad034e049c13c89ac8d5b03cc51581a781e626fc07981a72142049a0d3c327034d1766093805f1209069e09381a704f203dc079805f1b66083c2d895270c2e0d3416f84610c5627249eb811b033e1ab412b8f7a834f03dc079812700be083c3158a9727ae187408d819f0342544a07bc32701e603dc0d3812700be083c57e8617064219e455d822d15c618ac2ec41a781e604fc07b81a7064219e4093805f041e555c560822d0c562ba499385d99fee046c12a8f8303363c42223c3f72685111630b870f2991069e3748dcd23420b7c7488b0081ef0c9c07b41479eca09347bc40f785e203cc07b8a9c827f04fc99d812701e627ec2e28a5301e627ec093827b050a2da45b6828716c6069c07989fb024e09ec1428b6d16d2077438682870b4a163c20193a70bb220343f58843028e06c65b284a503ba187408d92e11aa6111c22281b106ca1034a118c63183a0ddc5b041a7834e2d724fdc327027f03cc093827b027e2a8215dc0f316fe049c02f8b790c5627ea09fc13f024e03cc826413f827e03cc76b82bb024d27ee1908679120b42a4124824b20a648ac7b146798afe090215dc6e904f62a8c2c78a9723420b7c386827b26de185442a8843285a118454c413f81e6049c13d813f1539069e2018904827f049c13d8aa30b1a528a07bca971a762a8a079c5b701e628e407980f7024e0a1451740f381e64cec15d813f164503ce07b85b7024e377407b82bb0b6e03cc4fd8a1905e6) (ReplayFast.packedGroup 6 0x3db41579010a7bb16dc8e193dd04dd4ffe9c9829ca7f74fec4c1861d13554fee30f861713014fd6a0391c2a7e709bc8df80cf044d4fc600a80cb044e470a300c6050c021c029f7c6430e02181422f53e5a996040406591bea7b71ca49ed92e6a7bb032c12253db8b6e0d342618729066615842b293d70bd21b2c74a826f237e033c11382cd0e024f162bb85a08f133f0c15590fe85171e2414553c38a8e089a9dac58923cd4eb62fd85f90e0119ce339925296f3077c3888b79068d4e76298862ea5f71c848f3434583be0a0c1a2463d8e12129c30f868525f6133231dc63d0c7614229cbc721259218ec311867ea71316ac20085daa70f0a2458e536f8b6a4d9639385ea915304ac31a8711068e1ea43ad87f3108622a4a2284390cb1404e39291a099c71c4c809444b8e1e0bbc671844aa6af1c64366534586ee506a2eec6dd0bb9404e0f0840909a93bce76d82af1de53fb68098feca683079c999c6cb03451a3638d868d0e021a3c904532d8b6a1c6c0f3934481031ca42da80c914be17a468b916080ff0204000807ea6571534380530fa64e4c3a991c121023e0ce496181d502fe4dda98ad45b004e4b0c0318272a61f2b9c30f8b02a61b080c13a530b83be3f5a970c2ab1f6d4b460ef8344a56312842079192a54304cc0b94bb1a196438c21e8f8c8eff2ec43bf828905062d125d8cbb113e94a26511828316b12ec6508828513bd1dfe595877f173d2cd659a85d5176140de81b90cf21e211047c85269887a4332711c4eb1c454996200945ca47f433c87584371f21484e2b08565243d36460f18d90a41b1bc437285e8a403158c2af921e861f04cc18341af84ee08b438a85ad061e098c0d481af28290c3e3c287830f3a1e9418781a5265147b69c893950fb61e1a07cc0f91419475e39085eaa393148427a85770cd215aa843cf1f049e421a8dcc1e3264520ae13d882a8fe312643f84f09aa6a3c2228bc51f0a2d3a5e2c48e969acf15fc6b34b378d1e2cda741c64b1d053fa62a88fe8a35710049865199880e4e1a7a4d2131e920f141e683b31e6d45be8b79199078a0f3479551999e5e0f4c88a516fa262446c1e38f32a13317041ae90990259451e1d99112a26b0f441e18f2ea22f0e4c2f34fdf87860ec48644f09a3563f7c784824f1e4142a64c58995081e25fa7a4cf49076a0f1c8a34f499e7e0ebc7a45099803e499a83fca8714fe29e45458a2926822a22839c5210b394146031854aa09b0edc7a1504983ba217277dcefd075e3bea780d2470a9536667808d99254140f61e583d12195139e9d6840309cd40de81b8f9708763e2281bc43f087a434a80ac2e915553ffe0f992389fef1c4c9858f6e9b1b1c4c6c64ed79dae2b2a6d2cda516393fbe53e8a2905e62a2a7efd1ab04a23c227ebcda526513f06a558a7c9b4b4c546d24e8f8dfa1bec7474fa38a5647527bbd0491eee10e48274f65952e2b1413f8ae49e4b19f41ca4f0f9f4e3edc21a8fae9d8b147487b4ec19d820ebc1e28ec48a2f145c28890509da3144c28c851f22bd3af606392e48a97152c1124ebb9d76110421b91349d77447421c91169d0301740fd809724d139ee75d8e7b1d0210d47444ebb9d76110421b8ed09d773af421c8eba9e034a8421c844121992a5613b8a949d373abc74682511d353bae873825121053b5e57c827f153901de02c80769d3b16e49048b2893f7099c4fd473181f61cc24fec60913f93a5e28b851486d30da412b8f5304aa0da2748d00304b63c6a742d009210e09448794e3baa6a049a707c3b3078a4322703d07d04a23ff2556cfff04a241fa522caad1489293e3c19390906b1c542c7883494832ab45208a4e90bb1c4c42e4bf38e222fcc1a34deb8dfa1bec6f3c10d084d2176201858f10b937760f181db115936a67eb84351f812c7638a8346913b22741798b1c9b4b1c542ed4d99a4023e3a6c8d32b23f9363e389885c9b1b4c2c2674d3783c61c5c99648358bb620d43d7834499b31c5481b47778a821dda664c52906e931861dd91249767187c9f2430d976620f2055c1c3039602ac8d641ad858206b41864c5d8c2a129c9f2484da4ca50a442683d507a2451a627c495096d307668f93ef06852fd630b942117e7336432d4bb399b250f25afc29b003a2d7a5d7cf2f01b23ada04ac2f10c6a04ac04a4bad8b161aa25d3c37708bd2d7e14d801716bd2e6625893369723127c4f44b7f8bae174c8cc4b7b8c2e1c140ef82ef107a2de666c942c96ef20fca1e4b7383c254a25b8c8390d4505360f1871702992c563878b1496bf03545af49fd821e10aa4ddc9bb13fa0bc44d949bb85da0bbc4dd4b6f8c6e0ba45914a158c2e187450a4b6d9022194243dc88b04fe21ea038c37900e12da690881bb05b52d9e37886f520e5227658e82e911392d9637e86fb0dea0b740ea8b5f27e51dde02e877696c314a42cc4b5f8dfa1bec083936296bb07748e44b558a920dfa594c0c907dd2c8e3888e849623016c01791ec95831c449ff4a8f837648fa3c7c78f0f4d290e0dd8b10888b125c29b412d8afa0ea2079c6e9024e03cc0968445148616dc2df853503de484417a8159250e241413680cb1b42049c2db920500be4754a9a409b813602640ea4a43825a03cc4df81ef0dd211144e3c17124211fae20283f7138d111602f84450b6e16ec2ce80f3025a)))) (q (q (ReplayFast.packedGroup 6 0x2454493836b063e186430888531a8e36ec49b821723de08cca50475d8052102c1d4800d06d63754602835d098212e425d921912ce31a4160875c8297120c230814a8ebb0f348e68dda8583151432185088297119c26084bb177200a462381ab03661b545ec846906ee29a46318b8527ce0bac423883f0eba1e4c0a582af05811a36346848307422f3423084c109762ee25e6c46108ce311c26084bb178e185463d8bc897331c6c2f4468d8af21a340148e51071a376c6238461097a12ec5ea83c708824ee4642468d8d1a118425e84bb0b1e2d3a346c68d078a0f341c68cd08d1b11842be8579097a12ec5f785e30e3612da2aec4510906310c27e8424805300a41e2868d0aba00a4346840b100b0f241e692ed009631f2346c029188e0f1420583cd19a24bdc8ce92a91009153625e84bf179900a62a680290d1920062bc85088053102c623880125da4aa49e595011a7200a41c08805179e10e421f8b98900b20146264b9988164bb4006950127964aa45cc8c46979f12fc6078cad01b6508a5cccbe3076a0adc6608cbb297a32c2400c40b188e2004976800d0052012c027804500a20e045cc8d0f179e526c3e3874917c60adc6268c0f01b6016c03d4be398a6340c68483b5297a33da5e7cdf118da37b41da94bd1bc92e663f387bf293632b415b8cf09003102c40092ec900b0adc629480180a2013c0258c4710020f2c6264801856e0f2c62947df87963212346c54d08164aa48ce8d391a26201464280db188115363ef83c70fbe1534623850f0d1a10d46f08d0f00621f9c62087bf29360e246fc468d8d1a0ebc708468d87860e5c71c8e471a32120c27e92911c96332a2a6cc4708160f1c1e183af173215340d08e088a9b143c25c835d0af2527490c859d0b4216d438d8801002200a402480471bc2312c3468525179e52643008d090a1215346a64bcf897e12ec7188cbb095e11045e74b9998e2534463e4801813e486499680b88fbf102c6ed87df18d20ed41e58dc129a2373a3efc55308161f7c400859d0b421c6c90384c1097a12ec90c8b3717850e7e26084bd012e15cc1cf48018af237041d881a11b9d1f7e2058c47097a12fc3ef85770af24cec5cc8e1708c211b45f1861517c11f8e230837e8fbf4cec2d045258b3a16842da871b0d1e1c043218ece895b13d42ce440b895a311c29285330fc6200420581a1079235da3eec4c1097e12ec5de885b0b6a1c842f1440b8b9e130425d838f0fbe304c06f87dd08151f7e2e782570fbe0adc0cd8c0e8fbf130425d80df0fbe341a400c7e30a5614cc27684c10976344c6c085d7071e310406f87df005e0ab44008d9f1d7e3542648c1030245201625f838f070231046fc802f28451f8e29585330fc60f341e48c5318fa0adc0cf8c4c8fc7344c64287e31b011f763ee872f29360e046784525895a14944028c810a4a14ac1e68e50900b12b4292852b1ca20f240d08e42895b324425688051bb60f34668c1a118d120162908dd50a5a33b40d08c691ac61f8e26084bb0bae543406e87de8fc3037c6b144ad992212b46ea85211bb615761e48dce895b32446e78c471ac6142c26084bd0976175c3f1855d297636ec1c48c2701be102c3f088050c3a185c25647e38bae130425d881f10461cbc3f1949b081636ec06f8389184d11ee23d949a9923311c6688c911cad39761e28e469caf395c1e283c31c8d395e27784ed0a1614b41e383c3075e34247048c7d007a48646f08e311a9a51c415b8cc09a9b00f46f8941b293650443e38d4d0ee220046bb4c91878e395c623850b1cba4c0c6f0803b078a324429693b9833a332a648c19d19214c0e72b8e5d09da4c0c2968d0329320ebc67b5303892e13b41e283af1a313976629852d078a321272bcc47078e0ebc285803d1bc213b472e819d056e395a72ec50b007a378427784ed18f231c46218483003a10aa72bccb1293232ea725c4411c2d38fe24183af1c1933466688c469c2f12f425f84bb179a11845ea4dff856e32726f0c4351bfd3346668843b086a0f141e383af1bc1334628583c707860f141d78cd11bc237fe1b393031a1d37862768d190a4232047218e0d293238d268cce47190a3844a4c8e389a1f12f425f85f1082d334601e8cd10a42149c6894cd1807a343c29683c51ca1322e04f8026820b04146154c47a90e334425e84bf188e378401d83c707860f141d78c8b1c96397470b8579293238fc07d843708321cdc3db83670a3e4a6468c4c47871a0e3c6238e57070252ac6ff87c72772016c3a492ed0096322c06d943ea773142c299852b1a324ee472e54bd8af2310aa4dc4c1097e526aa56d303097a12fc07d8418a95712fc1c78381188e51dc6ff54a9820a009aa4fc05b06e1521ea43949f191552463b88d06a90f521c6f083cd2921527ea438de1033a392c1e49491aa023972a43c3c70786322c0ce8e4a8fbf102c3ef876ca887147c105543f805601ea9dcc7c70e5e1dc440f8d070b1e52ca9d3c53f00b21ecca4f91b50435113e9d393b9089d50f633c94ad22c150ce25793d6a863188c3128754a8570cdc3208700a8531c9c98f91e714be4ceca6654158152531aa06c5630abe1422a03c05f14bd5006a7a825504923c429b6c00f26d94ff6008801f0171467e8cf82289f3713fc27885a09edb3db415b82ad1f35404618c93fc9edb) (ReplayFast.packedGroup 6 0x122422983eb046612241b7863f0c961bbc0e884b9000e4eb406481c50922339c234845b18f6189a22dc0070c1a1b7c0d581b30daa12ec29785230bc60e54510807308b6101c4f787e1136d116e5c687e114e50dbe377845b06dd12260e881cb09721c041bb845f09120fb21f5c6f50466072c1f5845f000e17f41af83e9019211842da84bb07ce20fa3aec2f1236108ce233875d04660df4003837707de0fcc42984f30a0a18b2429c35d000e214c1b585fd09061d5421089158a5e1842429c68f000e070c22a86c909211d7600384670c551846308875c906f273c2038af890030e8c1ae8139004e108c1b547e185d646c23aece5d1b9d18461e183c91bb508ce997875d000e183436f84bd035606cc36a84bb06ba1184234846706ee18444c88bf114e20fcc4fe87550a5e148c1ca8073046646c21bec5bd06fa0fca3aec0070dbe12f40d581b30daa12ec2fe861188c211a4233837714e22fc4631854d9daa2e2a210c35d0a5220021f3c0070a5214bc1f38e11075e376a1f3c3b3078a37021f2c5690bd50dbe0e283e70929001e62384bd097e12ec1b783e5000e2f7c233861088170fb41f786f50053072c22f4007800e00a4623854d08161d741f683ef0de2071424a440b8a9a001c41b83ed000e153441b8b2906be0dbc20584bb0b6a1f84210883f8eaa266c20388868fc312fc25d87e117c920de1f28029188e0e1c1c08dd5087638fc72147e1897e12ec5948407142d1f0e34784948e6f0fb41f786f1279d123e246848f0de24f4a34bc18926bd15361b78c4707ca12fc25d84c1177a119c30e8bc687cb0dbc003840b07ca130425e84bb177225ec5ea897d06ee18645b384210ea90f961f2836f88da118462384bd097e0dbc5f0861d0a990dbe003836f0d2e1cdc6e083c31c111cde1d783b11b9d1a5e003802908161f821b7c461000e00a42058c4706de12bc39b86970f861f868ce838d19020ed470647c3800e00a42058dd51b820e1c1d983ed1bb616d491a4737988e0dbc00384bf0f860e0439b47c387da2ca42da8a0b080e2f4239bc029188e0e1c3ae8e3f1ba91a5e1e183c7075e11047048c71033a32c230cc3ed22c211441be81c506e21252292cb6707d90dc634986970a11001e1b88461000e00a42928e430c320f0c6ea46198a4a00a4205861925de320230cc007005214941e58e428a4b0dc42058c47097218641e183c907961f0c1c68c051bb615e4a4e8737013e532ca4e8579180a0d7425c84bb1b9610c429247c3871a31a230cc38d000e0dc41ae840b188e373c1e283c71c8e31f42bc949d24321864a4e8579000e30241b8840b097238c439bc453091247342ce4619981212e425d84350a4b25ec292441f8e4250342f5437186e20f9625f84bb15d50dc6237846d000e4f5c3e180290816311c25e84bf06e21c9c38e83e50c32107c5f08beb17da0e84255858b0b32391a20fc4bf0c2a29bc20f8ba887cb1b7c0d584bf17a62e6c39b8a6686e311bc236800727ae00a436f81ab0daa12fc989837117a62e6c5338a0b05e619741f2884901be32e21b8c46d188e18741b84619887e18641c68e428f87001c01486df098206ac25f84bb177a4f5c5cb868d177e11bc530873785e62c8a346c4bf097613042368bbc883f0bcc20f4619888210fc6e7441f8dbe06ac0d986d5161d052e06483f2800f052c014840b188e1864003841f090f12fc56f441f8906121c2b484bf0976107c30e8be6883f12fc25783710c2a2bc21b8c4bf15dd0dbe26084bf09762ef423684af176a2efc30a8bc0800f311c20580290c32120c243838d000e372c1e292031c71001e62380290c32120c3ae840b090e0e4c1c684bd097e17c41b8836f0f8e1f0c3a487371a1e107c21a8003000e309c3f0807a86e336ec3468c2c86df130425f836f06e2136c000805b1bc2309a243c75d098212fc6fa8e35090e0e3c6ea851b086a37846878001106d121e71a875d1bea130425f8395187a121c02d8d0f106f52941b8475d87020e241c38c3d1baa38d4346c0310c87146c6f046198296311c25e84bf09762f7c2a6846d0c3a2f820a5cc47029612f425d846108ce2f54308c61d17e1150e05383aa87cb1b7c0d581b30daa472a1b5c6f507ca117a119c2df042f0bac8e98b8a82971184623814b0906085c2208435197606741e38c78842f085c20580290d1a052c1ae84b9097625ec1e283c706d608cc2928e5086d706845fc423388160d7434684bb12f6052c1e28217090612e411985251c7108ce1ae868d02960f1c1e28485046606846424233988e343c3f288370be2102c25d897b0582146c25c91cd0b321a7c35f86211852193c92e4217988e102c014868d02961214241835d098212e425d83a92432007c1e283c7190a32045fc8c79058210d48e68599095e2ee20a5c4610906085c1198217188e102c01484830296121c346835d06d5121e97b838d1c6a10e4662436b86ee119c014840b188e130425e84bf1baa372c6dd83930be2309c02d83710f861cdc20f80fd1b16081c160845f0396150c1f942338d1a0d74014840b098212ec1d4921912ce2f14006840706d6281c6ea8393070e0b04547845e842f052c242868d0052102c623846908ce1d74243848509060d7436a84bf09760ddc631941b2486072c22f86430c8e4a6c284801103ee081c4cf8869115a)) (q (ReplayFast.packedGroup 6 0x8247b6878889c30f1c1e9904489bb13d4276856a89b713ec279856a897314042798598891f13fc2788598891308149864463866e04dc9b184218c820b62111c2e71499086610c8dd9066a088c93894891b7e0f046334223843237646b08335066e0ce46a28421049a2c1c582822327d2118a111c33706722c1419a8b071952088c231c2931b11088e19a83370672523c71e8dc91bbe10e458642199ac252146a282190492121c67542199ac201542318c2500b252142108d45187e377c2438ceb005e088c10c8c4a890f0cd40df81c70666536c19492992665118e9de8ceb187e377ca618223866a0cdc9f48222884301541308d44883f0cec520441d86c221441e383c31eb50fae0ed81df136d0006710800129c6536463f83cd1c91000670580011c920ecc71040018002342c94c8e21076a31fa000c3eb141a144c0008e210bae35e21f5c41f071a3742000c41d083e3744a718e0b07d6015c2ac881f104a1cbc3b8820b1a0e000461d83851be6204c1ee8e20883f132420e84c5083e48a4705441f875e388220ecc7f083a382c1da8e20883b536472483d329f637421f5c3eb083e53ac20e441f9a9e09246bc441d9c9a0adc6618d7904aa066c63f43eb9c92095c6bc43e98e160bbc41e87a92aa21e9a1d0c0fb087217c420e4237846e3e9421a8fa0846f110421b91068433024c1d084dd09b6086411b43a184160e843b484e10efa08da1f3c5131a0e4e343ba43a19862082a0d6c2e5052618dc34281ad16ed0df639485e4835b1e4c3cd81ac86eb126461793b108fd0dae250847e868f06ec9084233867216fc380413d9cce39c41568e6280534adc2f54007805204f4003933b0c5500a609e802908c61a320d9c03f1915061e233862c827b08cc26084bb005212f45e181b309662f2424b8187097e2ef4003860d0dbe1b6c36a846708d2189c5e3837514c613f42fd85fd2902486409e86a310aa210c32c82df05d6474c5c1413d879a04f2119c029098212f425d8bc3036612cc0c384bf177a001c976800d08ce189c27e85fb0bfa0ea4a4041b38466061c8ce80070466130425d8029097a2f0c0c385d30bc6060c4b48967036508ce0038029098212f425d8bc30bc6060c0c3896912ce18440d9c1b309ea1b1c5b08629256e107a10bc6c70b4106ce1b884210925061e1f380070a5214bc27680292432061c00385290a5e1b420c3cc85027b0f146344029800e04f4337818700521c6c31385290a46179a014c007027a19bc01486bb0c5500a6014813d000e4f540d986110a521ae4a4641b3827a00a49ea8187000e14bc97788050c4e1ae42a64029827a00a439581b306d611843ef4029827a0dac0d984bd097612fc5ef82df0dd21b9c1bb8469005229c44fe821683670dac3278187027a1ba4003860d0dbe12f40d581b30daa12fc25d823317be0ddc23483f314e2032432c91b114360fac42480df0c4e1ebc1a3871f175508ce1b5813d0e3a08ca1b5c13d06d612f425f84bb17be1c8c5f0436b88c204f400384bd097619bc5f84187827a1ba437380070c1a17fc2fe836b06fa1c8c39581870dce1b7c25e81ab0daa12fc5d28be1199e12fc25e8ba505be1f74174935b170d0df625d836b097a04f437386e9000e17f425f818717bd0dae09e86e5000e17f460b813d000e1aec337862a830f0ddc014c02907e504f6003848706fa17f409e8377081504f63f08187097a12ec5ea83a3000e0df42fe85050a06123c24387e1030e12ec1d086fd0b6a0fa41b58bd7037604f409c8407141e021c91280ea874317fc25c84bb275a0cdc02a8c01170a0afc72a8c0286fb121c3f0818709761cdc292897b10021d5430c83a10a12191c244837c900312ec3f08187000e25ec39b84870a5e14a4291920b17ae0f9c2038a0f01920ddc1ca83f30106021c400452586be0d741ad85248e6f1f840c384bd09762f52247c4bd0fc212ec247818717a9123e243883f091e114439b483f890e20fc0e283e909121bbc2298490907f121c41f86f106ee0fca41fc4b9000e121c41f837d07420d74429885b122a142242dc7e1030e12ec4bd48538972001c243883f06fa1f840c384bb12f6108241fc5fd0922070c0e3836b27591f862308487830e121a22dd4e50c4d061e0c3933b08b51f7e23787dd897a12fc5d282f314d51d761748855108638ca368c3cd078e376a2f1c5fb0bfa305a1b7c36f0c4d061e0c3845b88b608ce327862b000d061e11984bd097612fc5ef868f000e1b2436381870c2214bc97785d3900a15363ef8e46830f061c2fe848e88b7116c25d8233097e1534536847310b51536119845b10b612f425d84bf17be001c08d85d317d231ec67d8bfb0a99174e34f84bf08b612ec1198007023612f45ef85d30c5e17ec2fe85e3182e16d491a8be50b16067c66545d3800e12fc25d852f0a52148c3ee8be50ba6376c6658cfb033e38e42178e468ba7174c2e78d7c8bc712e42fd85fd275a305c0cf8bfa8a9b12fc25d8987131212f45ef84b90d1e50c4a158701171219941718ca488b708cc25e84bf08da33345f042338466116c23084bd0976119c5f8445b89761b540d981ab097a1b7c003823308c20ddc1f58469000e1b7c25e81ab03661b5425d8a710a9a193c3688c6287d718342978523072a11a4039875d14e10dbe29485230bc508ce230823307d6) (q (ReplayFast.packedGroup 6 0xd741ef474d86ba25d44cc944913490f7e0cd83de8e070c9c381447986b20d741af903721be43c4876847912f11c0e278802109fe004c05c85a1184d1b4e85790f1055a401a269c35d06be533a1f0c5ab1b1d0f7e2cd884c87af31044a2887d06ba0d7c1fd83d712621a5c4a68399181e1f241ae8f4287b34cec4ad43d787ae0f644a893cd0e990f5e1ec895110fa1d3499d895b0d0a125c3938c41128a0fec05f84b1129a251c1cc8d1d0ffe1fe43e987d9109e0f8436993b507ad0f6643e8c41128a0fec28184f106b20d6c1ae835f03c21fa424b8703129a1a5c49883d91066256c384868509a6202c41c891d07be2e044ab89470c4e185435183b9227d2e063a685690e9a31044a287e9092e21f41fd81e11066256c38484d3101620e41af835d0e06253434b8b81126124763f4849710fa31044a283fb03c220cc4ad870909a6202c41c880906be0d74381894d0d2e24c43a684c128be24744ab856917031c84354858925a924761ad835f0c6e18d448e8c63129120ce1af87030f9f31ec4a643d98fd2125c43e81e1188225141fd80bf07b21b4c1f087d527090f6643e8c41128a0fec3f48497017e07843e7883307b21624381894d0e9a134c40487d507c21b745c0895b0e36479a5c0c35f06ba125ca4089470dca4b542a985690caa255a419cc41128a21f405f83fb03c21fa424b87cf0e0625341ac835d06be02b459b948112b6251c340870909a6202c41c83d70b123d221ebc35d06be0f5c35187d1886a45a2381c7e9092e21f40f08c41128a0fec05f83990e0616243e787c907b11f3e3e787d30faa203ca7b83e08e0731044a283990fd2125c43e81e107f61d3438184d31012202c3fc87d11a3a23d45c08931064a256a381c7030e1e4b542b489568fd321f40108013017231044a2835d1862253424d83991e8e1f2605888f48e9b255443e874d050e23d23a6cc47188225144aa85ab10fa10041ac835d189a1d343e488330bb6162c4ad90c9096a1fa23e4c401017e1f6c99a839918a11d3620080bf0e9a1f2407081d908de2282628c94d096312c461847c9880202fc1dd83d3266a1f249c4474d8b561d343a887d510664cd41dc85da989b1c342368956988f21f4620894512aa10041ac835d12a21c4c8d58589242d31062e08c40988724c43418697129931061ad835d01a60fd261fc569072930ee2da83ec9863060c9f04c2f8956127c4cc4c2d90fa23d413c890a984f0d641ae884c984b4ebc9b5939098270d6c1af812902562482607c021002602e2490c92118c625da604d41323f5301617b864105b206ec90a46058c0a1092601c74127bd2f365e689ce98030794a0f4bfb83de1ca417a921097f31afc359870097e307c490a49c78e52271a5f6c60108552fae38d8cc697d30bd416a4be79e1222da5f2d1d103452f8e8a98fd5086e460a5f0cb071e912f7e2c18319048d2f6625484a515d114967b6852497ab237c45e827f11912f4e17682e3154d2f462ba85770e012f165e285a2979f04a4175942e979b0a0c5654bc981363b1a5e3c51f295d2f166b880f314d92bae2db8aea9493187c5244bc38dce48425e0d2670a1215ec8df4bbf85062b3a5ded3a503ce075407780b5235d2ed62ba857b26492d4e4f28dfb16a52e5e9ef812d172d2eb6808834b0e012eae56c83ff15f12ea61d38f48974b0ee48924b97820209ba439c2ed10e52e364d68a2f051228e25c5c5fd0855145e7688517206614348184b898c4618942844b35a03e095c89845d5966a4a242ea909c970f4f7c080468d8d1a3d7c3468f510d1a0f1479e4b8380822e0a5c2c64105b92e0e0b2812296ef1c840144b678dce0b72591c27323862c3e02f9234951f15ec5474b0d87f62b5a583c0c901860ea2582c5e701e61684575c71b0bd52a4637386f50bd52a3ea8d8241014209ca539cc21262929c63628b6094df16d45aa4a6d818e09ca535c54714c129a62bd853a94cf1c842b492e694c71c6c96a4a618266478a522c1270bc91d863258a908e7342d41558f968a4b149481a44e9a1ee3c8c129908a882707bc950402b80b614f41ab802b0a1a07f4049857109d21d843df8739082651da242c581090a0eaa520c22724e6019c8df4a218e5e50d250bc23f019a50f2505c4ed09fa18ba503c9d505122b424e3c1ef138d27f62639398890314a42ce41a987321a240bc8d1d09021ffc0d487d907c127be18391d2936f03fc091815725b51eae02094a88bbb1c343d487ab108620bc2ee865c8ebf0cbc094875e9337266c53983f914c5266e1fb94f892f702fc932491589360e64240c4d3276212023f4c3b90fd122a613c80bd01c1216e157900c90a7167c87b483f9c46497241ec7071759204e39491a08efb08fc120801d0ef9201628882109003031c6f791bf03aa16fc8f147e189d613dc31740f7847e028407b47df850216b43898ce3081253a23eec71319c610246a447899d763c3a3bec4f509fa0a8409d4755a1a63c8c1e390e88e6f0c1c16d4723881e511236fc359091e3d2236dc3cb07923cfa368c6d1260240e2368c3b5078e40a2346c68d078e0f4c8c5468da2be0f348a746198dea414416d46118af20eaa2fdc1db1151178e62f8c508ba7140427985a08a9b15347958f2f075e3cb22a6c54d222a0ed4889454d878e318220ec3c50839107e20f8a448a4b) (ReplayFast.packedGroup 6 0x1b642d5899d132a078c1fb8179122911de3e4832d07be25844b4896d12ca12ec3f8840309321a2447a84cd0c6e2034408881b108616b448683d705d253042e586fe87bf0d744c083df134212942678477134e100c7b7880910161fe441c85f5127a20f423c45f588ee0f7c1ae835f0d2e0c9425b894688f326ac59b89971a3a18c44b84477899e0f7c4d08981094a0d6c1ae835f192e25c41fb8477132e1a5c63d893d13561c248e2880b10721aa41af8477132e31ec4d5850309e213fc27c85910be911de1ef89a106b6133c64b897107ee079c4c084a508ee11e425b832707b24af440487d51a3e246c0638aeb072603c223cc35b099e325c4b883df08f22682267c88f09fe13c428184f90bea0f7c4d08405130212940f084cf101e1d3c05888a9123631041eb897105064eba5b8c0f3106127fe1ae835f092a520c24649f187824eba4c6d1bd0ee9256e1ac835f229611048c149579faa10d47de495586b20d6c7e384351f7125261ad835d06be3f247e683dd1f890f7e4a486fb12e2260428184f106ba0d7c4aa945707be11844c684b12676265c3138399081e45a48ba83c7129b11047a2819d1f910f7e4a486fb12e2260428184f106b20d6c1ae894d132e0f7c31389ab0c3e49d24a6c9490df625c44c0835906ba0d7c1cc894d228525564a486fb12e2223c1fd835d06be25548b483990962265a4aac949130211844c6840f1846265a4a4c949267626aa4a8c4351ea925362078461131925264d389810a0613c41ac835b06ba0d7c34f858b0c4e123c4a48b2912e20fe48c79151086a46024a4c50309e21a7c3138981091e269c2c586df1292223c20384b1033a473a4a4d33b128f140c2788627134e26041ac835f1356123c255858b2322456c21a9196905b0d6c1ae882c928b0bcc4f848e58e3e4682435c8e510d5247e785891e926341ec7fd825121891f760f087dc923f41ec7fd824f1e290aee0ee82ba92171c241a291ff0ca121de1ad835f0c6a18dc43b4909897e12f44c248f586b60d7c48f8c6312c51f661ad835f0fb1239631888a291970d6c1af890918c62442450c98518c6249244ccb71101521f619383d89067089c139482d81920fd23ffc5ab0b5a25a462089168ffb0a2414083d707b2226c272891a8b331bec2cc47d781760fba0e4c1c90e011f3e16f8291042a0afc46187c58c820b5a3e1c5ad0e4709ec42e470389361f5a1ecc70307b218c61ad835d16510f66318895b06be1f3c1ec87c5128a2544318895b07ae242c24d87d70e451c0e38183d912a11c0e318895b06be1f3c1eb890b0e06255443e863112b61cfc391c32512611c0e39187028ef70d741af87c28e4721f41ec89510e4607843bd849707ae242c3fe8c1d12991ff6318895b0fd30d7c63d43d98c620f623bdcc0f07ae0d641ae8c2d27151c8e20483ff12aa1c0e37d89448c6318c42c888f48c6318c44aa87230e061bec3e247038e061c8c8e289508e071c8c4a884a90e121c0c97e46318e4625443f484970ef618c41eb890b0b5a23d413d8ff68fd3171439189510d3e0f5c4858c31129a127424788f504f643ba318c35b06ba0ff4318477b87ae242c2d685c510fa468c0f084091b191c8e39184b1129a1a7c3bd8955091e162c3f489550e0e0f5c485835906b60d747a48b29015a21f48d191988fd3123c4aa835d13fe25123bdc9470962253434f850309e20d741af86fb128a0e64230846d1292255c313840f0c2a45d2391c4b1129a069425189470ef61bec4a2839926621ff4237846108da1fcc45089490e46255a3bdc9470962253434f835b06ba0d7c4aa848f0b1627fc4a2840b1652252443e840f080e4602381c35d06be1a1462146fb86b60d7461d463196522512283c5b7285111e61ae944887bf12bc26943d798820f5c1ef8945004213fc1ae835f11ea11e44ad85070b6e4c7ca14824512a21f1434b859109521c24a28894c8a0f0f5c1ef88f508f2256c4aa858d1882251427884ff0b360d741af88cb0a0e1a5c4a6839921b9141e47a88cb12b6255438385ab12620fe4318924b105a253441c8c31092e1fa223cc4f109fe11e42ce83d7004213fc283447987ae008427f84790a0f4c7c192824488f331041eb83df128a0d7459b894d073223d44aa858f119643721efc0c70042511c28386fb18620c9c28184f1004213fc5f886290642091498f932507be03cc9fd84788df71c0c063802109fe511c37d877b26491bee0f386f50dd21bec37891a10596064c8cd4703818e008427c9447250e06848f943d787ae1c0c3ff84f10026008427f859d017220ca422c0b90dbf0d7436f47ff857a13fc190850727b91c0e1eb870309e2008427f80130ffe0c9c42281a1064209148d988e5113123be1668226913323bc17a8898908b07a427884ff1a1a166c27880132366140c012802109fe0684190824505423c2447789a511311ffe193886f0ffe211447448e58b423c22422c8c30e0a07641ad835f18c6235c5be88d28fff23a443784971882239446688bb11860bdc0f48d0d0642211447088c708021c1c2d587ff0fd126960f782f502662f0c16c491d85ea04cc33648779252318c4c4483386b20d747a447ffa49218c23f4c58d0d511f6643b8c6311051f4e24c8c3111091c0e38183d68f931f244d08713134d1f26386870f13390f7e27884ff06b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac1ef835d06be0a8c49d8697132a0dac3e4899d08ca42a424f835906b60d741af840b12da0fdc1cc9141099a4ad423c447f864a12da23cc35b06be318c496863708d222cc09482eb2a221962232c3df01fa0a8c015893b06be0d7434b8995093e0dac23c835908ca45548a1914b22b212dc36283b322ad11961ef80fd054600ac49d84790a0613c4316846488f3185419289a888cb0d741af9175075e460a1b5c35f06ba00ac151893b0d2e03f41ef850309e20d641b590a92676189c4d4848f0c2a46548c183c522b10dae151836b08ca25b21b5c2a306be0d74015893b0d2e26541cc836b01fa0a8c1af835d005624ec34b8995093e0f7c28184f106b245cc8a184b522d2189c4d4848f078a18548bd446586b60d741af840a86d7118485443658776454a1b1c35906be05ea1a7d1271e610cae8ad9177075e461a184c2ef10b10ba6252849f13250a8e114848f0a0613c431380fd07be0d641ae88e90c2a162c8bd9163075e463a114c3250056231a07ec0fd130600ac192893481fb00ac49a80fd03530c841ec40fd87be00ac49a82a303521c1407e822905d21bec4b0830911020fec05f939f11f10c2619586fb12c20d7c1ae869712f2128c34184bd0a0e243c2d78817109e4fe2174c69f0bb50a8e01589350d3e0d7c1ae8697096e08a628184f10d3e189c1af835d005624d434b897909464fec11440fd8b2223e2015c3df065a11e438280fd03520a8c2588979094600ac2c4858b12fe1c9c37d896113d216bc8f3890e805711e407e82a3096225e425184bd03520f7c382868500560cb4010801327f61a8c42b884f0f46205c68e85a512c21bec4168844854700ac28184f10c4e11e41ef870501fa4fec4be84a906b208a415182e91f36458a174c35906ba16240d0836285471a141ae82470546068495542a386ba3e6c8bd424789520ebc1dc8899238908a627884ff06b20d742fa40fd88f2140c278802b0c4e0c241ef80250036008427f834f06b213e41ad835d06be185425584cf05460ba41b583d7048e08a41b280fc86d711fc43b870508fe3e743ae892886cb00ac23c83df0c2a140c278862706b20d740d08f9b06c736bc955914907823d02174c3df005611e426784b10612009428182a30956185427886270036008427f834f06b213e41ad835d06be0dac17483d7048e08a423280fda2f2464c8ae91672212429c83a85f701fa0d8c1b285410ae63a02232c4f109fe0d641ae81a10b423d221b5c4ab0c2a1c14342835906b60d741af86350c6e172c49181790b3249d420588f485d312ac30a870506763e7442a88431c660ba444e892508ca0dac49144cf899e12c4267835b06be318c23c84ab07be1854382802b004a27fc23a8133123a0f6423f8f9d13122154421942d05be19b2267c2bd08f212ac1ef86150e0a1a1428184f10056189c1ac835d099e18d42e581790b3245241cc88f522a61bec1d9848f22c516661ae859926621fe44279171078a1a8a2ccc4f109fe0e641dc83af11ea16648c744cf88f212ac1ef86150a0613c4015862709fe0d641ae84cf0beb45e48ae83b90b42465a267c35b06be318c23c83df0a0613c40158627096e133c2edc1a10dbd133e48484ab0e0a1a1419686fb099e25944c285db102e16bc48983d70a0e2dec44245db8c2a1c1435344cf89561854382836b12c634743fc884f1f390dae255868506b20d741af840f06d645648ba87f90772213c351447f8d0a078c62e4479805623a21fac497186230ba1a2c461131d00ae3f4802a83530f7c1ad835f07e905ee79c89511e9900ae99d83df005605ec4bc899311fa1c3c25281a9110a10140f0847909aa244c40a83d70f5e0d120d4c309004213fc122835b192e0c9c98f896507b2244c1fb8277263905ee015817b035221f223cc40503c22dcc058880f0e9e22a20d4c49b257a20243fc8d1d0df60f7c4b087f111ea0ba48ec417b805621f41ef871112fa127c184850309e2008427f84f90df625a468e81a9100616bc3d7891702f609141a2931f111111de207951887eb18d431b892084c716ac2d688f51882232a015c4cf07be0d6c1af847908ee3104015897f133a265448c888d0fe212ec0bc80bd080a07844c58b7318c62054496875f08d222ca015c47908ee31043e4832d07be00ac25e868904c621dc4be89170ffe2224371881d093e02f414084070e9e20bc3fd85db269e11fc1e0898901c211a40ec88ae84c705e434484bd18821f2419683df06b60d7424d8403099a20544088263103616942d683f5121e21d405d87f103c2232c488875f08d2226a131c6350c6e232c39f87d880570cb41ef835906b60d741af89791326244c2e58885094a12ec20184cd017a0a043ef85ad03c21d2c404880f1b1a1e0c40b874f07820f4c131868701c644f4015914288f31f241ac847907ae17d42d583f9035225e44c98913110a129414081e11a6a1d2c6c680ad100d11e63e48479035225e44c98995110a12941fb84cd03c60a2469a880f1b1a1d3c4f845f5933a265448c83f70e05133e3188477099e17d42d585af123117d63e481a912f2264c4ca8913094a0c9c1ec827f2539172e1ad835f0c6a18dc45044cf87ae18c423b87c908f206a44c9899503c6133c42e88fc899f26541eb828511f906a6267849b07ee06a2267c32d07be21dc5c8897c88f3) (ReplayFast.packedGroup 6 0x80c10291f912d50d6e1ad88da86d7080c10291f886cb0d6c45e835f06d60d94443436b86b622f41af84090802259a1b2c3fd10fd0d8e34284a307324d3a1afc0d30b8212221aec287024d0d6e45e8203040a47e4a2d826d037a141427990990dd213cc008933b09b212e497681a11e910d667ca900b055642ca0c4c5d31e1100ae0c4802a85f70bec3154309802607b40909377289602d407542e9852e0c7a151c5c102590a16331866f0e0109e6393933b06dd098e29f85130ab5091e28f8511201106a68748f8d02eb0adc801415180764942071c0e31fbe436c1d790ce81c7436487183b7219503062b485b523ad00ae10382050d360c7a012cf1921920f4c86e4021880e0fe44da401b8a360d9a009c02b08e6225412380e30036004c1eb802103ba05d4094812b04c61c8c4654021848e004c1eb80e30036245c13d80c08027004c071801b00420a1492d81db0ffe20d2009c02b08e600ac23680250026038c00d8889050e0302012c01300361024151888106ca0ba2009c01b048e00941fe8013115d0096123835b06ba2ca44b482a305d2258424b849918622592009c01b004200ac012801306b60ff4091897d023606a44a483dd1f5219d44aa40e38056009400982a304f2125c236847302460c24071898912ee0ba408d836a81c70c24009802b04f2038c2398025024611b41af835d0d2e00841ac835b02560d8c49c897d02360dac1ba87890cfa0e5403983df02a20f643ab82f70f261aac49443df8036008466c437580360084015850309e219d4338862f0d8a3ecc2e78fb486d70084015835906be3f347d6867512ad0d8e184817580560a8c13c8473092e006c174817525be3dba184c02b08e6140c27884ff09f2197a0bac01300560a8c13c8473004a048c24b802106b20d6c174942f06124eaa071c02b08da0a8c010802b004a0d64009835b06be038c4c4899308e625f409188af0236103c4a48faf12d219f431888b081c709e424b82a3003600840158503004a13c427f835909f2004c1ad835f08e6048c1748309072a01cc0ba80e3114a229c455886b081e2524895867512b50c26010802b09e2004c338867d23665162174c01b06b60d741fe840910d60c24174888116522582184c9630c62220a174c01b0e2600840ee812b0236366a13cc2a3186200ac281802509e213fc27c801304f211b4239812306120ba44c48977114e261424c811b1f9d0c2600d840708062222174c013004a00ac239812308da00841ac835b05d225f44528979093605d489680731e490ba600d802105d2103c4c98eb311550ba61ac835f229645f421e8fcc84f300ac239835b06ba2ca41b141a9804200ac1ac835d06be3f247dd8fab086a19d47e5417580361c4c01093711aa6046c60940c180260094091802100560d641af88af12fa366408d86751f0d006e0158473003606a427c82270612238446180c1251e0ba2060c32f004200ac1ad8c972576233445f84c101820a8c13c846d11ae225446e812b0c7250bc0ee88d30eae1d6c3f7873b101a11dc0ba950f11b21dec4744365892e1f4a1a3c72105f64682184c07305d300ac1ac835b187e23820d4c1a900560c24039867d05d10c2601581a90cea09e4184928f0c620d6c1af8c630a0600941ae834705421a5c1b1c013004a048c44a88d7119a234c46c811b081e25221a3c309002609e4012802b02464a3c236863109e246cc46688dd068b0fdc4f54309805606a413c8675004a0d64009835f024639ec46941c38e2e36420d4c8e1117606a40158a670ad211b49608229038600ac390802106ba0d7c2f586f1117e234c46e849504ee4b1c24c88d885d30d641ad8394835300ac1ec872507ae4b041a3822881c70784015864f06b60d743898ce30ffa102440781a90e9e228c3eb80e28043008444a827988e600aa010c02105be00ac80982788547119c015427985da0f620d4c0bf07fe4be43284021805611b423381a9004213fc122835f118e21bc45d88d711a6237413c8c4107ae23341ba890b11b231ec4744279918e00ac2818025258222fc116827920aa1f3c150907883530bb40d4424788da00aa114c64105b503f638492f4805700ac25880fd0546091c28184f10452189c01593cd07be0d741af82e906120f1c1a2917506c63d2a1a2c35d06be10d44a6430986b20d741af9143229218544cc840f06890ba611480fd0546091c28184f10c4e1bec1ef84ff06b20ebc1d983090c2a16848b1402b81fa08a41fa850309e2189c15182470df600ac1ef835906ba0d7c1b28697096e1d341748615075e45721b2c93907ee24ca1b1c437033a3f2a174c35906ba0d7c8a29173086a45e2123c24701fa140c27883630c5a0ba21b1c35906ba0d7c3e8914085d30d748b84247848e12c412382a30df603f41ef850309e20ba431383090c2a0d8c9e6835906be06745f1436386b20d941b1430993320e644ba42e9848e12d49e682a2848f03f4123849705d2134c1fa424786121fa41ef802b06be0d74184869712721c3c07e850309e20d6431389ff12821a0430a824722a50c2615186fb00560dac184893312ca11fc1ef870f01fa140c27883590816189c4ba86150d06091c8ae440b80560c944994309873203f41ef850309e20c2431384b7133218548c443098b960c2443e436b93260e644b442a381fa)) (q (ReplayFast.packedGroup 6 0xac43684050f39030618782dc803f007c060818886cb0f54868430b880a0dba140c2b71f3108c6683802f0ed21dbc3b591b50e8e1ccc3b282bd061507de0958bdc831321b414088e303ee06241b5846f1192236c1f28d3683130dac0c4835b017a22dc0fb8365125616b4386846f124e07841cc41f783120dac45b802b072e0a041ad82070046006410081f7040a004404684db091e1e1446f8867201a3fac80486130c3608c42aa873d0ec90dae26a835a83130d6c26a836b057a0a0401593fd0f0e02c4193832103111e76103820107b342b487482ad20050dae0158281057a0f641b54787840e0804238cef11e260ab4791436b85fe29641b5428185020f641038787257e1e7423883e48f3b0d6c05e88c911be077c3ce85ad1a4e3694a2e8253116d0e5e103820104060e5a3cec2e111811e1e14083d900560064008808d091e081c011820100221e148068ff9055e3d9c0cd819f1de2401c1ea900b09e614042ce47858f0a048c39c4785855a0adc7c2819b1e26036c856448f840e08042474281864e1394015835b11be239c14088930046004446881230c3e046c7cb436b840e08041aed0c71ff60ab4855402b86b600ac1b5835d09ab0a0446f435d86b6222c13d887080571e141ae8729003e16d42f585b50ad200aa1aec01f0f0a135443688c90f0e239c385835b017a0d723c3c6c70d7a471a3c2c4d506b6080410287850d8e1e1c46f886d11921c5469780ad17cd1e1e193878589aa0d6c46f886d11ce16b445b882b0b1a2314985832111911a6e2c58da489ab141427984d508da18b226ac36b07cb237c436840911b50dae00f85b500561c841f2402b8a0a13cc92a8b990c51007e015886d003e0daa247ce8d27ee3a7a1cbd0570d363f9200fc501003e0ea4282820700460804279801108de0fec23692ed072e048c316896f0a4a18741d7820704023f2c88182ab207d0e5e1fd895e86d70fec20289668617156c692807c834b3e5c7c282ad1ecd00ae015835b0c620e5c1908327034a2244483893f12e6268c11680b1184906961cb83210c6200ac1ad8331040e07dc10181a5091e259c43488ff126e16bc11693910f0a1e741858293124e1d841b2836b130e22b404a899e891f0c8446281e10d0a123c9a188f6891f0d6c2478787272208b445b448f8e122db20d2c35b10fe221c43888790e121a1411693910f0e1e14408879d26ea069426a43978c6200ac1ad848f0f4e34dc4d18967064a24dc47f822d23da4e441cb8785166e1e749a889908f4f0d6c4a18959064a24bc479822d23da4e441cb8785166e1e749a8894a891f236c464836f89524c720c4c90706de23b2015c201040a4ff4015933b031100ae280801f075220f443888f711e600ac99d890680570d6c13e870b1a5e4b443d687a70fb620e468f939511f60f041df802b091e23c241ed3fd09e6004419385d325da3d2241ac5230c5d20be0368bfe905b0a0c69f481d8fae068a054c0a90b0a090a40dc0d1004d203e18f81d504ca4b8a403c40113d9200e04f804b017214ac2bc85a1265a16721b9d4a106e51a5e90c86968fff1a0c24e8817101203f23fec6f50dd219fa184c11f06111fee027946e8ff3152499544d18c6a1264207943709a10c36177830c8027004c5bb47f180262f023f7c01317791fa60098b888fbf004c9f147ab80261eaa0d9c01303650dc600983708583004c1604029802600a23ecc01326291f5e00993a48fab004c90047d380264e5a31dc0130c751f4600993228f9f004c9b047c9802650c23d1c013242502ae00980aa8c17004c30547938026301a3c1c01328951dee00993768ebf004c933475d80264f223abc01325911d4e00992b68e9f004c8e0474d802621823a5c01324791cfe00988648e77004c8f847358026487a391c013235d1c5e00991ac8273004c09c40278026009a284c0130a111c0e38182491e191c0e7f8824b1df91a8e35191a88dff004c19c8c211ba51bee76e82b71e211b8e7798f028dbf004c0438a7301dd1aae1338e3a8d4f095412b8f3e8d47095412b8f628d370ab4830468990b63fe2343c30514aa247a336c6f10bd507260e381c88cbf081c1018b84891f1c2c3544343920a123a174c1dd068506160c282e88cb300f4a2146518e52479a209c2f508250fae0f183ea8c6f077c9c346319a5a0d6a313cc5906b517de04e9010800f001c65a45f5800e35ba2edc0071b89172e0038c328b4b001c7124599800e387a2b9c0071b2515060038dac8a0f001c6a54503800e33f227fc00718e913e60038e2889e3001c70144d3800e386a267c0071c5913360038de8896b004c12f835b258512c63849532894b00f46af449b86c23b0224ace9d0295123e2bf8a2489130bcc5604343894a0d0a23fc2f1148d11e62fe8d5a865f0cbc6ab407181a201c223bd2d7156911969828a748817068407143f59dd6400a1efc17927a10f661ad83d904fa0a044a943d990f60d6a1ebc207040604a409588c10ec223521ccc4070162163c3a943759bba253c0ee889e86d7081c101836a86df240c0d688f086d70bdc3e24365840e080c5f4435f8e1213521aed379116d0d6e45e835b06ba1de41b2835f07fe0dac445435d917a0d743bc886c86bb22f41038203040a516c8fc826d0dea1bc40e28735063e237c46288c105260d74856435f86be) (q (ReplayFast.packedGroup 6 0x62c15882a51f3d062e7d682ab21f1057e0a9815f108a062c11a48698a425232433cf1721960ed48644865a42e218670790dd075e434242fc1bd26d1217619b81330211216e0f38354909f07b40638108908b006404d877a907b01ac03381088b73071491391a70b720fca2f8c5f1003d20be01f808b1b61209e28d92d8901f0074091418799f617f40c348039006203c7ec843b1f7d203e21784311f85200e6d48fdc9003034c92147f98d6a16823f7c333059a0b2c33087d1814a04223d3c3a9074e1604248479d95aa127456e40018002203a187c001061d1d9e000882e872f00041cb475d80021fe2142c00105091d3e00093fe8dff000437f474b80022f22380c00117c91bae0008bd08d3300045f6466980023002333c00117f119860008bac8c6300043f74621800226da300c0010ccd173600094b481ef000407b459380022002119c0010465118e00084628ae300046f3456f80024fba2b6c0011405155600087d08a4f00049fa409b8002026a28ec0010c01138e00093ac899300048cf44c780024722262c001285504c60008130898700045fe440d800230a21dec0011a510e76000939287370004a0b43558002507a086c00102190cbe000875c846b0004935422f8002466a108c0010e9d07e6000928283ab000442f41d3800219a20e0c0010e9505de0008660828b00048e6411780021a6207fc00101fd04560008700821300040ea40b3813e200ca65408f80c64cfa032c40915ad0176277856a80af0ffc561403b80a24b2a004c4f70c59000600493390012083c000800909d6486c00591ba8003002490280090002149c01d83948003002401d83bd000206848d9800d098a13245d4403ba55200261de8001033e1e9c03285cd022a002468d8c93007619f450685550c9e10e41de800103a60704264805719de06841c794fb18aa305467f80eb022e33e202bc4390ae20ef400084c3098a34ac3db88291c8a188201dc7a70b9a002464980fb1a3610e42b8811506ae051426284c901660e4c1c7839b141a33bc67f8cd700ae155401d8d2b03f601743d9872d0ece1cbc047856d1ad60eb467c40b38012324c3d385cd1a3610e408a8c1500b600b467084e301661d0c3a4872f0f76006c677838d29f6283467f8d9d19f102ce03c80df19fd02be0bb832e80131e9c2e68009056e0d541c68593086a14741c981150dd6016c2069367193d00263d383bd00020024a7d8e190342323408a85cd03a60704264838f0dd610340758e5880131e9c66980390b9a03ec0fc811506ae02cc1de80010b264a8c28f800907261bac02d83670f661cb45e38211015e068464640098f4e164c506811519a602cc9518d2b0f661eec3a487b50e6608d462491b50e5e00e42e680fb03f20d5c0a28bc7073610340048d6b00ba04241ce822f0e5908d639781150a3e1e9c6698039297e103208ac0b30f4e131c26481150f3a4b141c38389001228341aa86eb00ae155415b80390702164c951884b1a22361208ac7a70b9a0d5c68d857119e604546498387071210e407d8a0d182a1554318802d046a1ecc425838119dd08d60fd872d011e015c0fd91b50ece1cb45db856f046a097c68a940f19b51e763d38caf056e3802375c7a718920adc60845938f4e378c15b8caa881b32dc3d38e2f056e33fa1cdc39b00c9073e017805900f902ce20694e129be1732032c0650f4e36e41de8001039e39bc05984c5077a000426184b6816701943d38db9077a00042c98ce9056e329c059819d18c9164e032879d1b4e0ef400086cb1b6a164c91586ea8f3b01942c987a71b721e7415b92a919d11e7697b8ca68def007412246eb87a631922c9c4ed077a00042c9852d0a66068403284c509920e948d2459380ca1e9c6dc83bd0002073e67482b7033e329a08bc0db1cf901962c98e6f00c903e6005822480cb164c5068cb3104e0ad40e780f9022e4aa46f18d2b0f761d2490282df0f3a019462441cf8f4e1bdc16f86eb0cfe073c10a82db0382484452c47a7877a394c00045938f4e0ef4000883d0d92494c338835503420ac41538c5519ca17fc3178d550a5e164c68a483d907a346c15a8c92907b0ac41598cd28f4f0ef40cf800080cb00b403e809100c91e766dc8cd3029231222f9c67d2929173626284c7028a53742e68cbc8ae317c42f9879d1a0915be2b7857119f253fc66d479da9de33921f2c3e517711e1e05f85ab0b1a4c220fbc1db03ed0c360f1863506191e160b4876b8cfa0c1a3b4c4a709322d423b1c76326e9019602c80648c27331c11345cd9c820adc6824145828a334c64982ad194505160a285cc89b713f4277859c89ab1b1c2cf43bd89aa0ef41d883b71b8e136c26a83bd077e0ec49e58c7689ab536426a43bd8c260ef470283cb279631ca39ec52b0b3918c602c805b00c9184e6e183c31c0916b657e861715f5155628785131a35136e26a83bd89b60f241de8e0489b7384c1d88e2a89ab1314264922909aa0f241ea8c7689ab321c1e58e2a871703241c583f2891f0bc45fa441b895e4c4a1f2c3ff08022f5a1cbc03f278d0dae0f392e4861f0ccc394860083130b7c4098a54805714cc91d4023931a51da00fc0fb086e106a00cc01f0056081c0118019040200440c4808d0c62123c436889311c61e14178900d1ff6185c183832711cd0626318846f11b6) (ReplayFast.packedGroup 6 0x47cc190832712a208e2326c09d033617dc0c5826709ca03cc0f783390642063c29d84f509fa11a432681150cc2348c42f88328c9707a490a4267831625540c5826723e605b43254955864225468dd820f001a320a492d21107c619d40a7861f0d452086079837d13620c0c32b464b8bce34cc33b895f06d1099e4a8809d113a25542fb818b0c961c9490a82f70c82119c11982671041192e1ca89550bee062c07989250396099432586e706960b6a325c339022a192c490492581e6062c19c827303d20c840c7892508ae04224b0c3490fdd256605b88aa92ab17dc0c5816d067225644aa81bd04d20df44b0872511a648424b0c8eb07c628fc10683210a76185c27e8221053a08ea4afc5d712b7037c4e848eb8e3e23aa4aac955013a511c0c5494b92960e524acc955013a062c063944692ab062c19c8265032e0c840c7853b021213d48f14951a43a062e0c5816d0bcd062e6b880c703162544045935c92a335c40c5809d119b097c1ad818f016e2332482c355021249c40c9884c8317062c7ed8d70831735c40f380c702da097c1ad8339013a063c05b81090e4625441c4941b120a11b4273818b04e6017c10782fd115b2e3c59a418b92a20e2404e941b1ae2079c0c78339046a02dc482846d09ce097c1ad80c702121c8c09c8877033605b445682fd03162cd49d48eee920b35c40f38339018e063c084809d04be0d6c05b8951046a0e24a0d81010e4604e443b819b034205b45e2830514aa22b41c78e1d04ae24124a9c58f1b2d241681289051f6925466de8d709297119c5aa49418e32131245ed1bb041e002c45e416d867215ec0b686c10d6a252c191951b002a00744a084db1da63ba402f8115151e24fc45d8c05134a192c1a68474929705b45758d71018e252c534924092970c940b6c16d0b3e25262db937c8eb326b41438a38847726c418188f1204e43f40cd92e082db2374194823b0b3e331c4a583110eb211bc46e8329062208ec2cf8cc712961d640f28bcd12a21b9c3908d2312920ca411d825f06b61dec46e859f198e252c2bd85a10a5a0bfc52c822727be2c8c3f5885f02da23f24a8d2e70b3d253e234864c8eb324f42cf85b726ca16245e692e70e421d644f7894d0506272c18689d2929b2b3ca518a2e9297097c1ad8339018e079c95d8109107a089c39180b70d59252642e813304ca0b724a3c5b704be0d6c19c87210c7604523acca55128627145178acf154e1d645b580df179d250e14189ad13a629444e0405780ae27124a0c25f06b60ce42db859712764f72493c93d179a1fac4938283135a53544e94927938a2adc4938ac2927f07e4113493d95a20a0c4ea493b822a07e448782269273407c80d83dd203910f621e8441214d240e481902f087e40d2481c43d0882413a126c24d087e10f48b18257206909361268903232d24de21e8802926b200c22092a6926706f40e294f2884702e40d18475084612da497c0dd01be398c1248e64925b15dc34ac6950a1122a600588a892574a1c95d464793fa191c284492983ba2922493c1e1284d05ee73d80df01b205ea492c39512334f6496248ef83ba26ca12ad02d1006095448c88ef1e81248e99286e923411fa63f487fc8047194c011492186721d74918491d94020ff4507491b809236c248cc43708823d6248bc51d122b043493d4913922610f421f911c922744642209138922310ec7d8490f8c92191428442398c5608e43514147965e051a486d01111a524262c08114920f448412b901a8d4f1a9c6fe4905855643ea12ccb1f1db609647bc4903888210fc8ad48fd9e5e095480f470183ca1c0247cca8f04dd23d62bd850891e74f942a64141803a0502478cf3504aa409a477c43f1e7523b680f8249211d23a6813824921251bee12482550df504f606e80df0279239e08a831f073a193211cc8e70472284c1438bda91cf187c30e8a27050e2fda11cca15050e08e2133c339072a22c4962826727b20c6408a48e1867246fc2e688dd862e0294a8d48d9862e042246bc6b50d820452469c66b0cf60452466c3390e2e213a465c1bf03a203c2463c5a10d161422462c63b0cfd230e0ab81630211115e22b8394917f04047a440a7814e532a45ec4eb044d22ee2a788ee91671c6c2f2805f01e61d4c31187fc91630e54233846485a3085402a839d05a21bac28448afa12e426c1db90a6915b0124063821500aa48ac27584ed00be30849928245115601ac1aa48ab844e1f5c39181089153005c3ec48a78dde1b9433f48a5809616dc6108dbd0171228e1c3941a8b0b21d47b943ad813a1614938869707591bfe01f8063011a079437f48a18282042214ac5290529227e29585a0913b012c05c489b976a50e4992489989d613d427b8013160922560f880ee9123016429f94b88b87170c3c9488f8a423b4a0b6c03f1b61056e0ad816d0211223654a8ac29117026c05c48898a521682443ceff0ca63c0a39cc7d702111a2639c8688910b41c4873488385620ad480648818562400a43fc3691d22439a43ec6b5081921ee3608e22891b0dc424648798dce1bd42f44877820e050243ac2b1056a411a438c6f309251ce615b8738849b095c1268ff290df2ab486b486da00e421412890ee90d7195ca2090c487eb28d41fa4703a6b202b43819003049e420a245c48b039121161b884928317)))) (q (q (ReplayFast.packedGroup 6 0x48142498f0901520da4258cb2909cd124e03580e503e20ccc13d838900ce02d419081a1004e08fc1de810d07e612543788c1684ab01ac0338ff504aa225409292051e120da469986cf0bae13b427e862915fe4c9c351425581e601ac0338ff5024a0e240a59205016a0c840d0823f07790496035808701164ef409284b10d821b2c36386b50992165c2ca84670bd64bb43fe84930d5a0c9c03580670bd641442d986f50c4e4c6c17e802905ba225c14c8b8304a9124e37e8389192e039c0729219031e04242498deb064e189c17e82c70c1513262588067064e3fd2258c1250b3e06c639081b0824b03cc09286c1064e12c213dc35b04f6237a258c0670bd63fd2092c4c9024a204c2cf412581e601ac9de80870116019c7fa86272a8e55349b283e30bd62abc37681250d5a0ca40f3835501861e0ca0781850d0d0496033941100d6039407383891fea325c446828f0b1201cc663836b031e0424092894515260fdc258953d0ca631ba264c0f309924df42cf44c980d6022c183406b80d6179c4748067099224be19389be924b1c0c4978a1891d7270417189ac91d301ac03384c9082626fa0a0c015028122c6084889b859e0452417c5a109fa253c37547f9831e026c3a5800b01711f663b3837e86330c64120466d8a3a49ea264c06b0bce03b403584c9064e104a264c06b03ce4d4c0c788cb1486130c07880b700ce504494c86270f06132438d85970b2a17ac5828613a796252a264c3e300ce06c4194828f0e420c7c0c2954705fe332452c861711d111360c28328836306c42f544138e524df40d8d40703610f8e372866c80d7019c6d980ed00ce36cc106806b03e20ccc0338a430372026c4ae8321064e0f8a14bc2970f050f8e0d0823f0b3e0ef69eb84e707e9035600e80d48473063c41e421f83f21322108c6cb126505b622682571d1501ae7fa806780ce05b403585b723f2087c11c937d042108e638d83970d6a075210fc5e700d5084603585b726ca05b498f8bcd260e032c0e58067277a084410f832923ae0ef404487d9030a05c411c43bd8b1224f4183891f13760a0c4a6421f80ce05b403591f9198e4a1a108c16d00d64c1c0658067263e3682035c06b064e05b4033806b0422087c0798b0f09ca4814a9a803f011a018c96e421f82da019c035859f240a46fc06582111b4254d2108d3251bde07c407985bf242a4a1a035c06702da097c1ad83391ae2031c6f78083010e18c4138406780d62524035832700cd05eea9a819b028d019e035806702da167c0bd89a509ca104c0798103237e12d402680472a6905ee03580670c9605b407993250b3e0f8c033826f043e28fc3ac8211041a4aa410791bb009a14c4178816d072a11942288461029e51ac0bd8d3b143d0846079816d264a167ca9a819b077901ae03585b723ae01ac2f3806b00ce08441cbc5b704be0d6c19c837d8b2a1c6c2cb86b50477243c08a421180d616dc9b2816d263e2f34108933902da4c143f5870284731bbc18a82d8842305b4035931f0b6e4d9498281a12532066c3158bcd0fd62f643f6406b82da35c4992805f00d6083ca9a919d02da35c499285bf116203ca035c16d113635c2033c16d00d6084427280f304de46fc03382390e520df411d8396847301ac0b6821109ca03cc8df826f00ce089c275820f09ee072c0f78239067228fc1339535033605cc1a5814f0c5a1874190874f1ce628d45bf895a84cf1fe438f823b8d6a22ca108c06b08e601ac0b682390a6a4c1c8fc8067044e13ac107854f09ee0ce411d9535042205b403582390a6a47e498380670c2508ee035816d047214d498381cb037a066c17f817284730ce406381ed04724d72035c16d00d608ec3928267105e54d447585b723f24c1c45980670d6a184a475c16d105e54d419387f891670ce413791bf00ce24fa417c20f237613ac02f800b044e09ba3fcce23161e4fca2c9c067044d099e0b6806b04ce16dc1be91f9260e019c193861284cf05b40358267033608343ac83270b3e0ef60a3811b029d08ee0b6806b01e609bc8df81bd00ce23ac11384eb072e388c11d820f2a690e5e309837c84770e5c0b680f304de46fc033822709d648ac27b806b037a23ac1338a3f07c618a414e861704750e5e190806a84cf0ce40f891f30473063c2c9406b82da01ac29a91f9260e019c11384eb09ea08e439089470ff24b5211cc16d00d614d48fc930700ce089c2a784f709d60c1411c832902da47e412f835b067222cc108c6b5042108e652a830502da01ac29a91f9260e019c11384eb0472083c48f423980d614d42db816d23f24c1c03382270a9e0ef449e8a55060a13dc275936524562f34314894311d2185c567406b82da0ce40638def04e201ac261818f1ae5062e17e867e82db099c0c5839709ca03cc0b6837d01164814193882f04710e5e133818b02da0e5c32580f311522084079837d147e0234006803f00860c84193824507c6088430b86a2904303cc454825f06b60ce406380870c610e5e133818b03d20c841cb8327240a05b44a888210e4a4b5449248a9802a22a24a8c18b04ce07a41909247072f097c1ad8339013a063c29d8397046a13d42bf80c712b209ca326d027201e0abc7b542678316097c1ad826709ca07bc079864d082604cc419d4050aa919360c5816d04ce1394079837d0c9a) (ReplayFast.packedGroup 6 0xc8417d853b0c150d2e268817314d609ca126c1cb0bda09ca000c16d049a000219ec6172a4d0006285816d00be019c4df83390b6e00042af80572a6a18041de901114c209940f287d080af16dc19c819b0cfa0e2c26886e3260d000602f89bf0b6e0ce4285816d00ce015c0ae816f000254d41c685650bd21c6c19e826512090cf602f850b2a6a26fc00c833c8003015c0b6816f02ba017c4df85b70672019c2b0834b047239dc000434b80be26fc2db80670bd21c6c0b6856500ae057400c91f9067b0bfc1a58328800348342f4871b0652063c00040578cc2017c4df85b70a1605b403385530cba195c1c9846f070e11a433b8bcd0bd20da4a0d871b01be015c49e89cb13920cf431a84a70ca9029605292928cc3017c5df89d28cbb16dc00c819b09a2470c2a386ff0ca3298494044d18726217a12cc3390cc2003400a801d27861f7a0bdc677070e0da4a0d80df14b905b6268816d00be019c2858651071a1a9c32e817b27ae053c0cf8e5504b21104351417b82da142c02f8067072619dc328836901be05ec1c3941b14b919760b6850b00be019c1c986770ca20da406f817b070e506c268834d14b91946268865102f516b612293dd0a8e4fc2268c05f00ce35c42b4816d0a16017c03383930cee05ec6b885b705060e1c2f4836910021c9c06f84d08a1739bc03344d180be2f344e989c50fd653520bdc05f00ce37342b4805f1b9a2dc44df416d80ce05b433e817a86574c1c8fc80cf278505ee0b6817b04ab1c94946417b82da019c02f85691ae105b6033922d00be03cc1c9832b066616b40cd825506921344137816d02f6151c11c83871b2a19743ac856b241e0e3428589eb140a149408d80df2745197619586510b59134619585ad00ce194432e425580be03cc2d6819b0656019c1c9922d09a246fc12a81bd1a1a1d62268c0670656134432ec4dd1db116b602f80f31b9a20c4195c30700be03cc4df819b050635c40338393245a09541c3838d0bd22004393871b179a24f40d081010952164419542838b5a0a0c51745ad80be26b2268c7292111111e19c81d30bee09ba1dec33904e609bc30080cb20210e2e19c869504dd0cc6198862a869708f4188890f05b90cc635e88e8851f07a4686427b837e07340b942778a4220fc95786c1178a0ccc198405f80ce0e4c02f80ec828f0294122405f80ce017c147814706661394079827704f60d2c06382731842151c2f6838a8697019c0a3833300be0d2c14784e504ee0cc496b84dd245a397c1de4331888e20fa13bc05f051e051c17a84e506960ccc03382770a421584193882e84ef0a3c0a3824d89ca2dc20a3c28f03da017c03381471fea19f419c80f309ba2f14992853b0a8e17b42fb8317062200020a3c28f00ce15a49698067028e1484313828f00be0b7c2a995470342063c9e68aaf0ac24b5c38784691b0e4c6c13b88450c6a1974423884910221fd43d784d10f622b220a3c28f03da017c03381470672031c0c78526828f019c2b480f3173203cc313828f03da017c033922d016a06840cd80b70e2e0cc40a3838d263618ac12643319cbe51ec18884f505fe17a49728b66851f019c02f83310ef2031c19c81e7016a063c05b828f0212511c39182fc8717079c0c780b7098622aa198c05f00ce19f41988ff503e2019c91680f309ba0e2c72f9073077b06841de444790fa49721a2c08326a90cc6033856900ce0cc42ef85e1282214842c4805f245a06840cd93cd060e0c0c19983270642020446c85a11b0e1bac164838d045b0d1454e8abb0b5a08b44574345868a28c456d94a315b90f76496811705920c7a198c05f00ce0cc4418867d01e50cc602f830700be19f4033405f80be022c12bd2cf0336217a02fc06700be204c80984dd23421ba40f8833304ae031c4918273184209142a383170212478c410921c84af019c02f88132026137472f81f123421ba41c588e5107e0d349168a35033624cc4cd405f84ae4b4c12b80c70672189c033922d03ce02d40c780b702120a3c391827327be4aec5e2805f23aa11b427388ac851f151c41e88aa84af189c12b808b26960314061877b10bd09de54c8277158d095e0cd954d1fea189c033922d015a079c05a81a1031e515c55782570bc2177c29094110ad215841c59547111a532c4228331051e1ad42ca83dd128604521eecff528ae2abc313890f03120fdc476433183ba0cc436b844686631c3c0ee84bb00ce154c2448795066216bc3ff8ac884af3fd405b80b503ce55343138067245a15a42b080f306d617a41c586e7111a1f3c499818901522cd41c38939120e095c1ee494391960e44625493380ce48b41c98254925f146c28f8e9720a523a6271862c91b3148c2718628912f217c96746fb940a14949d18e728dc717dc04e89fb0c011a562fb86008c1709340a345679cbe0fd212ac16d04aa05240a343dd87ba44a208bc335022a045c34a44c9925a0614473431991b203da125c3af1e8d06c62c1831880d7500437d86e304963fb2033c06700d606c42f38dcc89271c6c2f2425584aa4244124902484ab095c2b341b180d6019c497859f0362167c079806b00ce04969be89be80d701ac09285e704aa019c7fa8087010601ac902832303e20ccc03384931e121ab407b449380d648142494255824a01ac1c480870106019c7fa825508da)) (q (ReplayFast.packedGroup 6 0x4df42f5871b15520cac29580870106331c2e9813106961cdc9a480c70c610da68748f8d055e42b21a5cc9703121a1c18281010a990cae66385a1299a2ed49a4832a866315a413b8a4b06d20cc40408d8703420d2a198c369149609dc2ef85e10a420cc404581b91486232c967884f282202dc2e98cc708d21e0c264832887170cd4084433186d2292c13b8521016a02dc0f381a102d616842e994cd0af20d14013844d06610da613b859514964cb490c86cb069700041c680e2867b42f485d83af216d0cc600083050312430485e83b121750cae39b8686863f000478b8ffd049e41f218bcf8b076a3b7a13bc2770bcd0bee00093471fc90b66a36867e8587144c01793ea81f3083c8dd84eb01f109de1c6800104ee292c87390d107860684877427784ee0e4c2b082839b7a0daa13bc38d149648b413b8283078a0582141c27714964aec05483c9078a0ecc0d0914484ef292c91683f5257602a4000886484cf4254815825122a10586000816084ab0cdc284890f073a04ea126cafd1a6e2b42124c00118b635fc12d8cdc8483090419b81b1062e22c2120c337048203dc2c1889a847328bc1778a3a845b28f41788b0282c3058486841d780023a6a0bdc39501c60dfc2288c4e82635214098416d8b2a165c39a823a82d71ad49e241618002381a0a7c001126104c60008d3d2832316a035c867078e0ebc78c4067800213a202fd07b218a094c78a40578a323b12000c06700be000429080571b6614d413b806b02620bdc8ea82668263017c02b8067000209dc12a85348197161443a82b31fa901ae0008067111e015e03383930262032c033814f17f60cac0a780670ac204c402b8001019639bc2f081ef2422139419985df02c20e74271816900d5053e09880cb0666000403385e10a42053c0b5930723f2033c45d93c30dd60e5c2d0416b829e019c2b085690606017c85080671cde04c4065833300ae00042ef85e102c2138c3229401028a185c35a952682c3017c850813100ae000400c875724aa0cf4a00414f8262032c02b80670002178402f834d242206f41c392430a162492098c00100ce032c290833302c2053c46e83490a4e0284098951a82c3053c000857b01960ccc03385df0bc2148402f80191a1a06ec0de91c30a8e14241ce8161121e0b620b0c0cb029e019c00085210af604c42d6414f8002032c0338521270204c619194cc8197000403385df0bc2148402f801902f6032c2b48561029e04c498391f9038a072c06793c3072e0b4416c86ef063e0ca20a7c5df049a0c1c17f8161106504c603380010bc205ec19c85df00be006429085610af614241ce88dd029e05ac9f8901102f6019c2b093f10ad2032c19c8057000217841c68163026229645cb854c82d7243c9ad414f80ce032c0bd80010bbe017c0a788a92559053e000857b11ba019c0bd852102d605b410a8067050615a433080010196536c089817b0672015c52a93c311fa498441e814f03ae04a43cb82c282d7019c065838d050600042f0817b0672177c02f80190a42158428484e30ad21984a6d811300ae154c47c91c3125a045c0de89fd0c66243c2448a5511e223f493089f7289e2f3426c89f50d96185449e414f80be2702065c17b0002019c2ef85e10a42017c00c80cb0ac20cc40338561019605ec19c80570002177c2f0852100be006446e857b0a120e7428e814f26720934088816b071a238402984b482d70ce4044816b096a149a0a7c06702f61584065839310be19448e140cb80ce0e340bd833900ae000403385df0bc2148402f80190ad215840a7930723f207140de81cb0196033c9e182d1072e142c1c98053096a044428e842318464eca0a7c0670ad21984141856102f60ce400085df0bc2148402f80190af614241ce84e30a160e4c1c3814f060a05b61cb94cc829f015ca8b89eb05e24984478861b0df503ce29085a080af000403385df0bc2148402f822d02da015c079814f047207bc5fd8d0d11c2033c9e1832111f108e61c381a127ae17840b683390bbe148400c824903d24c1c8fc8d0d038a072c0678845278622ec1cb83dd028a1bac11c869c82db15142a3816c80af017c00080670a4217842ef822d061e0bec0cd801900ae0cc698391f9038a134406793c3072e0f74194405780be000403385210bc2177c116830f05f6015c1c98c21033600642bd951b0a12045c32282ff032e0d2a187c1a127990bee033805f045a0ce41c385610ad200042ef85e10a420064124930703960bec37582390a110bee02f8019045a000403385210bc2177c19c85690ac209248fc9307019e4f0c1688397070e20040e286ef063e249a124c57b0bee14244fe847482db05b4119422d80be00040d080670bbe1784290941102f60ccc916822d03de139490890a102d20e341988a530c3a3e0c4818249087a425a116c19b00ce05ec00083870ad206849eb85df0bc207a4908822d061e11d46318302845b019c00085e102f6017c2ef81a127ae0ccc2b48561070e0e3429080f307da48b4a08858900321d5c9b683210ada495411642398ade11d20bdc05f137d05b62fb91f8829f0ccc0cb8d0d242a111c11c93c281e715e4515400180be019c0b6850b000236cc079839308de05ea079c067000205b402f853509ca137407981ef1b66142c0cd8393071a053c1a581a1064e) (q (ReplayFast.packedGroup 6 0x29e45148363151606144098a7d03b622dc08c855305d215842b282bb0f1a049c7fd8bf30c3a0e345e390b686d7004c5148363151606144098a7d03b604642a98b6e82330d8c0c2881300263fbc1b182e9002628a45458013030a204c53e871b0b8a035c2f581270b6a42f453f83f7150e046479343638ad206141b182e886570cac2f343638e36179c2f5832b8d8e1ff2174c01305d20614409832b0aa629f45148a8d091e2a2a1a3c2610eed0cae19585e680535424014432b8b120ba40c28813002629f45148a8d0a162a2a174c1851026004c236825994fa28a45468a8110e62a1a0fcc647022906160c281f9099206140fc85e70942062466341f985d207c41a281f10e52061410181f911764c7c2db80c725ce1fbc12c41f9842a0154972933f07c607e2174c185060e1c842b48a670bd616cc1b5418586560c9c0c242c1966e2d3a0c2c185065606242b0808b148611dc23782e905be004c45b82ff14fa2a2c54382c1057621e4093875305ba4b1c2ff84448313022c46581ed068a2aa4996871b0bce0f8c9e581888583004c2a985950a4222dc045846f25ae1e8c4658a8714fe05140f183f705822c54541432b830a004c1958a8d00260d1c54582f514f206b41908a7a865706141748013151a29f4545801308de2a1c186c30d08d22a0a174c47303090aee19b871b02da17a20dcc1130d1106160c281b90cfa495a0dcc0131452154c16f8a8d0cfa0c1c54587290c2e196c4238841102220e415d8a8728ae125c9378683199a2a120c2c2e90826061419b871b01da06e452185e70bd60cac92b418588260ba40098a8d0026079c9a98a7f116e4aec0768a430bce0f8c54880f1016e50446c382dd0f060a440c2810f14f6520454283630f3e47ea209c1e705d203c406293530bce03b418187210c2617aa174c2e90a6a495c209450b83b60fa2209c2e90bce174ca848535002617149de8a8b151a0c1ca0186170e52104c83090f5201a00a429f85130a56156428590d28a6b0b7c009872105ee17ac53e81270b6a29fc48083f70385149e2ac850ba71a1962174c303002628a453c812900e60b7c009872105d217ac2da8a7e85d3004c2368a87150250bc3ad880d05d113262a384a183da3af49a54315862a0a72244c83d0449111e2b285088763216c19443318d96542218bc4e328f907de347811482331c4417681db067e1ea442187f303ee50b4a2987992a86046430d93ea85cf29f451482e714f10a5e02a81f884ef12845a7401384ee004c296878c838f45349318f3a82f7071c43840eb8bc6312a040c6d109123bda009c01302f609dc19385d2802705ec193801302f60204075817b03e20cc413b937d01e203b40628612802709dc0bd833101d65424009852b0a524df42d883e303e24854190829d198e24ac9c080810002020c04384670fae0c5c14b94d701c50c5e00081a1033e1c0c0778b070d120c5a14bc491266e2c1c747418b8e124bfa0bdc29704ee05eca8485d301d61c8419880010bd6004c0d085b50a56062a14bc0ed066203ac14b827702f654242e981710e422a4400985290cfd0a5e14b80ec86ab2b141738aaa865f0f2c1d883c31e6d08d611a88a0852f09dc0bd8cc7066203ac39092e7269254242e98a910d5a004c294867f010e0ca417e81e706aa0a5c16e4283a796312a0bdc28302f609dc07587210662232c0dc8a430bd60cae26185b50c250a0e0bd82770d9603ac3908331000217ac1c785b50317361c071417b955203b413b859701d61ad42ca89470e42079c0bd83370c8213148288c6b0d5a03bc16e93410cbe030c081832e82f709dc07586c706621c84548818a81d70cc4195817b04ee03ac66380ed25ae07b413b93cb072a069c062931081d70c9c13b86b50e3605ec195833101d60cdc07693cb25ae0a0a075c27702f60cac07582ff1486540493e40eb81d60bfc19583310e3609dc35a817b265a0a0c0cd827a85070e540f6818903721d9a075c3310e3609dc35a817b03da0cac91080eb247203140c4c3950eba069a0bdc18906560cc4141817a85332c0c51e8ad115d22bc417985fa82f70cac0c4833702f609dca2b86cb198e0cc42308395034213220bdc18906560cc40bd828384ee14ac19b80ed152206e452188a50096130c14182dd0e6e081c39481f10052042414c8782850709dc2a5836b17d617aa0bdc189066e0cac198827700020a0c39481f126a60e541f180ed03720d143ae8d87088e05ea141c18906560cc414144e9802a0dfa141c3951522290c39b8551050506260c48729161513260f98e871ffe1f620c4c30503120cac19880010b8a035c75090c31ff6144c01782c3112242e43a0905889131b4477d444da26a44b41e38f30887b04ac4a2434b9e464034127908a86570cac072818f069610f419580e5031e0d2c19885eb0dda056a21ec6fd02b50d2e1c7832b0106039401f8277087a1bf42da8d87069611342e98630889b09dc00084478d96038a1a5c277087a0cac2da8d870dd22c2c1a5443d8656020c19880e5007e09dc000937d0bd61bb438d85d30c6206241828423a17a42dc1e181a121810d2e0008189060a0cf2195caa9071e0cac35685b720a216c437a800106961cdc16e88952a5a2c1c035870286970cac3748b0b07120d2a1decf15216e0f1c85e432b871209dc1988a910d5a) (ReplayFast.packedGroup 6 0x1d54327842c80c348140828061071216143a68d70820b0e4c0408579020a08e416f858500c20e2404383550d5a0c341d4801d18561204065447d8e3219fa1aac5451026532a082c58500c20e24043810522de0c1c33a874d06a904160308087010216142bc8105060e19d423e8354820b000488a901f089a29c45e39133088210d47d6810522550d5623395230fbd018603080810b7a1232030c08721961a1c30c806118561f72030c23905be1a1c0219321252a0234277853108ce018493d90e90452438421a83548c331a1c04390bd060e12349de9003217a19d46158776810f0e3c04342e9a026137439a40878726021c39f882f0e7e0ba41c4865f0d5a021c2c288210ffe506c0a58ed70c32100c777473f8cbe021c040916f0b7b15e423ecb0724810ba632f86ad010e02042c282e9091a15e4583847d112a139c11c8389061b506c0a585bd0c321ff4186873e8cbf161432f883307122002419c0870b0a0ba43cc882f869a11b411c46ab85623f4a047c063011e1aac3bd465b9ff6196c7c34087871e021c1998393105e20cc63586ad03e22572419c0870b0a0e4c41783892836373404385850a8a020424686110f3211b49eb943324a64c3c3aa48318666018c45d934920a2388c0fbc71f03ed20be04085850cbe225406194cb091a1a3400085d71511197e04085850a8a532c246868d0002175c59e89e4810f020417e8337060e19ac33d8807105e1ab40418087160e197c318482f860e11b42c287989043161427348138712506c4eb48078afa2422400d41b1b991ffe06488948fe31fc481b47f595c62b9420489c88d23049c99285a28c5f1a4431747f189063662344c483084d02061c78081064e1a247a443bf9e720efc8a047b1860618ac5964799906e101420189d08f2b0ac4a918f8c8e47220c7b382b31f2d199e7c684b1855642b2040c39301021ec4000926c81030e3c7a4838f0a9a16143d8869d060e0bf4335833701020104a918c2b0d5a020c08186310f321e52040c3070cea4ef43d884b1010115be093866681030c1c32782fd000227ac16280810ade1c8c36b87ef8a72098a391d14f0e4645b23efc77f171a046c4f5895708523f32258c30708da16143d883890962275c1f880648fbb22047c647cf9b3210a40d247b1871e01aa3cfc2b321d11e660f3866b05fa0b7478088d68f2b0b7406387948f2f282c5b0423384663a64117423984720bb41788ace8f2b388c9a4477b898a24fa3bcc7250c820bda3bbcf8d056e43a23aec4dd20e51b4636889de83730cdc32086ea834b06e40d24101820202a23acd1271e551b5e01e86d68db31b649bf47578e32231211dc33704751d3609385a3264a506c45f473597c22252391c3bb1ea11c76442909e87830f049cd8f208e232c1c44a43c187720f02387cc03283515be2b78f07077641b237fc48502290f061e08f168ca31c5432846fb93922a045728ae30fba2a5a371c2af1ab11a5601e86948203506c08046d7806a00e477146d1968610245a2443d96662d64526843d1699017627b805c8d4f07148df46a395a209fc551469d88962f52263c4c720e5166e277859a80cb29745d58a5d100e019234ac0371de11a262c2859e895b13ac2564271a8c6018ca3080c704e11a1e007928a8cef3fa42a884648cc33e4c80482ab2161155e288855706cd19765a189df07fe2ce217bc2f716d1049600981270249196e15590aa89f713ec44c4657800221b232ac00110dd1946179954282a310dc0a8437b8e0a0dea323c44b0fe115560f285548c8b0004742461b816a2332309c0011a6d170e2ef85c28c17516c3ef45fb800229122f6c44b0e990976000825c851b000414643158c0e0c5220dc71d0835178e01e943a88971de400c43998b2e165400980190a110a5e10a8296850f0a1c1cc437b85d60dea145c0010515078e0f1844a898f15d426345d39f0e3fec15b90c68b5b3d9c7bf824f1dbd161600985451b420e3c1c980130a8a16149be85b5025a01ac093c001024d161600985450726161439085ad0bd51616183838f051e004c2a285850b5b16d42db812d137e01aa2c2d117072617ac38d8cc70e42004c2a283890b0a532c2ac45859522004c9db92431002072c11289bf05b629541de456fa0d641a41da8f048ab3153403580011fdd01ae035886721b20eec78d4545801a48da29ac03f1b6e0232222c445078a2e92222d129075e44c21fbc44507ed142e394924484fb09f456240cb8196516213ec9c904fa2a5a268cacb05da28da264c3cf21c50cbe0c2916b1e9e0eec8a64185865e0612250c433126e4562246c48d1e424c5c78d448d891a432c247c3d321cd12361e683c721a1111622283c30792446a23bcae7158a0bcc5194347868e4232222d131222a0f3c8964347a2220d1c83242bb889a0aec1e58f2a88272b9c80a8ac487ef44dc88c83c522590dae085810886ab0d5451943639afe0d161e98c5a861b230417088c886131c8433f42e9a16e0f1c78a42bb889a4462125c51d0919071e95389352572200a0c4c10d0d3106160e39263049504661778a8a8027004c0c288b7031204640f6808b269613441a28308831304640c4801305d21c9c5438013151a0aec5458185102629f4186811885d317ac2d885e7023211dc2d042bb88e604660c2881300260d8c7f7801306d6))))) (q (q (q (ReplayFast.packedGroup 6 0x6452a811723f209542bc8558822f004c00c857b022e2a3a11ed411047a29a2129cf951efe094c76f416b82d6004c1bbc3bf077a0d1e00089bc82d705ac1a391f906ee0e52123d0b720b2430c7fd82470a7e149a1bbc013024a42f4222837708e90d1e0b583f700261714a08825f27be1114245416b87ae13848fc801302d626fc1de416b87ee148427083d702d60e1c1df85530026171419981450c660ef4000834713ce26bc4f191351c4d0f5e27091f907ee178400981a1032e48444df90b707ae42f2270c3f70a42138474a82a289c315ec2908a69064a168222fc45f296512e64898fa712223eda1fbd16f03420fda252c579121d128605183aa88bb028c084424d8f3a128422e824c894312744e6890b1591122e897911520ce3adc288877288bb0ffc4ea431b88ba0c6c1e883d3226d0c6e79983cf1e610b5e5408ae9158a2b8c4e4890b15a508f611e823b121e0c6c16b448194fa34dc5434463958a4b1c571445fa922209222ed11b22320f54795444f8f8a0d92226c5b70c150bbe57d82ef159511163f58b0d139d10f6222911b228e4452216d4251511108e14b8488883b117448a4315862a43e2170caab05c22b120c4c18902110f6e1f980d1267d0efe9308baf217909d62e08274822f243c08b427581a609d20c8c1910ecd0eb62a38a4080f300c403c437592323fa21b5c1db163904160828a3b05ca28b2082c2f102090cbe1b6844e862b44cc156901e85f720f499f42eb85523fe215dc0c70d9d041e08382a085470aec2269114846b49c41f841d589fa166a0c2c851083a1b6c8ad83cd1e75020e0c2832f01060efa0a5c3f9080e2802086c9c915d22b141858ae281cf1ae4357823a81070f4482640738332064c084406187260182031c2fb20bd01861c7808307b601cc15190130666018c3bc84670cea0184106819b024e234c18a8389024e052c07280e7031e08d405a81a1021a1e9c0e381d481070f6c03982a320260184073820d0106066c031877901ca119c33a8333031e042443b81a485470f6c151806305cf004c2d1812714d90a8e1c7806103360a8c03983db08da020c00982e706b60dd445b88df0f86236a173c061016a08340568c4b01ca039c01f8631004e041c1b2865a854701840cd807305fa0cdc1ed806101ca039c041803f08ce19d4318850511a224546cc427199361b8c6c141b3832e063c0844139958a1fd40e18ae280c701cc030803f00c6023407381390e4a48540d941d593d614941e183af061a40ea09cc061007e018c04680e501ce004ca318073027200042d181270dbe30848df80ff021a0e3c0ea8463250e0b9c275854f05460bac3c48e9316890756030803f00c6023407294630026168c09391bf1842243209cc07300c200fc031808d01ca039c0099463071e119c1c4813928c209c4943941b09d613dc48a83ad03a90bae46b950a83ab3b4c432413980c200fc031808d01ca518c09c41b384e217dc0ea4139840618c2039c38f00c20f6c1b58083027206cc1c480e50606468437483f300020d34009807320fd06ce211801314ae0c0c030820d11ca0ccc07280e7007e02d4190819b0b3e10b461b82eb0366041c3ee86610b9e442c1538f9488470c0c03088e5002606842cf83f682730f6c00984230d3a08e403080e501ce0dac181803f178a168c093946304e24a1c36f8c210a9e043409c8bc5250e000403985f7087a075443d8e928847018411c836b0606108a1ebc3c321810dae1eb8061066e00fc1ed808301ca0dac8d086e7244618c21b5c06101ca0cdc01f807306d6080c24043d787ae000445b845e87af01840cd82df00c20834039845f040613cc10385050ec20694471889307ae235430686290c6a4cec5ae88da88bf0f6c041836b80c200fc07283370c610bae25c82ea8367018400981b30b3e2192175c8b711c6224c46082eb029d04e609c838908bd041e083836a890b004c2cf448180263a0c31888e311be224c46a8651119110b610188ab0c6213d4122827087b714d403043c19ae2470c4df438b81fe048a0e3c1c7100610fc25042a385460ce4337812709c629b414292870b0613ac317824486cb2f4c51682e1145d0d5637c86ed0cfd0d3e893834f0eb20edc796430d80022f1a174cf89085e3e3a151c2711bdd062624581888217042c083838b05390a2e39185d283a7201c1d5410585c62aca047cf87218e0abc8554087810e3c5c1b290ce810f021c1e783d11e41021e87783d31e3902061888f08804b0f040124061871e021c040858500c20ccc082830d011e4bcc3ff8735117e13d49a4828b03a60ba2145c0010d1a2a2453b85d10e39023e1868105071201841998087010216142a2828b24663734a0d885107522e5c24284dd0e4a023a0e9c57d0b02074c26e428b8d0e0c340828061010e161461582a3240a45bc28b83550dae373419d825f0d560a2a151d205020a1a1c61585450b0a3734040830d010e2144242838900c20ccca0d8b9705460ea403188bb11a6201c38f87b086ab40ac2708efc861b018404085790e22151404081050712161440094ca820b01840408105112a1ffc06194cb091904162468087020a42f49de87952005041624680870b0a01841c990e50712435429e90cb277a400c28f80810af215141d483ab07b6506c418905d1c6e1cbc40f84a50ab6) (ReplayFast.packedGroup 6 0x1ad42cb859504760c9c17f408394de17aa036c16500c101a626b806d0bbe17842b08521003201a419482ff030253341ee406980d201b40b485df0bc24ce419982f506421d3c0d28001035901b6034839502d211a40b7815d26720b7c548808301aa0304036842900023664987822881ab0ccc9be82f5024e29bc3b383130349020e2a88fe906ea48c4334406d950626f453e8a8d16f62a2a034c06900da0c1c1a483330606178407986eb0afa0b3c99c80f30a4253342bc91f90666177c1c383ed0ff2020c9eb819f027a0d1c0d2408381064ce422289ea80db177c2f080f3042a01542bd86eb059a0eb2034c395060e0c0c0f4832126fa16d42db8fe900d229bc22b87612a120a8406a8b6480d301b4034950916c9103e2078af4835b29ec5468a79035a2a2a2e1c001034909b613685c28bbb273c4ea89ad1252272209ec1a5027a27aa2e9c38107dd1746239862a8b7b0e4c04c458594de4df2213c4270a6b161429a45b3a1d610d487842318a2608c21f3d1651d9641041f391848b5b00042d6416d866e05b220ac001209110063838400849319c4a3e41f7866607da098c131049109a62bf826886e7081447a4335866a239a1a9c35306e505b638d816c85a3081c168440188021e1a1f2c41507ca24721f0cb95173e0f845ce45a396a637dc4f184011675166e7738f5d08723d5a1f2c40907c9161606f80dd1cd911765c380a884d309a4367421d843a11743084583a55e01742f645819f960ed477644799cd6396c764424b87da0fbc374847882f713dc0bd824a8afb0cdc16486ea8a2f145c21f84311f9903461f88fe901a115662ac840707f62f2a2acca2307f228222abcf7d056e3f922a5ca071601150e28b917d08723f3a29aceab01b63c72293d0eb1f2210e487845179faa460c21991888a0b3ac475584311d5113a687490e3086243820c4c45508a60622270c0cd07e5135e0b88060894b022c030448b88de0f0223cc1bd09b111360a58a1107f62eea21ec63510b109b625a826c884f438c7a780d91d95104e19b82fc881743348698431219d0fa626b86fe878311b4183437fa47e10cc9344377858a30d2068c3ef07da03442a5436b88a210a219ec16919210cae18e931921c50c7681e8f1707863c6a18ccc190ec9098e25a91be8147028ca6541c9858e0b2413181c902110336066881a85ef0fcc06686108183030417f42ef82aa0422151d10307763ca214fc01b0a3620ea13dd4830fb109e6006880e84eb103492e426382120c7408342558d1e1812123c5dd06d5070e57181c3158908762bc85428217042c14f4135a8361d0413a40e7843a04cc2aa92808173160490c409981ce11cc0738013003204d419382790b2e165405c8a59026a09e42ca832701ce079404c80130b8a095408f812129b6055c131888b0c4212d436789bf123e091a131c339137e357212ac279026a039c0f292972666039c940812f0026006409a82790b2e165405c885f25320c9414d83270782196a09ac27901ce04d4315811f0b12098c009846f08d209eca84927b0a16296412a82ef05aa00045ec82a1021a4a74a268ad1158e2b2430f92b084f704d4131819b054504d613c80e72502079413192972a1204bc13d885f026a4a8493d82f724aa071c55582e515cd098e0cf827904c60bdc073827b03ca4a5c42f81352542004ca848ce7122a0f046cc841285ef039c13d81e5252e217c09a827904c602640a180130782542486190b71f0e14440a88915217d09f600a951a84f302642f342638a16039a129c0a11185046608c8a7c813339bc04c40b9921e4d3204cc0e70a16004c00c80990172217c1bb8a59269a1b9c37a887914be243c2bc8083833e020a05cc09901ce142c00980190782123429083bd14b201ac252934c8133039c285801326da07941298157031e011c05c844d0132026c4df885d14b2357212aca7d151626f454681df07d1094e073885f0026142c1e0885f002611bc1c39243088a09363ee90bc847b4a744e2419181421f4208bc6cf06310416081856c81cf039c2368105022e039c39381910a9a17ac2d985b5025a118427483948323045c07387270bd61bf42d985b508c20e541bf81eb03224f3208bc56904a6039c126834d0a42177c393823d0ac2045a11ec0e7049a0d3412985df0a4229543938013003208f48fc834d0a42177c39380130032158412a8579137e102a129c56901ce09341a685df0026094c1de89bf27be23ca129c0e7049a1184129834d0a42004c9b68c2326764f34213949d0b4206742bd878923f209f419e42538bbe4ceca848278849b15a41268105820a08e2126d16f020a08e407387270bd2471c2d89219087908a657389c9158a2de456f41cf824e17a2082c34d01cf094c07381050e42049c2f540e784a604140e787c50e42190433f85ff0452072c8e181bb1d060bdc0098019049a06e429487530a12039c663424d8e42190433f85ff066e11e400985e50b6216d41958107277e09640408e5f0d2e053c25b84d1049a195a0e7c253020a193c2e2848b267213841b290c3216e3a8482c82471ff6144c01882630a7e2244411855701621d1c78a81cf0236066c7c344e1820a1c84946448b84a6179a1fbd27b0f110f5e3588284877f2a1c0e18a7c84a715a4082416b8002094a082c16b020a3a0c23a41178026)) (q (ReplayFast.packedGroup 6 0xa361468f968a930a9401c43af875e480c7e54543a3a60b44741453982be23e20bdc38d0131029e349817b0a3a029c248452580aa085419b833307260e342f980988a3f4f2c03442778ed209dc5ab42c1a6760b0214ac5790529145e06383ea82b31c9c973408983ca01dc00c8089010a0564039881c8a2b012c82141c981420722263c9dd07f6101459d439d80ee0c1a186c19b1895042e1ce810a85ef15e439e4035806a1fba0a0c14103210a8e36282952a12331c2ba8ce70a5208dc142427d85ee535a11bc577118d057e9e1827d07590376220882680730a8c80b80dd20c6441428b910d0a7e00e475a802f061900e611b82a3202e368c2638039006a3e940af8f28898f03748318517221a14fc1519017061a441211bc4a5046d0c3685a828d800214e4a5b42378546405c06b80dd20c6145c8868eb500b214548f540dd851a0a8c80b90b5098e443c28f90ff220a0374794830d07860ebc8849103033a15e4a4c82368a3f0a3485a910501be147a263c28d0546405c85a8517221a00042639101220a0374a628f290072066c7d244c7898e0a3485a910501be0e1475a44c78a4a43fa146c2a3202e42d428b910d0002131c87f86590eda1e2c2a18eb523ca44047f4825f051a175c8824543a16a000425289bc8a4b0f1488244c7898e147e1c78eb4898f0a8c80b90b50a2e443400091e5098d145e85a83931d6a145c15190170002147c1c391052202037c588415f82be018222fc51308bd145e1c690fe85474aa487f82a31e524a6488783cf03424422151c0ad255243fc1e983d10546443c884852d29a1145600090b4898f0e0488042e785ce26fa261c71f0e3635c224ec013071a01a224dc89f00d111962b881e508e9118e1c083ec88af047c6b244558032003c00b936d1039029629d80a4811f08e404740a5814a068a10fc013043e1d2c0ae809888173484948868b0d9909d620582750b65113e45386cc83934044134811482a719d4a04408d808202340a98554821707240854353a0224d5a03ac07506a510f62db9234885b076c31a82f319e9109e4b08302882716ac1fc869a848f0bcc12340e19b4a1eb43a887db249a03821ffc07700c203b21f5c07700c203c21eec3dd0e2628721eecaf90e1a2bea040cf0901021bdc14d427f889e08e2111c22304fe3252111c0770026088c59043c181c6361c19543758ace21fa1abc4a526a50d1e19680bd0ec5094e0938263137d090e1f683f303960872102c2050e2e090a013c121023e081401387d704a5090e1228243096a19a217ad3f12a350bbe41e88ba85af254c216429d80f649dc3ba428383e64d4a12bc3570e6107b628b8542818b049c0d2408b88aa245203fc00100ee004ca0e40799d9a156a03bc07702ce031403bc08b00ee01e405680b703da01dc0e681d1066601fc16b41ed842646dc625407f815a4a641414079a44201de554808b04ae2aa4009847300fe13740ae81b3160e186c72f818f09864cfc0f6895d03420174263922d02d211bc1c3948b0116050c0d3837505de0bd4190829d00f240dc000807685df0b9c0714267831a0bba0d3c05d28f901fe045847300fe03160cd80ec80ff225c07692cf016e11a416f8013018e0324237834700fe4f2c97684ed0d9e139c1fa8a8b15022a0c21e8a8680ff032406380c505be004c1ca81a7258a13d425686cf09ce0fd413382f500fd0d1e06480c525520d1c3c6407f950229e45438b17151501de00980d709ce01dc1b0849b1c3a01fc8f48658846b3ea48918439223d04d611a8134877f004c34843b195c6184c562437987522192133c2e7077d01de133902b1d7201dc8354375925e145203cc14301ae1494739807914090d1e27581a6801313ac004431d968634dc59542d7834206cc1d886ed0de61b3203cc05b00f200c43a2405780ae402c286900881070fac041425987d609640ec89f8859f08340d2427b826203da12cc3eb0106296a12aca85150e12745464229878643420ead087201106b680183d9067a1dda0b7c12713ae0ce408a414d9dbe3c8c1578f1281070784477406980d219f4034867500d211cc041413994fa2a340a68a86810701a4041816f08ce11b4335813905fa06b40b786cb11ae066c0e3c127065506b616f81ad2672071c2148255034a049c4a041c79b3215bc0e341ad93922b8c562840524b504e6193808380c205bc03482df072a119c236867b035a08a42c485dd04b200040ca819f033606343b384270106075409c927f081609d621d842f21d908a6034846d08ce06b41ca867b04b2000499c82df045240dc16b813906f2020a114c4970f9e118a0d6c06908ce0e540d681e902de06343b385850b3d06b6034846d08ce0e540d693390b3e4df42da8127206e27245718ad307fe06a20d6c16f0692167c9be85b5198e09ea0b7c33308250596983859304dd01a603486c702c901a626b806902ca08a437486f10dfa049c13a83950a9206b4237816908d205bc0ae86cb068640dc23286fa845301a43ae8069035a05bc234816908de05941ca86c10d961ad411482cf1b9a40dc37d42cf924209ca114cfe900de19dc45d88dd046506b692b81658b3e01a666a8068827b14a422d40d59d46036c78b4069a67201a436580d50b6a049c09e84452006438c3bb819b063904f623793d707810356034871b0032) (q (ReplayFast.packedGroup 6 0x10fc21d8e751d460e3402781d70e3204c47568ea10ca62a2a0ebc6cd0d1e102a0e6c5e700c906fe01a888a82df17f4208413182d251ba075c5b528360f6a061c5cf151102a6252828280ff1e4c3fe407ba1ca14f486a4063841a004c03d80630576031c13480c317be01e601a807880f7018c00080ad00f6400c80590090b9e031c11580010192004c12e8781153e293c56c407b800201fc06380e500c602a403d8eaf1d4e0ecc752407f8a32144c879407b80c60004075816f00f60164098905e80f7000403180eb02de439c01780d700f601fc3a1416f818e030c11f800102de0c4485682ab030b066c7c6416f805e035c2e78891018e02a400081310766416a098c2bb09ea06f40c240eb8186031c031823f00020c440cd866080ff1cbc03180c701520004432807f21ba36741c090d680ff031c054800107920ecc0d090da80c7000407280c9018e06f406b83f503ae01fc3228063030a3fa427a865500b603ac01782c300f6173c3a1872f1b3a486486e40eb80c606f40c284f507ea000406480c320160ecc1d4900080c703940eb83f500fe191400080d700c603ac80585cf0a1a2244016819b1ecd03ae02c853f00ee035c017851300f61d0c3a491b5104a1d942ad82bd0c9e0b94181814e80ff00d407281d707ea000406480c7018606f40e2801301ae0bec031805901d60e0c32a807f026200bc03d87430e5e35ac840825121b904c680583b32001018e000806281d7000406480c30026219403fc03501720ea409680798c02137202ad3a1072900d610a8035255201e201accdd006a326c02a8d831c7a0aac6ac405599ba00d415b8c9a806b33740cd8131006a01fc6ae83370666525201ac05501d635ec0cd8c5b0c9e00d2075c38d00f101fe03f8d591c7a01fc6ac8e1519360ad46c1407f82de01fc97582a519b901fe02a82bf01d601fc0b7c2a91b0503ae64d82df037d01fea36807980fe01e46ae816f18b603ac0cd8c9b056a53c46c141bf839a06fc19b8c1b02e62e4a0b7c21900fe0f1c6b6407980f2129403f821900f2481411180ad061901e603f8055047614fc1998c1b00b201e40b78cdd046204c4058830c82df01fc10c816f04b101e603f8c1b0476015410c8337066601e432782fe844701a41b1416f80fe02b40cd94f116ea09c203fc6fd0dda08ec2a98223015a066c625807f253217949028b7500aa086437983370df20ccc0b794f101ae01dc180864f00f2307c60682af188901fe11d85530de61bb437c833300fe393c0b7407f8026088ca4480010476154c02a833900fe350c1308dab0bae2c4a111c6f30dda1be4199829b0ade05ba03fc333067201fc03b800100aa0cdc142841f04460d545848e3d04c2350214dc23b0aa6393a11dc21504750a16199833900fe000402a8337057e088c58c4259890e0d8a11dc2851936096414d8e3d1b060ad411d8d5c8537356464d823b054e3572142c25903360a1462d829b1afe149410c83d1077635d46b4829d8d9621a214dc21904b20a140cd8344850b14940cd856f0de61bb437c833302dd09666bd821580aa085419c833305cd03ae625819b01d6323c1598c8880f3016401885110a7e01e2075c30d01d508ee19b83330cfa0bfa10fc5290ea60a1210ec451296107e6329877481bf3c8406d90e681b3036406f8f5283df004c03b8a3883a31144344801d0ab9072602d829c835b0ff49c741858a2e4b920bdc1d10391058e37c82ee81fb06ec07e40c5894e03120afc727238d04be0978456810709642658082826b36c408bc0130acd04061b0886481fb072c20e40c583ba03f200bc1010bce142c0b48729020217a42d881cf238e005c1c68378802f03141998017020207bc364850b02ba0e3404d8184818b005c737832302021ca45fd81ef002617a48f391c7039e2d7c0d24017938e159410785d1071a040439485e90a16005c0b480c4802f11bc2348bfb0626040439485e90b6248348e391e70a1607bc199801302ba05a42e685d9039e045c3e781ad0cba3c2410f801706420a6a080c1010a161ca424e85ea8203142c19385b10026126a053c5210af2103409a92030026177c053801900d208ec0fc8393070e4a5c04c815f02020cd2053c5210af2004c2ef801900c201a411d8099014e50541d641358a4215e409a92030026177c00c823b00d201842ef817b070e04041d641358a4215e403b816702d2055c0b1821d0b3a029e2068521003214242ef80990a3a08ec0539273289a04d22c0c59b0b0200142198f588b0310c421f8ee48afb3ddc2be8f7b0866412a2bec431087e3dd22bbd0e9200615c615990bc8adf129491045678b3e159c19293808acf167c7ed832514d114ce2958d16875f0004540428d8cce400a092c1251b9900167ea80051fc60a341e28fc2800b3f54299828d1f8600141d745339fc23e5c000800524be2a22146c38d051a0e3c744428d9f2e0a347f085671dda012c00083811f8e47947bd853325d9159e05685670ade3f8c00282f68adf0f347ea4005800a3a240098f97000226f4146c0df1fa900162b788250ee2207c39783931fc20a347e183851f8e3f5425292051ef63e5c000951f137a0fec002456f87263f841468fc3070a3f1c29e8fd5240a3deca5b8f96851b0e4c7f092051ef600f41c48fd51f8e14f414645678b023f522a8c03f2085) (ReplayFast.packedGroup 6 0xf601b800309a617f404e85db06da00cc2e58395030219c43e094930f9602cc27c83b909e20f3c04f8599090600f40ff40b3806e19c467386b90d5e0a1401a837309e20e7c2834003813a000c2ed409d806e525c0194003800610bc020c03303421662001c0030f661cbc0204003897a12fc04e8419082e000c26f8366813b1f9c3df8041a93601041c985a48093541c64883250ba100ce27f8033006e0f4c27c804907760a54278404980660d840594033813a176c27f8007006600dc260946d0b964aa41c08503071a13342d280490f8e016c3b880b11a0d027601b92e90bb50126a4d8181187900f622986bb03a500de01e84ff034200dc27c859900920f3c2ed4049899e045c2cc809d099e0e342d280dd0092134a06ec4bf1a1e1f9c1c787bf0b960e04a3b84cc813b133c218843b087e134c2ed800700934bdc277927f08d21fea01ec03709f20f4c2ed838d071e4aa42d285cb0a060e0401e847b099900f612d8d06806f133c01e81350bb613fc01b864309a60eec278857901ba16940248007013a10ec2cc8483194207441d284a12486136a06ed07301e6158438d83990bbe0a6a024c0370c86134c1dd84f101ba11043d9872f013a16941c983870091027601b809d099a07441e88598826b133ca808117800e0adc9548502816713fc2cc83d10bb5027600d91df2935012626680418302172a01ec5f5022e00f42bc8049160e52746c384cf013a167c9e584bb00024c142ed841b16863b5c0f884db0b3e010422084350166327465d86bf024e06241994117a79613c42ed809d0a0e0e7c3de87b3099e0edc2cc819d01ba001a024c03d013a01242cf81171b0e4c1419389d6822f000425e84bb058102ce21d84411981012601e859f2676064c59b80b3208601a40238049051500f604e84cf0a0e17d400093cb0bb6146c09a811709e24a641cf85030f9a00f43b8820a826b17d400084bb150d045e611949c813b133c04e8117026a246c66f80471bfd027608b809d113a000403481ab08da0d342378fef0a8106aea088001098212fc25d8b3b268a2d2a0c9c6e1097a06ac0da86d509762d3c50d828717dd060626084bf293d04961b284210471021603b806103ce0df2013c045033e0e3423992a9008a009c23783270d92064c36586c300ee179c6b8828b00ee179c6b882df057e0bfc0d282c902f6179c78487991f81015645d8232808b0e340558045004e4aa423781e5010a013c0d18469038a0604239838106f216e41f7812529fa015436386bd0512049c146846f00ee0732092c1ed2a7200041d64085810a02ae0f28077023e1152042c027236e4bb42958537092613bc215838108de079403b801909c201940f682e5096a04940554045804e11bc0f28077003201141c28391010a4bb440e91b709de14ac08f808d0a6e10ac2708125092602aa013c38f004d02ae03284e8804f0e3423784b703ca009c2cf95010346060400b8328804f02ac110811f02424bdc2768205002a009a110c0ab282a11bc25b81e500ee068c23481c50302051c23983790ba608840e681ec815711bc25b81e5015608fc0d183810b7108fe05592f709da12848d3830c815711bc25b81e500ee006412781a3023e04840558109019a4ba4954838102d23c2425b82772a7208fa127c18d038a11bc25b92a908d211cc1bc85d30c5607b4127953881d33d943bf825f01d103ae1c3838d01d616f2074c0e907662b8c03b8a3303b6004c5728715075e4ca43d688111fcd0ece1158a9686fb03b4009859f065f018c07840e9865e2a5a020c07706fa010402380e8865f0cbc0f88516865f2d8c1d98b2b00ee004c5cf8a3300020f6c5ce81dd0806163c197934507c10f6e0008ba100262e7c99d862b1746185c2c6885287670ecc2368b9c87672cac233832f80262e7c2c7840300ee28cc0ee84cb00022e6c095841507c21b74197941a80b750d402d913a834f069c38d8316875b149c1d68f8f08620012140c64d05020014155803885030ab4140424f8afa1604127825b07650f5e0c8901087673e04852843321450eb62938433087e43b21cdcad315ca2b144bd89c8842b0854755422387361dfc1118b8c8737175430e877e8717021c3fb8024814f1c0c73f887e806b00d4053421f806a087a1c1c03529cd0df601a838a828300d40a04089806a02220c8c03503210de601a8464854700d41514243806a090a085c0350215009e01a802684cf00d4133408b806a022a1b1c03509110d5601a837c831300d40c44345806a0fa2082c03502090ce601a83d6862f00d418b40fd806a03f219bc03508450cd601a866c820f00d408341d3806a074a039c03500e50cce01a8914836700d40d94323806a1dea18ec03511ad0c4e01a88d8861b00d4461415b806a056a180c0350e9d0bee01a870085df00d437542e7806a1a62172c0350c410afe01a85cc81ef00d407b42bb806a15b204dc03501350a6e01a851c851300d42714285806a1032138c0350735070601a81c082ef00d40bb4145806a051207fc03501fd045601a8114821300d40844261806a245a12ec03512750966159800481c31b4418e40bf83be0a242d580bf01c218da128c6f1182e482211fd12d23120f9c3299184847700d43004231806a079439c422b83e6145a111c11b0009086601a857f07ad085624b8eb10a0a)))) (q (q (ReplayFast.packedGroup 6 0xc940cd8327259a14dc978871903ae041423880db09d1009600a819b00820c9c0cf8025004e1c642618119218a43041ea8f14804f009419380b3064e010400a819b064a067c95280250a6e0414013819525e24cec02f811f0242094c1ae405f8a6e4a9402f81cb06360e343fd844f0bca11d47e08ba700c9017e07f91bf29da26fc94f4027831a067c0ca927102f603fc18694ed1099009600a819f254a06340ca832503364bc40208019064e0004784886b24e2009423e838d2715009611c8a59026621743be80cf0aa9005600a8e6f004e00041458015064e1dac00a8e6f004e0004012805f0d960e341c58f0880bf00940f280151cde009c192804103460e340bf80691e1240441a980a523c21372012c027002a39bc192802528f6010428f81a10cae0e340b083c307e900960d08041002a009c19283270002147c29b867d173239bc26e82ff0a76160c2908537010e09ba00ec025029d00561938041004e0054374871b0e321b0419286e70d86007499d80010f3206a2012c23926b6296200ec001041a46ec107800d001e13b42778245054205ac03382b500be0c1c06081e501f21a9c0d14015804e0004041801525524ce48dd820f001a13b400e84b30049007600a91bb001e0c9410784ef05420034276824509d6002c99c80830102009c00080412676302c29b92a50bca0b74112930500ca0da200ac081004e00041928041064e4cec049807301364e041cb80150b8201940d44015aa36007400a86b5063a250454782bb1176023a04dc09b0126020401380010a6e1b3404380dc813701cc04980830102009c1928041064e4cec0cc86cb0d6e026c13d8679039604dc4a082410576027204dca630f3221fa039c09301060204013832500824cec0f2813307ae03dc0c8834300e6546c9ef85e500ca21fa049c0830102009c000803d03aa16b404982b509ae247a049c0270b5a00f415e8001064a39840d28087056e155c8ed8ef11fd63a340fd853f200a024c02c8257043501ce192819104ca546c03986cc8107009c0008081041a4cec1938041064a065c0d08083010f0694162828a810708340568001010614dc36685e50d021a3c2fb826f034a0a2c3918291021602ec04389c5156e2b3456483df1525021e0438af315f22af48dc8a9e810f00041a087a50f36021c55d89c308125172043c1af23f62a6a041c001041a069414582c7013622740344081804e000419380812672406414540818106009c29b81a10966000405a8001034a3c242bf80808107009c00083250602020c05b86b701aa037416780011e124aa404340dd8dde06c40bd827281ab009c45e85c2816f0c9401380010602020c36681a10966069405ad2a92376083c00684ed004b0eac01240838602000499c81a4804f0c940208019064e009c6b889bf024e130c04185fb0d6a0d5418e88f91166153c17a4083804e01041938d71024e26fc1928019010635c426181ce81070d5429c402780820c9c99d8027034a08340d2814d255248144de8481078e0352013c32500820c9c99d829123b631ec05b80dd1b320eb495481a10e46009c04180e5016a0cfa072cb31080a06a206ec32716564cec192829123b631ec06e80b58f4a1e6c05a40dda8162a1a05bc9db13c627644f08c09281502d68118a7a816749b42398118812f0dfc174923e80830ffc0868327077e025c02080b303364aa40d440b3812e02dc8db4097808202cc05a81172196025c86c83a7299612cc26490e6812f010405980ef016e004c06e8783038a0434192811701ca04740cd908303fa3a9c86580c70396025c07a810f215a0444109900282230aac7c640f59f1a00c41a880f521c2044421b82132006178c15887b3217a1cb41bb805920b904760c290e9056e08348014117821a0c9c1df410d81de031c192947a81e308dc11d40ef83ce0faa06ed33b0a0213cc100844b243216740d08b3706ea23ec47f944911ed02ce0f383568083079c1ab933b03ce0ffc252953901e20004031933b03ce0ffc00983250d8e1b2c02084db03364f2c0d29037020e032408e404183ce4a6410880ee807b00041a540338066004c05985510af203cc0208019071209f40c1803d276e0e8c1f981bd03461eaca26937d065100f62bc801300820ea40598551071209f40c1803301460bec2a2403381660e242bc85c7002614cc07980330082067c0cc803d1846120c9be806102b6028c06989bf1b320432059c5330af203cc6638041072a004c034809900de2a448eb9365044a089c9f293d9268a4c14188935b08e9027611c8280808315e4020853300661684296801300d2049c0cf828a808315e42da92190a66071a01ac5790b2e1b2c01a81270b6a04b490c800d25da0caa01ac597002600642bc831d0c761ad436585eb071a00d201ec24329ad00ce2948216800f004c00c80070066188c01bc6af043d00ce00385290e42198c17785a0800f4f2c003801323ae01a43fe40078bbe08ec00980190abe148411b4003800e0e1c00184cc800f000c26680070702176a003c041006e140c2d28033000e00f4269845108520aac2b940418b96000c1c484cc807b10dca56884a8067066c0194037806e53c40194003813a000c01980370bb6134c01e84ed0a5213e41dc84f1079e52642cc403d813a176c01e8041094a00cc1db855109e1) (ReplayFast.packedGroup 6 0x39bc0598313062901ce1cc803280e343dc32990f280db143c93c40298e4e004c00c80290bcd019e03385e705be01b4390828f00ce00241b2864103722224184406d85be0a3c11c406785be0a3c2b4823880a7151c29082d0800705e40014049893a03aa01bc7d30b2a165c27b80370ead01162dd85bf04be0d6c3fe87e90a5210f2020d3d7060d009e173833508a6009a01fc0d901bd00f61588258804f0dc408a401d852e089200ac01300321d4a004c009011a020c00a8041064e4cec192803d1ec2009c2f3803f047242f400e8065029e4f6450b403f8032189431183390f921d7c032867907ea120201ec015011a1b2435886bd0a4619c4142838d0ad601cc2f440278d7a073c6b8401da18a430c2f380c28013023400a804100320c9c00481271ae2130c2fd81a70faa009a004c045002a0104004832526da53f2004c045002a010400c83250012007429d84f509da15fc0e093c0803b0024022804903ca02340418015064e1af4358818f003a00f432d401d85be02cc239801c807b11cc0ae80528013005419280450012024429d40098dea1bbc022808d002a010400c803d001214bc97785870e75002602281a1002a17e4004804903ca010404b80fd010e05ca01ec045031e068400a85f9001201240f2832708e6058c17f862d0ec214bc04b80ab29610026192804503ca023400a8041064e4cec00485fd007e00f423982ff28fa04cc35e86b1031e014ca2a8a810fea0ec2029c067018100fe00a85fd00820064938853b166e13d4276857f2782109431f81c0807b01240418327007a0b8432d403d802a00242fe832700920794046808300824cec239935b23a64a8416a864928fa1bd419993490926034c01e4009864e0c94022804903ca020c00a812f0012196c170847326b64a8416a864927821bd401f93490a76098a004c0150cea0c9c02280ad03ca023400a804126760bfc09981b30176002437386ef0dea009c2f28a810fea272456283dd105900260e2800901820d8c135807e808b01240f2808d010600543068327267601b404786690212060c0be805329fa01fc09383431e1202cc32d8045164a2d045958b4323fa1e943cd93ed16360be45a381e308d22cfa022c015009201b40f2808f021205f4029807f024e1b240c18b8b008a025a029c1e5002a17e4024806d011e19a40838041064e1b9c04686ef0dea009c2f28d71021205fc04186c900e2002c0498f090166196c332862d0a5e022402940938dea1bbc37380a5186e0c8c9e04071802a1b24024806d03ca023c334808d0106010400c823100e23c24052809184324f02038c0150d9207942fc804900da023c334810700820c9c373808d0dde1bd401385e51ae204240be81831716020c99d80b30cb6199417f862d059a14bc0448071012e168c0e1408f838a1b240d1404982ae04840f280150336012404783250226023404180150c1a0c9c99d86bd0d6201fc0c68067024e0d0c16e8f0901662a1c53e8a7914f647f43c78818811f048400a819b064a055c08f81e5011a020c0208019064e4cec37386ef0dea009c2f2818d1ae2042425a80cd01ee3c240328480811b1b1c00a405580aa0cda043c03f037d020e9df80148007000c1a340818006205a03fc6bd0d62045203dd0bd1f1a01ec75390d528ea375c0484073824e0092036c6c9181500f61f283f501c1009e0bb8316804b0094873822921dd009601290cb0792433a012c3c50991005601280152a020094013804100d1009e0138327016600f4012801500820064039806d1ae226fc09384c30b2e165406980cf2a02028c046834f01321acc12e406d804a005403680738336005201ec015033600f401280150082017ea808068807b009c19380b3064e010401e805f004a0054036d5010779017e6b89307137d00f619280250af600540a3951b061a09e2013c025002a4bc41938027007a0c940cd8195031a1b0435a831d020a017c0848459061a01b4a8d8a8f05a60502036c91f237e0cdc13f405f864a00f400a80250d8204140cd802725e20c9c0e5806d123e049408f805e80db0284a8d405f83960c9401e8015004a1b0408286b5031a067c0ca802700020c9c0928121096a0cdc16a82e114b211ac19a950104e900f6012802700020054978804100320c9c99d869f064a066c0ca819f031a017c07f810900da04cc03094ed00e6247c01e831f0472134434a864f00fe17bc14f8703087614d411e40738aea1bd400092f10efa359c9ee93df00ca15da036c00125e24fa41ae830d06c9017e00a818d032a066c37886e90dea009c01292f10082006419381cb04d2019c48f82db06ca296408f812108fa03341364027802a0c9c01386f50dd21bc4192819b032a067c0c6805f0396019c0b4826903961bd497882fd060e0b74081950523b617bc327803d00021a7ca76831f04ea1a5414f4067845e0cda02fc015032a099c07f8025002a0104a768068804f0c9c013830705fa0094320831c804f05a400a4025802a4bc4193819b004a0c940ca819f0a6e009c784805f04ce047c0908155096a09ea02fc2fd060e250438c83d705960372013c015033e14dc0128041064e009c6b884c30f0a1792013ca81002a067c29b8325004a4bc402083272676009c4f192cd0e324d5c082868f0da612644f04027802a0094036819f042a)) (q (ReplayFast.packedGroup 6 0x11c19e857081370e34865900300d62f1c22e8702812f010c04d801f21ca025c2c4922d0919025e04b8f8d29b6439a04dc09700563e3204bc059011b0234047c04321ca4aa400f405980b23e349748089a4b2021492c90bd049217fc85682a525d6400a042d0cb0086439400f803080b301643388523071a51f403385ff215a0a9c85e94f10ce60caa02cc1130086439403e90cb003e0164018407d8a5e4aa4033c11320061f7415590bd02a642b2021c4d70085016633a8e552196400c7c690e3055642b42ff9255079e439a021c38f00b23e341c990cb008600c6018824d00b3059c030403186c20934018819f065500c61b0824d21ca0164018839480b33a9c1b090bd20ba02649d3884b00120674871802508761e5c87440318e823fa410180e7049a00c485e800900ce167a018c361004a0674246401fa1963a9c2a983950112212c04287b30fca025c7c6801f0c1a0da442587bb0e921ecc3f291b505be00c41a88291245e026c82e90e103f6023c02c952101f60e842f888050e5a01f405e81d9015d026e8fa922f057a1d9482e401fa19643a40b790e10a2210442f7801f089239540b790e10136050c0a8409b8cea11d49eb8f60812f0224042805f8012067c02f80248113154c1ca90cb01123e3402692eb21d210d48708131012b0dac85690e901270aa485e40898aa60e548658441086e43a4870816f043a42f40878088810b42f40428f8d01120ad487485ff00124e72042d0bd1d4e432c42587b50e661edc414808525d643a2048c12300121742042c04d0ca6218c042819f21c5023e18c884a811b43a4737817481130a9c8564043a17a010c1098088810b1a849dd90e680bf121402f406d829201b2031c10329d9015e17b8fa307d9012e1c7819b009646dc031808525520d3423681a108de063c04681eb00ae0e0411c846109b2467437284ed011e10a4140408f815a1244904824b0736088c1d6408d861e02160d080570a2a0e0402b80630106012c8db819b0109022e85e8089856a43a2042c00900fe021a02bcc570012018c1c6804b236e4f2c00980d70702005c16b8057218a01c480590f321ae3abc01781c880c70224042828303e6022c1f580132796018c040408b8336012c8db92a9002e06a2042c1a10116022402591b7010a1a3c9e592a50a6e4d5c0fb839c810b022c0448183002e290c04283832a7201fc871408b811201dc045846d250a0c1a045d3cb00120e0404484950026139c00b82d721cd0226044804b01160d240df408b871a4f2c2f3804b03424aa48db80090336122c03f87990fd9022602591b7071a0e040dd81cb033646749e584ef0bce022c0d0919d09da4f2c044808d07de09441f9408d815a0e6c00b83ac811300249eb807f002e0b5c87740879f9e44b415a91888107111461d8798810329fc1fc8a8880ff2f6457e84ab15c501ce159854880ab00242cf4021804229941fd89b880a73eb402a8fa7071a3e1c02a80531f4d01561e38ee1078606847d8405380a60e3c73c405380023ecc7d685d707023ea422f92a91ed5005e029832100a601540008017150e07d490a8a79069a1c940938a7b06020a4c0048a8d1502187c33a8038802f014c02a800100fe014c190805300aa13940008a2900e6077400b871314f6002454284cb04aa1e849f6407380a6015439280730cd64a32039c00100a601540398a830e4a049c08a91f703ee1a0453d8a8d0102129c5404081865a0004029805509ca28a40ee80170e264bd40c588090b92020431c807f8c9629e2039c46700ab000402a8a7b0642014a02ac01700aa00044de8073150e10240048a8d0c7a2a0202ac05300fe23940008a8d00e62a1c5458077002e01540db952480ff01dc00b812700a601fca92807300022a2c02981f106ae000454382df002e171453f81ad101a202c421883900122a3416b8b5a80ff29b403b9325018e109a039c053069a0b7c00b800115161c340048a8d08de28a4540861500e626f40ec811b20ed01ce02993d703420ffa00bc05300fe0d3400080731512005c181846d00ff00040298a89002e28a40398a7902522a1c0048a8d00fe0b7c5938a8080ff0004029828f151101ce00080531512005c514800903d2019c54692151516185c837800100a62a241908a7b065a07a490a8a8b00122a3400b8a29002626f445a88b927b601cc53b8a7f0b5e0fec04a8f2680e70d340af849d26dd015603b8061243a014e029801300ee0184a3440539ae200040298055039e1c9c2638d7100aa179c45189be80ab35c44df862700aa01cc2618aeb0f460a12039ccc700ab014c6b889bf0c4e049c000805502da01cc1c6853302b20fc4263407380d201ca02acd7100aa01a404185e100fd01564df8d71024e05942bd8055071a14ac58240839ae2014c4df815900021c3c26340739ae201fc39385e10986014c4df800109f65424a9c807307e101fe0048d71024e17ac52f805500a626fc313800101e6331ca84857b0af2191c9828165071a06f4263854309b211bc1518fef075e15349b6819b07ed01566b889bf0c4e049c8eb85630abe03c497d40539ae2014c0e78727137e4bec0008a7d15162a9454340538012014c6b889bf02b20004059813880a754246638d71137e049c00080190a4217841b98647046e17b40b281c5037a033c02a84c500a6) (q (ReplayFast.packedGroup 6 0x10402a8067071a14ac005801d8d9600a2005c04100aa019c9c181bb08de11b41828727071a2a441f192e70e6e0074005807480830154236846f23ba010202ac02300aa019c02c84450b6a0024299846280eb4b2c033406b888a006a034c0171cea3a7c15782ab1d624efc746404380d601a451c8ae500ea2ac409482e3164e2be402189d103b2046c1bd808480eb01ac572861f00d228e408d804313a2076403b8acd0e16508417687a90f220ae4148807500060c1c5be91d315d901d6236807480ef01d40fa9215008601a451c8ae500d627440ec80030e0a2df4576846100eb2be40348a3900d62b9406288150f5e50845668d3106422af2035c009160101a60048b0100d62b3400b806880d72b942378af9094e010c4e881e106422af43428bb280d311bc57c804300122c0418589d080872a240218acd03e201dc030805900c5010e57281ef00862be42368003267611fc580404383de0bb4265833b000a010a023c38d00d200661c680190782009200cc01900260e4c076801b071a01644309219027e02e403c4019871a01d48ee83310032011c2bc81a100d501d600d838d10c2123490c819d245213f403a8065095e20d43f8844c80eb006c1c68861091a04fc04f8879068a1112034c06900ea0684246407580924772034c02501c60124901406780b201a201cc28100720acc03340058012022403f808b000a01d4255807d1846152a03ec46f08da118414c4075800a022c03f846f01122ba45198ac51392076c236800308ee02346118ae50b16101c03e8da50b4e16a40ed8c990f521fcc3ad88cf08c22b7c123842d267a514c287860f00e90236002807f0116308c074400580fe11bc1908005095628cc5408ab90b221a142368003261e0bc438286a510aa210ca16846115bd001603f846f01122ba44ea8a3d151a02c408d808d08da18ac987822d000a066c79a408d95d201fc2378a3d023602244ea8a8d0162005c680808d08da4c3a046c00503363c8a045c08b15d2127c57b408b8956128c57040078b3e001c09e408980fe01dc009849727ae11b404484ab15ca28cc56280e908ee076c20984a505062b4a044d3d700ee004c5808461053208ac351408588da000a03ec3f9017d01ee28781f88063004c01840738002075202fc4d7277a005c02f806102ce0a2a033c2a9056a3da201cc00500720a9c140405f80c214a4239805e80072a2c0338afb00e6000c55093db15fe0214581858d26e6274c0fa872b0162101c2cf846f14762b9c0ec840115b6034c2e0846104c23334577840f2301000e0338afb00fa2a2c0338afb00e6000c4e9869f094a07d41be40039516019c57d807300f62bfc230846f15de28ec09581d9010a2c0c6118af50d060c840018abe80f7019c57d807b00fb4cec581407b80e62a2c203882b2aa501ce00b8acf00ce2bec039808508de28ec0ed8aff160601ec03e8ae6810b019c99d8afa80fb162c25586d91fad01ee0338afb00e62bfc20383f913a602a456d407380ce2bec99d8b03159e004c4e981df002e2a2c2c8937b18462bd2033c07b159e005c033807313a5019e03d8acf002e019c004836f160501ee5458321064e2afc58186850e12164425486a910ae204403d89d300ee019c51d81dd06bd01ee0f08405268501ce004830b1605019e009840315fd018e19780ec80bf1b1c22d405d8a5e054a02cc01300a901361ae807305d64032023c561088d005629785ff002900d62bc85a10b3a1b0401a404395f2476456640318b6e16d4a3c4023802e006e02c801b003e0e34865802321c610ec01890e88047068400f8023008e4acc801804300b20e3401890e901da01a42b8404780b2007c01890e9008e1824856804d0cfa024a026c047003e017402c801f004600c42b280470c1248ec1ec4047803e01641c680232196328408040318ce251fa011c01f071a432c00d80591f1a2ec422094a721d1007e00f8023011e400c7c6805908a210a42584023803e006c0118031011a3e32018c01b003e008c021805902de14c403d844928ca52c2011cf8d20060ac485e87771f1a01f472a8bb0803f016400f9003004642f401880852195008e0218067008e013c78d80ed012e432a00fc059009a04c497590bd003e025402c401fa5d643a487280430a1e013402c8ea721aa008c224844324fd006e00d8f8d00be007c954801b1f1a017c00f80592006018c85e8085856643a4297818680c7006c7c6805f00c6007a033c13100b1007e87280432196007c042900324b205a45e382790336029c1ec405f80be006c7c6838d256642f480180890f3d017e00d8f8d071a017a00dc01b2006044c3bb80670a5e148c04280091a01019e033801b80b2006c2fe816f0a624aa431686710109006e0218ea7005a43a4954801b0f661cbc00f90e500b20e1c15790d5215a043c304808b197e41748f784490851006e00d90ca812f01a4247405980b2025c801877700863a9c04b9003005e0164874809b21ca02740b480a1055a547c85682790336029a050c09b21ca016487490e100863a9c3b787b90142545486540a1813a018e0b48059012e018c1ec409d80b2025c2bb409b812e01641ec90e100b2025c04d8547013a081c1c6848d065601ac29085790a12180c303814505390276801809d21d1026e874838d219610d4801809b013b) (ReplayFast.packedGroup 5 0x30002003c0038017000a102400d400580022a1a001d33b0006003400b800480074a14001804b08da11bc000933b0342066c7f7862b001612e2001c46d08c24cec0008b47167e2cac5a48b7b0025000600080090006163c003c007008500160018005079a006a002c0070006008478f80430b9e006a001c0031d5e0e3c0024003800600440158014802300140258005201600bc01090f30702006c01f90d700b60fe41614005891a000c0ce800521dd000e00a92a92016000c7ca82b706b2017487b40038022431400a8003071a43ca001c0511f2a000c7578149005a0e0486b8c390e92209403d91b721ed000e0308f9502e20e4c23990c5000601c4a3382b12015005624681a100490026004800c8017005c02581a100160092007c00f1379004e4ef800f81de003c01180130192139a007c05903e6008c25280130506018c04040078042001c2f3400d8b3e001e00e80190bbe003c9548007002a003200cc01f0046004c00c93650889006600f80170031007e00e85b5187601242f5871b0065007600e80090026002c02f80170702331c04c806f0fc601aa00ec3890012002c1c0809900660342007c05f0729001e0059501007213541c68023000e002c00780170099003e02786c70c5602448eb803104e1001e00580390d8e001c00580391522004c363862b0fc21c848eb800f05b2049c09d80690cb600a406d847311d500467ca900b05624312007c00b00890036005804b071e0034965803b071a003c23c8011003e0ed472d8ec2802339c473182b31cd10036295924f0016012c1c09501071e00341c6801d006a009c00840359cc23bfc77c8edb1e06221c03640278096003400e9501076a010400fc52b006900760058ef5203e0f2c1da9021203a1b2c2994011a08e407c15a8f72801b0824006838d001d00360089501070214ac1c6800d006a0072006c20900220e3429592ed001a012c039852b299a3b4c575940e803b016454089bd003a101c1fd8a89187629fa00ed18d22fe10e47e840118412154c002800f005e54041c0800b0022171402b801d003e101c1fc805a803f540400591dd010d0076104800b019601642e2859f0016052c032823508da11bca39801c8023144c017801f002200f402982b72245007e10480ca802352cc9f5881f07f62882007c3810a564bb40078059002214cca84927b08c2005c041801e8023009c29592ed002254040058595006e2c1414540278a564bb4008800f0b3e12b47d186c1004d010681f82b51ee100a678982a71dbd008600b8046803b156401083f9080e0bcc4f9400b80aa0104005806727ae0e34295801c8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35618 : (runProg 6 (evenMask 217) (s35618,get4 s35618 0) p35618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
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
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R Z7207 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2040,Z5903,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z4024 u106 106),(R Z7403 u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1192,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1192,Z1192⟩,⟨Z2319,Z6091,Z2319,Z2319⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),(R Z4300 u86 86),Z7604,(R u65 Z437 65)⟩,⟨(R Z1443 u90 90),(R (R Z5311 u20 20) u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2536 113),Z6210,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),Z6915,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4668 u106 106),(R Z7821 u104 104),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5606,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2743 113),(R Z6395 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3527,Z7080,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,Z7234,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4899,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨Z2986,(R Z6640 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z232 65),Z4080,(R Z7473 u104 104),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R (R Z5220 u20 20) u84 84),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2354,Z6118,Z2354,Z2354⟩,⟨Z3194,(R Z6794 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u78 Z496 78),(R Z4444 u106 106),Z7658,(R u78 Z496 78)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R Z5349 u86 86),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u113 Z2568 113),Z6242,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3295 127),(R Z6957 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4716,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1911,(R Z5736 u106 106),Z1911,Z1911⟩,⟨(R (R Z2804 u86 86) u102 102),Z6444,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3596,Z7101,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R Z7274 u104 104),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R Z4939 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2156,Z6023,Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z6672,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4202 u20 20) u84 84),(R Z7508 u88 88),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5257 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6155,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3218 94),(R Z6856 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z562,Z4512,(R Z7741 u104 104),Z562⟩,⟨(R Z1628 u30 30),(R (R Z5398 u86 86) u106 106),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u49 Z2610 49),Z6298,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,Z7000,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4771 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1934 38),Z5827,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2852 127),Z6539,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3645,Z7133,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z7319 u88 88),(R u65 Z116 65)⟩,⟨Z1130,Z5030,Z1130,Z1130⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6052,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3099,Z6713,Z3099,Z3099⟩⟩,⟨⟨Z377,(R (R Z4244 u20 20) u84 84),(R (R Z7546 u88 88) u104 104),Z377⟩,⟨(R u26 Z1395 26),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2514 49),(R Z6180 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),Z6889,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z603,(R Z4624 u106 106),Z7767,Z603⟩,⟨Z1712,Z5456,Z1712,Z1712⟩,⟨(R u100 Z2679 100),(R Z6362 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3460,Z7035,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),(R Z4794 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z5855,Z2001,Z2001⟩,⟨Z2896,Z6567,Z2896,Z2896⟩,⟨Z3692,Z7171,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7212 u88 88),(R u1 Z18 1)⟩,⟨Z864,Z4881,Z864,Z864⟩,⟨Z2050,Z5939,Z2050,Z2050⟩,⟨(R u113 Z2958 113),Z6615,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4036,(R Z7409 u88 88),(R u100 Z182 100)⟩,⟨Z1202,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1202,Z1202⟩,⟨Z2338,Z6098,Z2338,Z2338⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,Z7629,(R u65 Z447 65)⟩,⟨Z1447,(R Z5316 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6219,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R Z6932 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4680,(R Z7829 u104 104),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5639,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2753,Z6410,Z2753,Z2753⟩,⟨Z3546,(R Z7085 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7249,Z35⟩,⟨Z969,(R (R (R Z4921 u20 20) u84 84) u86 86),Z969,Z969⟩,⟨(R Z2133 u106 106),Z5992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3013 u90 90),(R Z6647 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,Z7488,(R u65 Z239 65)⟩,⟨(R u26 Z1292 26),(R (R Z5239 u20 20) u84 84),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u38 Z2362 38),Z6130,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3201 u30 30),(R Z6800 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4456,Z7665,(R u15 Z518 15)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5365 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2572 113),Z6256,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3299 127),Z6970,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4728,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),Z5742,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2811 63),Z6460,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3616,Z7109,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7279,(R u65 Z67 65)⟩,⟨Z1077,(R (R Z4945 u86 86) u106 106),Z1077,Z1077⟩,⟨Z2189,Z6028,Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6696,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4210 u20 20) u84 84),(R Z7523 u88 88),(R u79 Z335 79)⟩,⟨Z1371,(R (R Z5263 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6162,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3222 94),(R Z6863 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z579,Z4532,Z7747,Z579⟩,⟨(R u94 Z1644 94),(R (R Z5402 u86 86) u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2632 113),Z6316,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,Z7014,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1938 38),Z5834,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2863,Z6546,Z2863,Z2863⟩,⟨Z3661,Z7146,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,Z7354,(R u65 Z127 65)⟩,⟨Z1171,(R Z5038 u106 106),Z1171,Z1171⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6063,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3106,Z6719,Z3106,Z3106⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4252 u20 20) u84 84),(R (R Z7551 u88 88) u104 104),(R Z400 u88 88)⟩,⟨Z1401,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6188,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6898,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4636,(R Z7797 u104 104),(R u108 Z607 108)⟩,⟨(R u100 Z1754 100),Z5460,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2690 100),(R Z6370 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3488,Z7040,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4798 u86 86),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z2019,Z5859,Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6575 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3703,(R Z7181 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7217,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4886 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2086,Z5960,Z2086,Z2086⟩,⟨Z2968,Z6623,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z195 1),Z4046,Z7432,(R u1 Z195 1)⟩,⟨Z1235,(R (R Z5210 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2344,Z6103,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6756,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4348,Z7643,Z455⟩,⟨(R u94 Z1478 94),(R Z5323 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2544 49),Z6226,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z6945,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z706 78),Z4694,Z7838,(R u78 Z706 78)⟩,⟨(R u100 Z1860 100),Z5660,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u38 Z2773 38),Z6416,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3566,(R Z7091 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7254,(R u1 Z39 1)⟩,⟨Z1027,(R (R Z4929 u20 20) u84 84),Z1027,Z1027⟩,⟨Z2142,Z5998,Z2142,Z2142⟩,⟨(R (R Z3017 u90 90) u106 106),Z6659,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u38 Z263 38),Z4110,(R Z7498 u88 88),(R u38 Z263 38)⟩,⟨(R u26 Z1302 26),(R (R Z5244 u20 20) u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u78 Z2378 78),Z6139,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u94 Z3210 94),(R Z6805 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z543 79),Z4472,(R Z7671 u104 104),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5369 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2576 113),Z6272,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3319,Z6978,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4738,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1926 38),Z5750,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2834 127),Z6472,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,Z7114,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7290,(R u65 Z71 65)⟩,⟨Z1083,(R Z4951 u86 86),Z1083,Z1083⟩,⟨(R u108 Z2217 108),Z6034,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z6703,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R Z7529 u88 88),(R u79 Z344 79)⟩,⟨Z1382,(R (R Z5267 u20 20) u84 84),Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z6167,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z6873,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4540,(R Z7752 u104 104),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6343,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7019 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4781 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1942 38),(R Z5840 u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2872,Z6556,Z2872,Z2872⟩,⟨Z3672,(R Z7155 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,(R Z3986 u86 86),(R Z7381 u104 104),Z139⟩,⟨(R Z1179 u88 88),Z5047,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2287 108),Z6071,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3111 108),Z6730,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4266 u86 86),(R Z7563 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1410 26),(R (R Z5302 u20 20) u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2528 113),Z6199,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6903 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4644,(R Z7802 u104 104),(R u108 Z611 108)⟩,⟨(R Z1787 u36 36),(R Z5481 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6376 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z7045,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z792 79),Z4836,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2027 u104 104),Z5864,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),Z6587,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3718,(R Z7195 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z7228,(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z4891,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z5970,Z2105,Z2105⟩,⟨Z2979,Z6628,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4060 u86 86),Z7466,(R u65 Z221 65)⟩,⟨Z1277,(R (R Z5216 u20 20) u84 84),Z1277,Z1277⟩,⟨Z2349,Z6110,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6763,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4360,Z7648,(R u26 Z473 26)⟩,⟨(R u94 Z1482 94),(R Z5341 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2548 49),Z6231,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R Z6951 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4708,Z7852,(R u94 (R u78 Z713 78) 94)⟩,⟨(R u38 Z1873 38),Z5729,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2800 u102 102),Z6438,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3579,Z7095,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R Z7265 u104 104),(R u1 Z43 1)⟩,⟨Z1048,(R (R Z4934 u20 20) u84 84),Z1048,Z1048⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z6667,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7503 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3214,(R Z6841 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z551 79),Z4500,Z7684,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5390 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),Z6290,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z6994 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),Z4748,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1930 38),(R Z5819 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2846 127),Z6492,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3639,Z7128,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7308 u88 88),(R u1 Z91 1)⟩,⟨Z1092,Z4989,Z1092,Z1092⟩,⟨(R u108 Z2225 108),Z6044,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3094 u44 44),Z6708,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z365,(R (R Z4236 u20 20) u84 84),(R (R Z7539 u88 88) u104 104),Z365⟩,⟨Z1390,(R (R Z5289 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2504 u104 104),Z6174,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3238 63),Z6883,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z599,Z4550,Z7758,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5415 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6350 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3433,Z7026,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z763 15),(R Z4787 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1948 38),(R Z5848 u106 106),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2880,Z6562,Z2880,Z2880⟩,⟨Z3684,Z7162,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4002,(R Z7398 u88 88),(R Z163 u36 36)⟩,⟨Z1185,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1185,Z1185⟩,⟨Z2300,Z6079,Z2300,Z2300⟩,⟨Z3115,Z6736,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4288 u86 86) u106 106),(R Z7571 u104 104),(R u1 Z414 1)⟩,⟨Z1430,(R (R Z5307 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u113 Z2532 113),Z6204,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z6908,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4656 u106 106),Z7814,(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),(R Z5492 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),(R Z6388 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,Z7051,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4855,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z2033 38),Z5879,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2940 113),Z6595,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3733,(R Z7202 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R (R Z7208 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4877,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2044 38),Z5907,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2953 113),(R Z6603 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4028,(R (R Z7404 u88 88) u104 104),(R u100 Z174 100)⟩,⟨Z1196,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1196,Z1196⟩,⟨Z2326,Z6092,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6744,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u86 86),Z7611,(R u65 Z440 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5312 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2537 113),Z6211,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z6916,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4672 u106 106),(R Z7822 u104 104),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u100 Z1847 100),Z5628,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),(R Z6398 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7081,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7235,(R u65 Z31 65)⟩,⟨(R Z965 u84 84),Z4901,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2122,Z5984,Z2122,Z2122⟩,⟨Z2992,(R Z6642 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),Z4092,Z7477,(R u65 Z233 65)⟩,⟨Z1287,(R (R Z5221 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u38 Z2356 38),Z6120,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3198,(R Z6796 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4448,Z7659,(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1530 94),(R Z5350 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2569 113),Z6244,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z6958 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4718,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1912,(R Z5737 u106 106),Z1912,Z1912⟩,⟨(R (R Z2805 u86 86) u102 102),Z6446,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3613,Z7105,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R Z7275 u104 104),(R u65 Z64 65)⟩,⟨(R Z1072 u86 86),(R Z4940 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2157 u44 44),Z6024,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3056 127),Z6691,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4204 u20 20) u84 84),(R Z7509 u88 88),(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5260 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6156,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3219 94),Z6857,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z565,Z4522,Z7742,Z565⟩,⟨(R Z1629 u30 30),(R (R Z5399 u86 86) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z6302,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R Z7009 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4772 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1935 38),Z5828,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2855,Z6540,Z2855,Z2855⟩,⟨Z3647,Z7136,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7331,(R u65 Z117 65)⟩,⟨Z1153,Z5032,Z1153,Z1153⟩,⟨(R u108 Z2274 108),Z6054,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),Z6714,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z378,(R (R Z4246 u20 20) u84 84),(R (R Z7548 u88 88) u104 104),Z378⟩,⟨(R u26 Z1397 26),(R (R (R Z5294 u20 20) u84 84) u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2515 49),Z6182,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6891,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4628,Z7768,(R u108 Z604 108)⟩,⟨(R u38 Z1729 38),(R Z5457 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2684,(R Z6363 u88 88),Z2684,Z2684⟩,⟨Z3462,Z7036,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z768 15),(R Z4795 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,Z5856,Z2002,Z2002⟩,⟨(R Z2906 u104 104),Z6568,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3694,Z7172,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7213 u88 88),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R Z4883 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2055 u36 36),Z5956,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2961,Z6616,Z2961,Z2961⟩⟩,⟨⟨(R u100 Z185 100),Z4038,(R Z7410 u88 88),(R u100 Z185 100)⟩,⟨(R Z1204 u20 20),(R (R (R Z5206 u20 20) u84 84) u86 86),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2340,Z6099,Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z6749,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,Z7630,(R u65 Z449 65)⟩,⟨(R Z1469 u30 30),(R Z5319 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2541,Z6220,Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z6934,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u78 Z702 78),Z4684,(R Z7830 u104 104),(R u78 Z702 78)⟩,⟨(R u100 Z1854 100),Z5643,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u38 Z2767 38),Z6411,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3547,(R Z7087 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7250 u104 104),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4922 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z5994,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6648 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z244,Z4104,(R Z7489 u88 88),Z244⟩,⟨(R u26 Z1296 26),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2365 38),Z6132,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3202 u30 30),(R Z6802 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4458,(R Z7667 u104 104),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5366 u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z6260,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3300 127),Z6972,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1922 u102 102),Z5743,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6466 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,Z7110,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7282,(R u65 Z68 65)⟩,⟨Z1079,(R Z4948 u86 86),Z1079,Z1079⟩,⟨Z2203,Z6030,Z2203,Z2203⟩,⟨(R u127 Z3063 127),Z6699,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4212 u20 20) u84 84),(R (R Z7524 u88 88) u104 104),(R u79 Z340 79)⟩,⟨Z1375,(R (R Z5264 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2454,Z6163,Z2454,Z2454⟩,⟨(R u94 Z3223 94),(R Z6865 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4534,(R Z7748 u104 104),(R Z588 u44 44)⟩,⟨(R u94 Z1645 94),(R Z5404 u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2633 113),(R Z6323 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z7015,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4778 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1939 38),Z5835,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2866,Z6547,Z2866,Z2866⟩,⟨Z3665,Z7151,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R Z7355 u104 104),(R u65 Z128 65)⟩,⟨Z1174,Z5042,Z1174,Z1174⟩,⟨(R u108 Z2278 108),Z6064,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),(R Z6724 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4254 u86 86),(R Z7553 u88 88),(R Z401 u104 104)⟩,⟨Z1404,(R (R Z5299 u20 20) u84 84),Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z6194,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6899,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z608,Z4638,(R Z7799 u104 104),Z608⟩,⟨(R (R Z1763 u102 102) u106 106),Z5461,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2695 u84 84),(R Z6372 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4802,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z2022,Z5860,Z2022,Z2022⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6576 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3710,(R Z7188 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7218,(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4887 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2087,Z5963,Z2087,Z2087⟩,⟨(R u26 Z2969 26),Z6624,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4054 u20 20) u84 84),Z7433,(R u1 Z200 1)⟩,⟨(R u26 Z1236 26),(R (R Z5211 u20 20) u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2345,Z6104,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z6757 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4352,Z7644,Z459⟩,⟨(R u94 Z1479 94),(R Z5324 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),Z6227,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R Z6946 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4696,Z7839,(R u94 (R u78 Z707 78) 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5688 u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2775,(R Z6423 u104 104),Z2775,Z2775⟩,⟨Z3572,(R Z7092 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,Z7255,(R u1 Z40 1)⟩,⟨Z1038,(R (R (R Z4930 u20 20) u84 84) u106 106),Z1038,Z1038⟩,⟨Z2143,(R Z6003 u104 104),Z2143,Z2143⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨(R Z268 u14 14),Z4112,(R Z7499 u88 88),(R Z268 u14 14)⟩,⟨(R u26 Z1303 26),(R (R Z5245 u20 20) u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u78 Z2384 78),Z6140,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3211,Z6815,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z544 79),Z4484,(R Z7672 u104 104),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5370 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2577 113),Z6280,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3320,Z6980,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4740,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1927 38),Z5751,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2837 127),Z6480,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,Z7115,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3875,Z7292,Z87⟩,⟨Z1086,Z4955,Z1086,Z1086⟩,⟨(R u108 Z2218 108),Z6035,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6704,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7530 u88 88),(R u79 Z346 79)⟩,⟨Z1387,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1387,Z1387⟩,⟨Z2478,Z6168,Z2478,Z2478⟩,⟨(R u63 Z3234 63),Z6880,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z593,Z4542,(R Z7753 u104 104),Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5412 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6344,Z2647,Z2647⟩,⟨Z3399,(R Z7020 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4782 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1943 38),(R Z5841 u106 106),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2875,Z6558,Z2875,Z2875⟩,⟨Z3675,(R Z7156 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z3988 u86 86),(R Z7382 u104 104),Z141⟩,⟨(R Z1180 u88 88),Z5051,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6072,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3112,Z6731,Z3112,Z3112⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4270 u86 86),(R Z7564 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,(R (R Z5304 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u113 Z2529 113),Z6200,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6904,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,Z4646,Z7804,Z612⟩,⟨(R Z1788 u36 36),Z5486,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6380 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7046 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z793 79),Z4851,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2028 u104 104),Z5869,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),Z6588,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z7229,(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z4894,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,(R Z5974 u88 88),Z2107,Z2107⟩,⟨(R u26 Z2980 26),(R Z6631 u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4064,Z7467,(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),(R (R Z5217 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2350 38),(R Z6114 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3166 127),(R Z6779 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4364,Z7650,(R u26 Z475 26)⟩,⟨Z1491,(R (R Z5345 u86 86) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2549 49),Z6232,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4710,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1887,(R Z5732 u106 106),Z1887,Z1887⟩,⟨(R Z2801 u86 86),Z6440,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3589,Z7097,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7268,(R u1 Z44 1)⟩,⟨Z1063,(R (R Z4935 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2153,Z6016,Z2153,Z2153⟩,⟨(R u127 Z3045 127),Z6668,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,(R (R (R Z4192 u20 20) u84 84) u86 86),(R Z7504 u88 88),Z300⟩,⟨(R (R u26 Z1314 26) u30 30),(R (R Z5254 u20 20) u84 84),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z6842,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z555 79),Z4504,Z7685,(R u79 Z555 79)⟩,⟨Z1606,(R Z5393 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3327,Z6997,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),Z4749,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1931 38),(R Z5820 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2847 127),Z6535,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3641,Z7129,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z7312 u88 88),(R u1 Z92 1)⟩,⟨Z1095,Z5008,Z1095,Z1095⟩,⟨Z2229,(R Z6046 u88 88),Z2229,Z2229⟩,⟨(R Z3095 u44 44),Z6710,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z366,(R (R Z4238 u20 20) u84 84),(R Z7542 u88 88),Z366⟩,⟨Z1392,(R (R Z5290 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z6176,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z6884,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4552,Z7764,(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6352 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3434,Z7032,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z764 15),(R Z4788 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,(R Z5850 u106 106),Z1977,Z1977⟩,⟨Z2883,Z6563,Z2883,Z2883⟩,⟨Z3686,Z7168,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4006,(R Z7399 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1186,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1186,Z1186⟩,⟨Z2313,Z6080,Z2313,Z2313⟩,⟨(R u108 Z3116 108),Z6738,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u86 86),Z7576,(R u1 Z415 1)⟩,⟨Z1439,(R (R Z5308 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u113 Z2533 113),(R Z6206 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z6909,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4658 u106 106),Z7817,(R Z643 u14 14)⟩,⟨(R u100 Z1800 100),Z5504,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),(R Z6390 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,Z7052,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4856,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2034 38),Z5883,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2943 113),Z6596,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3735,(R Z7203 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R Z7209 u88 88),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4878,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2045 38),Z5915,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2955 113),(R Z6604 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u100 Z176 100),Z4032,(R Z7407 u88 88),(R u100 Z176 100)⟩,⟨Z1197,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1197,Z1197⟩,⟨Z2329,Z6095,Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z6745,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u86 86),(R Z7617 u104 104),(R u65 Z441 65)⟩,⟨(R Z1445 u84 84),(R Z5314 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2538 113),Z6212,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6922,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4676,(R Z7827 u104 104),(R u79 Z656 79)⟩,⟨(R u100 Z1848 100),(R Z5634 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z6400 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,(R Z7082 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7236,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4902,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2130 u106 106),Z5990,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3002,(R Z6643 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z237 65),(R Z4096 u106 106),Z7484,(R u65 Z237 65)⟩,⟨(R u26 Z1290 26),(R (R Z5235 u20 20) u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u38 Z2359 38),Z6123,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3199 u30 30),(R Z6798 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z512,Z4452,(R Z7660 u104 104),Z512⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5356 u86 86) u106 106),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u113 Z2570 113),Z6246,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3297 127),Z6968,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4720,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),Z5738,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6448,Z2806,Z2806⟩,⟨Z3614,Z7106,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R Z7276 u104 104),(R u65 Z65 65)⟩,⟨(R Z1074 u86 86),(R Z4941 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2159 u44 44),Z6026,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3057 127),Z6692,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4206 u20 20) u84 84),(R Z7510 u88 88),(R u79 Z331 79)⟩,⟨Z1369,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6159,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3220,Z6861,Z3220,Z3220⟩⟩,⟨⟨Z567,Z4524,Z7744,Z567⟩,⟨(R Z1630 u30 30),(R (R Z5400 u86 86) u106 106),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4773 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1936 38),Z5832,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2859,(R Z6543 u104 104),Z2859,Z2859⟩,⟨Z3649,Z7139,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7333,(R u65 Z118 65)⟩,⟨Z1167,Z5033,Z1167,Z1167⟩,⟨(R u108 Z2275 108),Z6056,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3101,Z6716,Z3101,Z3101⟩⟩,⟨⟨Z380,(R (R Z4248 u20 20) u84 84),(R (R Z7549 u88 88) u104 104),Z380⟩,⟨(R u26 Z1398 26),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2516 49),Z6184,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3248 127),Z6895,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z605,Z4632,(R Z7778 u104 104),Z605⟩,⟨(R u38 Z1730 38),Z5458,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u100 Z2685 100),(R Z6364 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3465,Z7038,Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4796 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z2015,Z5857,Z2015,Z2015⟩,⟨(R Z2907 u88 88),Z6571,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3697,(R Z7174 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7214 u88 88),(R u65 Z20 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4884 u106 106),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2965,Z6619,Z2965,Z2965⟩⟩,⟨⟨(R Z188 u84 84),Z4040,Z7424,(R Z188 u84 84)⟩,⟨(R Z1205 u20 20),(R (R (R Z5207 u20 20) u84 84) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R Z6750 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4340,Z7631,(R u65 Z450 65)⟩,⟨(R Z1470 u30 30),(R (R Z5320 u86 86) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z6222,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z6939 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4688,(R Z7831 u104 104),(R u94 (R u78 Z703 78) 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5647,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2768,Z6412,Z2768,Z2768⟩,⟨Z3553,(R (R Z7088 u88 88) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7251,(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4924 u20 20) u84 84),Z1025,Z1025⟩,⟨Z2135,Z5995,Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6651 u104 104),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z247,Z4106,(R (R Z7494 u88 88) u104 104),Z247⟩,⟨(R u26 Z1297 26),(R (R Z5241 u20 20) u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2371 u14 14),Z6135,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨(R Z3203 u30 30),(R Z6803 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R Z7669 u104 104),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5367 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),Z6264,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,Z6974,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4734 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,Z5744,Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6467 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,(R Z7111 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7288,(R u65 Z69 65)⟩,⟨Z1080,(R Z4949 u86 86),Z1080,Z1080⟩,⟨(R Z2212 u44 44),Z6031,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4224 u20 20) u84 84),(R Z7525 u88 88),(R u79 Z341 79)⟩,⟨Z1376,(R (R Z5265 u20 20) u84 84),Z1376,Z1376⟩,⟨(R Z2475 u44 44),Z6164,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3224,(R Z6867 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R Z589 u44 44),Z4536,(R Z7750 u104 104),(R Z589 u44 44)⟩,⟨(R Z1657 u88 88),(R Z5405 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2634 113),Z6335,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z7016 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4779 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1940 38),(R Z5838 u106 106),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2870,Z6548,Z2870,Z2870⟩,⟨Z3670,(R Z7152 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3982 u20 20) u84 84),(R Z7370 u104 104),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),Z5043,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6067,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3108,Z6727,Z3108,Z3108⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4262 u86 86),(R Z7556 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1406 26),(R (R Z5300 u20 20) u84 84),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2526 113),Z6195,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6900,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4640,(R Z7800 u104 104),(R u108 Z609 108)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨Z2700,(R (R Z6374 u88 88) u104 104),Z2700,Z2700⟩,⟨Z3491,Z7043,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z789 79),Z4810,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2024 u104 104),Z5862,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6579,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3713,Z7189,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7220 u104 104),(R u65 Z24 65)⟩,⟨Z917,(R Z4888 u106 106),Z917,Z917⟩,⟨Z2095,Z5964,Z2095,Z2095⟩,⟨Z2977,Z6626,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4056 u20 20) u84 84),(R Z7446 u104 104),(R u1 Z212 1)⟩,⟨Z1261,(R (R Z5214 u20 20) u84 84),Z1261,Z1261⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6760,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4354,(R Z7645 u104 104),(R u26 Z462 26)⟩,⟨(R u94 Z1480 94),(R Z5325 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),Z6228,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6947 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4700,Z7842,(R u94 (R u78 Z709 78) 94)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5725 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2781,Z6434,Z2781,Z2781⟩,⟨Z3575,(R Z7093 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,Z7256,(R u1 Z41 1)⟩,⟨Z1039,(R (R Z4931 u20 20) u84 84),Z1039,Z1039⟩,⟨Z2144,Z6006,Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6663,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u78 Z275 78),(R (R (R Z4189 u20 20) u84 84) u86 86),(R Z7500 u88 88),(R u78 Z275 78)⟩,⟨(R u26 Z1304 26),(R (R Z5246 u20 20) u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u78 Z2390 78),(R Z6143 u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u94 Z3212 94),Z6817,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4488 u106 106),Z7677,(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5371 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2593,Z6284,Z2593,Z2593⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z739 15),Z4743,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1928 38),(R Z5817 u106 106),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2840 127),Z6488,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,Z7116,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7293 u88 88),Z88⟩,⟨Z1088,Z4980,Z1088,Z1088⟩,⟨(R u108 Z2219 108),Z6036,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),Z6706,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z349,(R (R Z4230 u20 20) u84 84),(R (R Z7532 u88 88) u104 104),Z349⟩,⟨Z1388,(R (R Z5287 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2479 u44 44),Z6170,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3235 63),Z6881,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z594,Z4544,Z7755,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5413 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6346,Z2652,Z2652⟩,⟨Z3420,(R Z7021 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4783 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1944 38),(R Z5843 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2877,Z6559,Z2877,Z2877⟩,⟨Z3680,(R Z7157 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z146,Z3992,Z7394,Z146⟩,⟨Z1181,Z5054,Z1181,Z1181⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6075 u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3113 108),(R Z6734 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z406,(R Z4272 u86 86),(R Z7565 u88 88),Z406⟩,⟨Z1426,(R (R Z5305 u20 20) u84 84),Z1426,Z1426⟩,⟨(R u113 Z2530 113),Z6202,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6905,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4648,Z7807,Z618⟩,⟨(R Z1789 u36 36),(R Z5489 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),(R Z6386 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z7047,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z794 79),(R Z4852 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2029,Z5870,Z2029,Z2029⟩,⟨(R u49 Z2929 49),Z6591,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3722,Z7200,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,Z7230,(R u65 Z28 65)⟩,⟨Z960,Z4895,Z960,Z960⟩,⟨Z2108,(R Z5976 u88 88),Z2108,Z2108⟩,⟨(R u26 Z2981 26),(R Z6632 u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z226 65),Z4072,(R Z7471 u104 104),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R (R Z5218 u20 20) u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,(R Z6115 u88 88),Z2351,Z2351⟩,⟨Z3175,Z6791,Z3175,Z3175⟩⟩,⟨⟨(R Z481 u14 14),Z4428,Z7651,(R Z481 u14 14)⟩,⟨Z1492,(R Z5346 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2550 49),Z6236,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R Z6955 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4712,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1891,(R Z5734 u106 106),Z1891,Z1891⟩,⟨(R (R Z2802 u86 86) u102 102),Z6442,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3591,Z7098,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7270,(R u1 Z45 1)⟩,⟨Z1064,(R (R Z4936 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2154,Z6019,Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z6670,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4194 u20 20) u84 84),(R (R Z7505 u88 88) u104 104),(R u15 Z308 15)⟩,⟨Z1341,(R (R Z5255 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3216 94),Z6847,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4508,Z7733,(R u79 Z556 79)⟩,⟨Z1623,(R Z5394 u86 86),Z1623,Z1623⟩,⟨(R u49 Z2597 49),(R Z6294 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3328,Z6998,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1932 38),Z5824,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2849 127),Z6536,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,(R Z7130 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R (R Z7313 u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R Z1097 u30 30),Z5009,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2231,(R Z6048 u88 88),Z2231,Z2231⟩,⟨(R Z3096 u44 44),Z6711,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z369,(R (R Z4240 u20 20) u84 84),(R Z7544 u88 88),Z369⟩,⟨Z1393,(R (R Z5291 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z6178 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6886,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4621 u106 106),Z7765,(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6354 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3437,Z7033,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z765 15),(R Z4791 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,(R Z5851 u106 106),Z1978,Z1978⟩,⟨Z2884,Z6564,Z2884,Z2884⟩,⟨Z3689,Z7169,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4008,(R Z7401 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨Z1190,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1190,Z1190⟩,⟨Z2314,Z6087,Z2314,Z2314⟩,⟨(R u108 Z3117 108),Z6740,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4296 u86 86),Z7577,(R u1 Z426 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5309 u20 20) u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2534 113),(R Z6207 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z6910 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4660 u106 106),(R Z7819 u104 104),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R Z6391 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7054 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4857,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2038,Z5886,Z2038,Z2038⟩,⟨(R u113 Z2946 113),Z6598,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3737,(R Z7205 u88 88),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7211 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2046 38),Z5918,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2956 113),Z6608,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4034,(R Z7408 u88 88),(R u100 Z180 100)⟩,⟨Z1198,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1198,Z1198⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨(R u63 Z3137 63),Z6746,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u86 86),Z7622,(R u65 Z446 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5315 u86 86),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2539 113),Z6218,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R Z6925 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4678,(R Z7828 u104 104),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5638,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2750,Z6402,Z2750,Z2750⟩,⟨Z3542,(R Z7083 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7237,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4903,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2131 u106 106),Z5991,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6644 u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),Z4098,Z7485,(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),(R (R Z5236 u20 20) u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2360,Z6124,Z2360,Z2360⟩,⟨(R Z3200 u30 30),(R (R Z6799 u88 88) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z513 15),Z4454,Z7663,(R u15 Z513 15)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R Z5361 u86 86),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨(R u113 Z2571 113),Z6248,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3298 127),Z6969,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),Z5740,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6456,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3615,Z7108,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R Z7277 u104 104),(R u65 Z66 65)⟩,⟨Z1075,(R Z4944 u86 86),Z1075,Z1075⟩,⟨(R Z2162 u44 44),Z6027,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),Z6695,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4208 u20 20) u84 84),(R Z7511 u88 88),(R u79 Z334 79)⟩,⟨Z1370,(R (R Z5262 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6160,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3221 94),Z6862,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z576,(R Z4528 u106 106),Z7746,Z576⟩,⟨Z1631,(R (R Z5401 u86 86) u106 106),Z1631,Z1631⟩,⟨(R u113 Z2624 113),Z6311,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7012,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4776 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1937 38),Z5833,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2860,(R Z6544 u104 104),Z2860,Z2860⟩,⟨Z3651,Z7144,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3907 u20 20) u84 84),(R Z7336 u104 104),(R u65 Z126 65)⟩,⟨Z1168,(R Z5036 u106 106),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6062,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3105 108),Z6718,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z390,(R (R Z4250 u20 20) u84 84),(R (R Z7550 u88 88) u104 104),Z390⟩,⟨Z1400,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1400,Z1400⟩,⟨(R u49 Z2517 49),Z6186,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3249 127),Z6897,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4634,Z7793,(R u108 Z606 108)⟩,⟨(R Z1736 u36 36),Z5459,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2687 100),(R Z6368 u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,(R Z7039 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4797 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u104 104),Z6572,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3699,Z7176,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z7215,(R u65 Z21 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4885 u106 106),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2084,Z5959,Z2084,Z2084⟩,⟨Z2966,Z6620,Z2966,Z2966⟩⟩,⟨⟨Z194,Z4044,(R Z7427 u104 104),Z194⟩,⟨(R Z1208 u20 20),(R (R Z5209 u20 20) u84 84),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2343,Z6102,Z2343,Z2343⟩,⟨(R u127 Z3153 127),Z6751,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4344 u106 106),Z7632,(R u65 Z452 65)⟩,⟨(R Z1471 u30 30),(R Z5321 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),Z6223,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z6944,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4692,(R Z7832 u104 104),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5650,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u38 Z2769 38),Z6414,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3564,(R Z7089 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,Z7253,(R u1 Z38 1)⟩,⟨Z1026,(R (R Z4926 u20 20) u84 84),Z1026,Z1026⟩,⟨Z2141,Z5996,Z2141,Z2141⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6652 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z250,Z4108,(R Z7497 u88 88),Z250⟩,⟨(R u26 Z1298 26),(R (R Z5243 u20 20) u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2377,Z6136,Z2377,Z2377⟩,⟨Z3208,(R Z6804 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4470,(R Z7670 u104 104),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5368 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z6268 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z6975 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4735 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1925 38),Z5747,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2826 63),(R Z6468 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z7112,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7289,(R u65 Z70 65)⟩,⟨Z1082,(R Z4950 u86 86),Z1082,Z1082⟩,⟨(R Z2214 u44 44),Z6032,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6702,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4225 u20 20) u84 84) u106 106),(R Z7527 u88 88),(R u79 Z343 79)⟩,⟨Z1377,(R (R Z5266 u20 20) u84 84),Z1377,Z1377⟩,⟨(R Z2476 u44 44),Z6166,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3232 63),(R Z6868 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4538,(R Z7751 u104 104),(R Z590 u44 44)⟩,⟨Z1659,(R Z5408 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2635 113),Z6336,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7018 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4780 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1941 38),(R Z5839 u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2871,Z6555,Z2871,Z2871⟩,⟨Z3671,(R Z7154 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3984 u20 20) u84 84),(R Z7380 u104 104),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z5046,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6068,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3109 108),Z6729,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4264 u86 86),(R Z7562 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1407 26),(R (R Z5301 u20 20) u84 84),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2527 113),Z6196,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z6902,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4642,(R Z7801 u104 104),(R u108 Z610 108)⟩,⟨(R Z1786 u36 36),Z5463,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z7044,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z790 79),Z4834,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2025 u104 104),Z5863,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6580,Z2912,Z2912⟩,⟨Z3716,Z7190,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7226,(R u65 Z25 65)⟩,⟨Z935,Z4890,Z935,Z935⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨(R u26 Z2978 26),Z6627,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4058 u86 86),Z7452,(R u1 Z213 1)⟩,⟨Z1273,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1273,Z1273⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6762,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4356,Z7646,(R u26 Z469 26)⟩,⟨(R u94 Z1481 94),(R Z5326 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2547 49),Z6230,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R Z6949 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4704,Z7851,(R u94 (R u78 Z711 78) 94)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨Z2790,Z6436,Z2790,Z2790⟩,⟨Z3578,(R Z7094 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,Z7264,(R u1 Z42 1)⟩,⟨Z1046,(R (R Z4933 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6664,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z7502 u88 88),(R u78 Z284 78)⟩,⟨(R u26 Z1308 26),(R (R Z5247 u20 20) u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6144 u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u94 Z3213 94),(R Z6822 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4498,Z7683,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6288,Z2594,Z2594⟩,⟨Z3324,Z6993,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1929 38),(R Z5818 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2841 127),Z6490,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3637,Z7117,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z7307 u88 88),(R u1 Z89 1)⟩,⟨Z1089,Z4988,Z1089,Z1089⟩,⟨(R u108 Z2224 108),Z6040,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3093,Z6707,Z3093,Z3093⟩⟩,⟨⟨Z353,(R (R Z4232 u20 20) u84 84),(R Z7537 u88 88),Z353⟩,⟨Z1389,(R (R Z5288 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u108 Z2492 108),Z6172,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3237 63),Z6882,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4548,Z7757,(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5414 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6348,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3432,Z7023,Z3432,Z3432⟩⟩,⟨⟨Z758,(R Z4784 u86 86),Z758,Z758⟩,⟨(R u38 Z1945 38),(R Z5847 u106 106),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2878,Z6560,Z2878,Z2878⟩,⟨Z3682,Z7159,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4000,Z7397,(R Z162 u20 20)⟩,⟨Z1184,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1184,Z1184⟩,⟨Z2295,(R Z6076 u104 104),Z2295,Z2295⟩,⟨(R u108 Z3114 108),Z6735,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4282 u86 86),(R Z7566 u88 88),(R u1 Z411 1)⟩,⟨Z1427,(R (R Z5306 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z6203,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6907,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4652 u106 106),Z7813,(R u15 Z633 15)⟩,⟨(R u100 Z1796 100),(R Z5490 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),(R Z6387 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩,⟨⟨Z811,Z4853,Z811,Z811⟩,⟨(R u38 Z2032 38),Z5872,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2932 49),Z6592,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3724,Z7201,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7231 u104 104),(R u65 Z29 65)⟩,⟨Z961,Z4898,Z961,Z961⟩,⟨Z2109,Z5978,Z2109,Z2109⟩,⟨(R u26 Z2984 26),(R Z6639 u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,(R Z7472 u104 104),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),(R (R Z5219 u20 20) u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2353 38),(R Z6116 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3177,(R Z6793 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u78 Z486 78),Z4440,Z7654,(R u78 Z486 78)⟩,⟨Z1499,(R Z5348 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z6240 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3294 127),(R Z6956 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4714,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨Z1897,(R Z5735 u106 106),Z1897,Z1897⟩,⟨(R (R Z2803 u86 86) u102 102),Z6443,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3595,(R Z7100 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7271,(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),(R Z4937 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2155,Z6022,Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z6671,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4196 u20 20) u84 84),(R Z7506 u88 88),(R u15 Z309 15)⟩,⟨Z1343,(R (R Z5256 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6154,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3217,Z6855,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z557 79),Z4510,Z7740,(R u79 Z557 79)⟩,⟨(R Z1627 u30 30),(R (R Z5397 u86 86) u106 106),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6296 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,Z6999,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4769 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1933 38),Z5826,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2850 127),Z6538,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3644,Z7131,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7318 u88 88),(R u65 Z115 65)⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R Z3097 u44 44),Z6712,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z372,(R (R Z4242 u20 20) u84 84),(R Z7545 u88 88),Z372⟩,⟨Z1394,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z6179 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3242 63),(R Z6887 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z602,(R Z4622 u106 106),Z7766,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5450,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,(R Z6356 u88 88),Z2678,Z2678⟩,⟨Z3445,Z7034,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4792 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨Z2886,Z6566,Z2886,Z2886⟩,⟨Z3691,Z7170,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4018,(R Z7402 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨Z1191,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1191,Z1191⟩,⟨Z2318,Z6088,Z2318,Z2318⟩,⟨Z3119,(R Z6741 u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u86 86),Z7596,(R u65 Z434 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5310 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2535 113),(R Z6208 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),Z6914,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4664 u106 106),(R Z7820 u104 104),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1817,Z5508,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6394 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,(R Z7068 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4858,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2039,Z5890,Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z6599,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3738,(R Z7206 u88 88),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35618 ok35618)
