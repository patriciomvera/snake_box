import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s27910 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138549404860456) (lf 972868784883204134) (lf 90119)) (node (lf 11745452175) (lf 8855301932278463594524) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 134153237331980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753864687800) (lf 7305793433487435923464) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 2885787659) (lf 1135017070347386952) (lf 9002956965054864048184) (lf 2885787659)) (node (lf 3825655849) (lf 1135030259721961512) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439131) (lf 1004410480183771174) (lf 121510733439131) (lf 121510733439131)) (node (lf 8657969217) (lf 97863514603532) (lf 8657969217) (lf 8657969217))) (node (node (lf 31337759285257) (lf 8855220860888101011472) (lf 8117513259410799607882) (lf 31337759285257)) (node (lf 125907571875973) (lf 8855401031261475225664) (lf 125907571875973) (lf 125907571875973)) (node (lf 942183) (lf 990899676537126980) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 7231925398996240449556) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 837769590141796376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614469) (lf 129755190755423) (lf 614469) (lf 614469)) (node (lf 16175177963) (lf 990866690986311688) (lf 16175177963) (lf 16175177963)) (node (lf 878307490117713936) (lf 882803388063301668) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 7158066364012550996100) (lf 1135002774548742190) (lf 972868785957175334) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 1080949679992766492) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 1004413777510744084) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329366109) (lf 8707773004689676255240) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745239183) (lf 138551552344148) (lf 909835981346619452) (lf 11745239183)) (node (lf 102816351084699) (lf 900819986669961270) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 891817741525762098) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 129749620326412) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 7600959357463881646096) (lf 12550627475) (lf 12550627475)) (node (lf 118211393151111) (lf 8043744296414825070664) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 108858631249990) (lf 1990851) (lf 1990851)) (node (lf 3359063) (lf 882786895388966932) (lf 3359063) (lf 3359063))) (node (node (lf 15101075617) (lf 1080969471201902616) (lf 15101075617) (lf 15101075617)) (node (lf 7315628101) (lf 891787499385962504) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 747672307484622856) (lf 16040911023) (lf 16040911023)) (node (lf 107214061027352) (lf 120952453562404) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 1105927) (lf 927843788759089210) (lf 990889780730888242) (lf 1105927)) (node (lf 4094058517) (lf 1080963973643681832) (lf 4094058517) (lf 4094058517)) (node (lf 135804116164807) (lf 105015708942372) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 828743699054886924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570453523) (lf 864770297587499024) (lf 129749620686908) (lf 5570453523)) (node (lf 8389140541) (lf 8265006138411358617658) (lf 8389140541) (lf 8389140541)) (node (lf 139103322218715) (lf 1004413779926663224) (lf 139103322218715) (lf 139103322218715)) (node (lf 3391773) (lf 1062960569982205964) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 1080943082922999824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973286981) (lf 9298140911126400680014) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1004421478253002834) (lf 1892455) (lf 1892455)) (node (lf 3162467) (lf 8707754996888236507156) (lf 3162467) (lf 3162467))) (node (node (lf 127005875298439) (lf 123151745450008) (lf 127005875298439) (lf 127005875298439)) (node (lf 794703) (lf 105013292728332) (lf 794703) (lf 794703)) (node (lf 16577880243) (lf 747672308961034248) (lf 16577880243) (lf 16577880243)) (node (lf 878301993364799516) (lf 945866977925742628) (lf 878301993364799516) (lf 878301993364799516)))) (node (node (node (lf 13745036271623) (lf 1008913531800387648) (lf 101162049568824) (lf 13745036271623)) (node (lf 11363716799950966112276) (lf 1135017065582231592) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 48933972287513) (lf 122610042732580) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105535) (lf 111055640756236) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 8264843985735028801552) (lf 8707809066472044118084) (lf 85771907383428)) (node (lf 11806492703664705568800) (lf 7896107289032050409536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 120959097602108) (lf 1827035) (lf 1827035)) (node (lf 3162411) (lf 945837291111481364) (lf 3162411) (lf 3162411))) (node (node (lf 778263) (lf 900805692213133336) (lf 778263) (lf 778263)) (node (lf 110514207752328) (lf 8855446079352376918102) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 1098999263142862940) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 1062930883168501780) (lf 3416479) (lf 3416479))) (node (node (lf 1400875) (lf 1134992876326158364) (lf 1400875) (lf 1400875)) (node (lf 6510157841) (lf 122608700391436) (lf 6510157841) (lf 6510157841)) (node (lf 16577880247) (lf 828737102253850632) (lf 16577880247) (lf 16577880247)) (node (lf 100066497314856) (lf 129749620686884) (lf 100066497314856) (lf 100066497314856))))) (node (node (node (node (lf 1138821) (lf 837765199141748782) (lf 1098969576328626214) (lf 1138821)) (node (lf 16040452239) (lf 7896107269240841109532) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369477) (lf 81370236092436) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255135803) (lf 8117450172732132589576) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 1008919577168183374) (lf 8707854095871248138296) (lf 11476885643)) (node (lf 31339772715033) (lf 8265042160611307880494) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 1004421475300212774) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 909828284765110284) (lf 17249050849) (lf 17249050849))) (node (node (lf 84628054252200188107210772) (lf 8855256889685120040976) (lf 8117540285406610391122) (lf 84628054252200188107210772)) (node (lf 1026930679425286276) (lf 9298239982621621616704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 8707664924895688933396) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 1080963973643681816) (lf 6509830173) (lf 6509830173)) (node (lf 6241738821) (lf 666607518017028104) (lf 6241738821) (lf 6241738821)) (node (lf 16980517101) (lf 666607514057605128) (lf 16980517101) (lf 16980517101)) (node (lf 107212048072720) (lf 1062947375842476068) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 2483101701) (lf 900827140072210486) (lf 1062940778773151782) (lf 2483101701)) (node (lf 133603213631667) (lf 8855401011470265925660) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 972858889748545556) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658419804) (lf 9002956938666584981512) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745222791) (lf 1135024764781297750) (lf 972888576092618812) (lf 11745222791)) (node (lf 855786745484361882) (lf 8265069186607118663734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 972882534818578482) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 945863679390810124) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 8265042144118633463824) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 8265123239698251857992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1098987168514957382) (lf 7315726437) (lf 7315726437)) (node (lf 3178841) (lf 990873288056471572) (lf 3178841) (lf 3178841))) (node (node (lf 352291) (lf 963880277192015896) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 945860934235734024) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 74770817515528) (lf 7584194665) (lf 7584194665)) (node (lf 113260637044760) (lf 891820483057057828) (lf 113260637044760) (lf 113260637044760)))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 9002902918560800620594) (lf 4765048839)) (node (lf 7852154901) (lf 1080966172666970152) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002144061571222) (lf 107764957872164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703836) (lf 909808493555515404) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 963849490866044944) (lf 8117459212916736180292) (lf 14161191059)) (node (lf 516155) (lf 900822185693216826) (lf 516155) (lf 516155)) (node (lf 138553499295962) (lf 1099000916973879352) (lf 138553499295962) (lf 138553499295962)) (node (lf 3522845) (lf 118754235842572) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 8855401004873196158992) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166948361) (lf 981902372551442516) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1062972121699680338) (lf 16040911047) (lf 16040911047)) (node (lf 3211625) (lf 8707773011286746021908) (lf 3211625) (lf 3211625))) (node (node (lf 1035927981061849222) (lf 1008923970718318616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7583948873) (lf 6375637004) (lf 7583948873) (lf 7583948873)) (node (lf 9224480056519836713138) (lf 8117315064743311228936) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 900809546141335580) (lf 1098989367538040868) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 40134926082057) (lf 1135014321366990912) (lf 7453367412465659838520) (lf 40134926082057)) (node (lf 101717107957927) (lf 1080977167783411752) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691760790363645214744) (lf 12818645028) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056383) (lf 6979616780) (lf 2056383) (lf 2056383))) (node (node (lf 85771907383428) (lf 837748699420753936) (lf 8707836088069808390212) (lf 85771907383428)) (node (lf 1597507) (lf 927847081992372288) (lf 1597507) (lf 1597507)) (node (lf 6510321753) (lf 129749620613180) (lf 6510321753) (lf 6510321753)) (node (lf 3424565) (lf 1062930883167944724) (lf 3424565) (lf 3424565))) (node (node (lf 1319055) (lf 1008892084880637976) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 134148204068959) (lf 16846266603) (lf 16846266603)) (node (lf 109964249595939) (lf 828753594659684388) (lf 109964249595939) (lf 109964249595939))) (node (node (lf 12550791339) (lf 7084387479601361141788) (lf 12550791339) (lf 12550791339)) (node (lf 50033618231379) (lf 122609103093772) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896665) (lf 7969822176946659196936) (lf 16577896665) (lf 16577896665)) (node (lf 105564055535656) (lf 765703200144965670) (lf 105564055535656) (lf 105564055535656))))) (node (node (node (node (lf 1138823) (lf 900827139535339566) (lf 882796793409601574) (lf 1138823)) (node (lf 1433745) (lf 927827290783072284) (lf 1433745) (lf 1433745)) (node (lf 64327672045651) (lf 1004400583371014164) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 7748524298456525225992) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946296333) (lf 1135020366734786638) (lf 891820483057057852) (lf 1946296333)) (node (lf 35737953443865) (lf 1008901980485746734) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105537) (lf 1062950674377408524) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 9297996761853464100880) (lf 9003074072938827055186) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 8265069196502723313736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 7305739396888977145876) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 963872580610506776) (lf 4362346513) (lf 4362346513)) (node (lf 6241738765) (lf 1004393985495842824) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 666607515668217864) (lf 7449731119) (lf 7449731119)) (node (lf 1008913528579162128) (lf 972878680487821348) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 4630618117) (lf 1008906383028650038) (lf 882798992432857130) (lf 4630618117)) (node (lf 1089971177395601554) (lf 8855446047466539712540) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 1062930883168428052) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 990866691792273416) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1098993765584617532) (lf 1187857)) (node (lf 9224227823600260169882) (lf 8265105215404137693238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 1062972119552196658) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326229) (lf 1062957271447273484) (lf 3326229) (lf 3326229))) (node (node (lf 33537050976269) (lf 7896134284241535614992) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1004421477716131914) (lf 7315693605) (lf 7315693605)) (node (lf 3490139) (lf 7453367392674450538516) (lf 3490139) (lf 3490139))) (node (node (lf 1466531) (lf 113255335444504) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 1004423672310235144) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 972852292208590856) (lf 140753663541484) (lf 140753663541484)) (node (lf 117660831105048) (lf 990899676335603748) (lf 117660831105048) (lf 117660831105048)))) (node (node (node (lf 13355786375) (lf 900827140743299136) (lf 9003001997752602951730) (lf 13355786375)) (node (lf 3825508373) (lf 1008911876090232872) (lf 3825508373) (lf 3825508373)) (node (lf 53332287348821) (lf 108858027065380) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007735) (lf 81370839941132) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 702640709391581200) (lf 7969903274725300846660) (lf 14161240211)) (node (lf 1564859) (lf 8265069188806141919290) (lf 1564859) (lf 1564859)) (node (lf 138553297944732) (lf 108864469516348) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490079) (lf 129749620686860) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 9298140877041540218896) (lf 270363) (lf 270363)) (node (lf 7047028745) (lf 1008926169741606996) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 1004423677678944344) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 945837292588253204) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241189) (lf 1135030259721961496) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583948817) (lf 97862910623756) (lf 7583948817) (lf 7583948817)) (node (lf 16980549861) (lf 6789167505832317108232) (lf 16980549861) (lf 16980549861)) (node (lf 107212853379100) (lf 1098993765584617508) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 110510650499207) (lf 109964249694280) (lf 882806689014251576) (lf 110510650499207)) (node (lf 135802102669479) (lf 131948912214056) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 129757338239012) (lf 15101272265) (lf 15101272265)) (node (lf 1958111) (lf 91263491948556) (lf 1958111) (lf 1958111))) (node (node (lf 5838675991) (lf 79170474672144) (lf 9003002007648207601732) (lf 5838675991)) (node (lf 680003) (lf 8855365002464456196160) (lf 680003) (lf 680003)) (node (lf 141302345474209) (lf 891820484734795844) (lf 141302345474209) (lf 141302345474209)) (node (lf 3359035) (lf 747678906030800916) (lf 3359035) (lf 3359035))) (node (node (lf 1269903) (lf 109955994943512) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 105013293342740) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 74769206706184) (lf 16846250187) (lf 16846250187)) (node (lf 89619861667856) (lf 972868784883023908) (lf 89619861667856) (lf 89619861667856))) (node (node (lf 8633913991695749628042) (lf 8264979100320919928860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 122610042732556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248985273) (lf 882780298319200264) (lf 17248985273) (lf 17248985273)) (node (lf 13086916648) (lf 9002812839971183280166) (lf 13086916648) (lf 13086916648))))) (node (node (node (node (lf 1204363) (lf 1008901984982138926) (lf 909818391173873702) (lf 1204363)) (node (lf 1581201) (lf 8855364982673246896156) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 882810540257738772) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 9002902895471056437256) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723143) (lf 119859854393428) (lf 990899676335603772) (lf 5301723143)) (node (lf 33539064487979) (lf 7896044233139708969014) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1004403883919212594) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 111055640952844) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 7896071233846752313360) (lf 1099008059235991656) (lf 10537361555)) (node (lf 127007486189767) (lf 981894675970031688) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 1004418178912763974) (lf 1892515) (lf 1892515)) (node (lf 3277139) (lf 8117396136133673811988) (lf 3277139) (lf 3277139))) (node (node (lf 12953329821) (lf 927847081589604376) (lf 12953329821) (lf 12953329821)) (node (lf 565261) (lf 122604673794056) (lf 565261) (lf 565261)) (node (lf 16175194287) (lf 8117233999950018412552) (lf 16175194287) (lf 16175194287)) (node (lf 107212852920344) (lf 1098979471933243428) (lf 107212852920344) (lf 107212852920344)))) (node (node (node (lf 10000343173) (lf 1135007172595253302) (lf 8707691962986127622194) (lf 10000343173)) (node (lf 3825623077) (lf 864791188308672552) (lf 3825623077) (lf 3825623077)) (node (lf 119311441748167) (lf 105014500835364) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 9003074032256896827400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805715081) (lf 1135039058432458864) (lf 1098997064119550012) (lf 10805715081)) (node (lf 4094124061) (lf 9298239977124063477814) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 882806688410271800) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 1098987168514752524) (lf 3473689) (lf 3473689))) (node (node (lf 85837127537679366701088780) (lf 9298086833846011674640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4899528713) (lf 1080977167783460942) (lf 4899528713) (lf 4899528713)) (node (lf 16443613413) (lf 1062960569982378058) (lf 16443613413) (lf 16443613413)) (node (lf 3440993) (lf 882786897804951572) (lf 3440993) (lf 3440993))) (node (node (lf 88859811120682653817520134) (lf 1080977167783411736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 1062924286098661384) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1098953083654012936) (lf 16846332147) (lf 16846332147)) (node (lf 89620666974236) (lf 909835981346619428) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 13355901063) (lf 107215269298240) (lf 891813885987225656) (lf 13355901063)) (node (lf 7852236837) (lf 109956800512040) (lf 7852236837) (lf 7852236837)) (node (lf 53332287348761) (lf 115461539381284) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 101158828146700) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 7600761199080276983824) (lf 9002920942854914785348) (lf 46731190542357)) (node (lf 11806208975238779568160) (lf 9298167921729048674362) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778331) (lf 122609640030268) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 801722100888141844) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 85764591550488) (lf 221207) (lf 221207)) (node (lf 119310502125705) (lf 1135030259721961556) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040680) (lf 1098997064119607384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3449251) (lf 972858890352525332) (lf 3449251) (lf 3449251))) (node (node (lf 31338833158153) (lf 900805692213231644) (lf 31338833158153) (lf 31338833158153)) (node (lf 925793) (lf 12818284556) (lf 925793) (lf 925793)) (node (lf 2023655) (lf 7231925392399170682888) (lf 2023655) (lf 2023655)) (node (lf 1080971123422527516) (lf 1098997064119549988) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 900799099506311300) (lf 1008916278633300040) (lf 891813888269008952) (lf 900799099506311300)) (node (lf 9076653869361651826838) (lf 1135024762163740712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 1004400584578973734) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 1098969576328445964) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 1080943082922639376) (lf 945864780378947654) (lf 12282159239)) (node (lf 1728707) (lf 1080969471202066496) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 945863680263340100) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408193) (lf 747678908983590932) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 123151745089560) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 105015709261880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 74770817318920) (lf 7584194667) (lf 7584194667)) (node (lf 819744752043212816) (lf 1098969576328445988) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 25841409253391) (lf 864776895999770652) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 6980100108) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753999134904) (lf 990866690986704904) (lf 140753999134904) (lf 140753999134904)) (node (lf 123156241842216) (lf 828753597881057318) (lf 123156241842216) (lf 123156241842216)))))) (node (node (node (node (node (lf 155655) (lf 138551552344104) (lf 990883183661121574) (lf 155655)) (node (lf 16040452267) (lf 9298023790048298139676) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 134148203995148) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 7453367386077380771848) (lf 2056315) (lf 2056315))) (node (node (lf 5033517067) (lf 113260637093966) (lf 972878681561825336) (lf 5033517067)) (node (lf 3825655833) (lf 1135039055815114792) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 1004411579695415334) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657838145) (lf 1098976173398310924) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945329673) (lf 7084369458605781860368) (lf 8707836091368343273546) (lf 48929945329673)) (node (lf 125357748953282) (lf 9298122889031309770816) (lf 125357748953282) (lf 125357748953282)) (node (lf 843843) (lf 1004423676336767044) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7748434233061047418900) (lf 3547567) (lf 3547567))) (node (node (lf 2214830105) (lf 864791188308672536) (lf 2214830105) (lf 2214830105)) (node (lf 761931) (lf 105012487356424) (lf 761931) (lf 761931)) (node (lf 16980484331) (lf 74773770108936) (lf 16980484331) (lf 16980484331)) (node (lf 900827137522073616) (lf 972875381952888868) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 1089541) (lf 837769597188259894) (lf 8707836071577133973542) (lf 1089541)) (node (lf 1466419) (lf 1134992876326518812) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 945837291984273428) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329366077) (lf 7969939270536971042824) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892722831) (lf 1008923975214694486) (lf 972886377069330492) (lf 13892722831)) (node (lf 138001260109995) (lf 7896107283534492270646) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 1004411580500721714) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 134148203708428) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 900799095949033488) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489772093634) (lf 8265105225299742343240) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990819) (lf 1062958376529264710) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 891794094777925652) (lf 3424599) (lf 3424599))) (node (node (lf 1008911880453062800) (lf 1135012667535654936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6241689613) (lf 1004411577682149384) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 765686706262540296) (lf 16040714415) (lf 16040714415)) (node (lf 107214597963800) (lf 6979813412) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 1543577607) (lf 102265520816186) (lf 97863514685490) (lf 1543577607)) (node (lf 7852236851) (lf 864793387331960872) (lf 7852236851) (lf 7852236851)) (node (lf 118211661586583) (lf 122607894986788) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975724) (lf 81367887151116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10134659219) (lf 900799095143333904) (lf 134148204068924) (lf 10134659219)) (node (lf 68723839311901) (lf 8855301948771138011194) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977949) (lf 1004418177973239864) (lf 123709890977949) (lf 123709890977949)) (node (lf 3440925) (lf 1098989367538040844) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230805) (lf 1134986279256752144) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047028805) (lf 8855446074954330406990) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 990907373118521426) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 9002902902068126203924) (lf 3195235) (lf 3195235))) (node (node (lf 819750800901554310) (lf 131948912214040) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 925775) (lf 81370235961356) (lf 925775) (lf 925775)) (node (lf 16846315731) (lf 7231871349203642138632) (lf 16846315731) (lf 16846315731)) (node (lf 837759151358033948) (lf 972888576092618788) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 22541666230281) (lf 1080969474624847936) (lf 1062950674377441336) (lf 22541666230281)) (node (lf 1499191) (lf 113255335444520) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 120959097602084) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056439) (lf 115454224138252) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 9002956971651933814852) (lf 85771907383428)) (node (lf 12953526433) (lf 8265042170506912530496) (lf 12953526433) (lf 12953526433)) (node (lf 1827031) (lf 122610311200828) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 972858889278357524) (lf 3359023) (lf 3359023))) (node (node (lf 86441664369572614215221262) (lf 927827290380009496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 9298167937122211463254) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742763) (lf 1099000919389798492) (lf 7315742763) (lf 7315742763)) (node (lf 3506557) (lf 1098959680724336660) (lf 3506557) (lf 3506557))) (node (node (lf 10994520702000933650442) (lf 6863008536317934354460) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583899665) (lf 108858027065356) (lf 7583899665) (lf 7583899665)) (node (lf 16577781975) (lf 7231952413996934955016) (lf 16577781975) (lf 16577781975)) (node (lf 107214597963816) (lf 134148204068900) (lf 107214597963816) (lf 107214597963816))))) (node (node (node (node (lf 1204357) (lf 878304193596047406) (lf 7453367402570055188518) (lf 1204357)) (node (lf 131403384971431) (lf 8265042150715703230492) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 122605478903828) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599027) (lf 882780300735184904) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 1008919579315667022) (lf 9003002001051137835064) (lf 13624369291)) (node (lf 4362543145) (lf 8855337970971087274030) (lf 4362543145) (lf 4362543145)) (node (lf 138003407855771) (lf 1004423674323501094) (lf 138003407855771) (lf 138003407855771)) (node (lf 17249050817) (lf 972878680487821324) (lf 17249050817) (lf 17249050817))) (node (node (lf 84628054252196339615170568) (lf 7084387473004291375120) (lf 9002984000946279481426) (lf 84628054252196339615170568)) (node (lf 125357547602052) (lf 927851480038883400) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 9002812830075578630164) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 864793387331960856) (lf 2214797329) (lf 2214797329)) (node (lf 7315480645) (lf 105012487553032) (lf 7315480645) (lf 7315480645)) (node (lf 16980484325) (lf 6124985639985762959368) (lf 16980484325) (lf 16980484325)) (node (lf 963877532305375248) (lf 1098976173398310948) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 4630585349) (lf 107214598209590) (lf 1098969576328986662) (lf 4630585349)) (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 990873288258060308) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672658419772) (lf 8117540244724680163336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892706439) (lf 1008926174237950042) (lf 990902974870536252) (lf 13892706439)) (node (lf 1126004372998078634) (lf 1008906378532257846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605853) (lf 1004423675128807474) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293453) (lf 972885277557686284) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 8855337954478412857360) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 8855419050058031251528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852597349) (lf 1099000917913403462) (lf 7852597349) (lf 7852597349)) (node (lf 3277145) (lf 81370840268820) (lf 3277145) (lf 3277145))) (node (node (lf 417827) (lf 1008916274136809496) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 1004418174752014344) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 882780298319003656) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 113262784528408) (lf 909834881834975268) (lf 113262784528408) (lf 113262784528408)))) (node (node (node (lf 9597689991) (lf 1080966176089964602) (lf 7969939293626715226162) (lf 9597689991)) (node (lf 4094107685) (lf 900825483422728232) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061472918) (lf 107758515421220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609204256988) (lf 945837291111350284) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12013723795) (lf 1008885487810838544) (lf 891820485338775620) (lf 12013723795)) (node (lf 516151) (lf 8855337977568157040698) (lf 516151) (lf 516151)) (node (lf 123160135155868) (lf 107764957872188) (lf 123160135155868) (lf 123160135155868)) (node (lf 3359007) (lf 1062968266563715084) (lf 3359007) (lf 3359007))) (node (node (lf 120957017759898) (lf 9298122862643030704144) (lf 120957017759898) (lf 120957017759898)) (node (lf 57729259970569) (lf 1008923970718318676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1098993765584724050) (lf 16040911015) (lf 16040911015)) (node (lf 3309929) (lf 9002920916466635718676) (lf 3309929) (lf 3309929))) (node (node (lf 8486322024707295297670) (lf 1080981565829988376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302198289) (lf 14965571596) (lf 5302198289) (lf 5302198289)) (node (lf 2007157) (lf 747672311913824264) (lf 2007157) (lf 2007157)) (node (lf 900827138327379996) (lf 972892974139195428) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 79791760605864921497911300) (lf 927851487487967304) (lf 7748515317645549535288) (lf 79791760605864921497911300)) (node (lf 101717107957911) (lf 117653516222504) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 6980100132) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023663) (lf 129749620129804) (lf 2023663) (lf 2023663))) (node (node (lf 10470203524) (lf 864770297587630096) (lf 9002983993249698086980) (lf 10470203524)) (node (lf 565315) (lf 7896134310629814681664) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537184) (lf 129757338239036) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359031) (lf 1098959680723779604) (lf 3359031) (lf 3359031))) (node (node (lf 1564833) (lf 1080949679992307736) (lf 1564833) (lf 1564833)) (node (lf 6107553867) (lf 9298239996915272777818) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 1099008059235991647) (lf 15906726091) (lf 15906726091)) (node (lf 107212047581200) (lf 91263491948580) (lf 107212047581200) (lf 107212047581200))) (node (node (lf 15772016811) (lf 7379535384781250838556) (lf 15772016811) (lf 15772016811)) (node (lf 50033618214931) (lf 115455096930316) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896633) (lf 8117396129536604045320) (lf 16577896633) (lf 16577896633)) (node (lf 109964249595944) (lf 801731997163995174) (lf 109964249595944) (lf 109964249595944))))) (node (node (node (node (lf 1204359) (lf 95668451049518) (lf 8707745999584586399782) (lf 1204359)) (node (lf 1974447) (lf 7896134290838605381660) (lf 1974447) (lf 1974447)) (node (lf 51132995624981) (lf 828743701672427540) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 7969885227341442498568) (lf 16846315739) (lf 16846315739))) (node (node (lf 9887580933094851559428) (lf 1135020368882270286) (lf 909834881834975292) (lf 9887580933094851559428)) (node (lf 12953526455) (lf 1080959575597416494) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1004410480452206634) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 1098979471933243404) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 8707854113463434182744) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 8855365006862502707272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 909835982755938374) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 7453313349478921994260) (lf 3342663) (lf 3342663))) (node (node (lf 6509830161) (lf 1008908577555300376) (lf 6509830161) (lf 6509830161)) (node (lf 7315480589) (lf 860280996443275272) (lf 7315480589) (lf 7315480589)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347)) (node (lf 1080953530431176720) (lf 990893079265738788) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 2483200005) (lf 1008913531129298998) (lf 828760191998033970) (lf 2483200005)) (node (lf 1089973376418857106) (lf 9298167905236374257692) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587207) (lf 1062972117538930708) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245805) (lf 8707854069482969071624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1140957193) (lf 1080987068958376032) (lf 990910671452045372) (lf 1140957193)) (node (lf 4362575931) (lf 8855401025763917086774) (lf 4362575931) (lf 4362575931)) (node (lf 8389402717) (lf 1099000916571226162) (lf 8389402717) (lf 8389402717)) (node (lf 3375385) (lf 1098986069003108364) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 8043708236831480463376) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 963883575726997582) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1004423676739420234) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163))) (node (node (lf 10773348921001831055364) (lf 963883575726948376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 105012488110088) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 990866690986508296) (lf 7852679251) (lf 7852679251)) (node (lf 123156241842200) (lf 107759119400996) (lf 123156241842200) (lf 123156241842200)))) (node (node (node (lf 11208351879) (lf 927847087293972544) (lf 1098976173398753330) (lf 11208351879)) (node (lf 7852204069) (lf 1080969471201902632) (lf 7852204069) (lf 7852204069)) (node (lf 48934106603593) (lf 122608834625572) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007727) (lf 1062930883167813644) (lf 1007727) (lf 1007727))) (node (node (lf 14161436819) (lf 6862891436130552741904) (lf 8117477227315245695044) (lf 14161436819)) (node (lf 1564855) (lf 1008908577555513402) (lf 1564855) (lf 1564855)) (node (lf 138553499295900) (lf 122608834625596) (lf 138553499295900) (lf 138553499295900)) (node (lf 3178789) (lf 134148204068876) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 8855446040869469945872) (lf 270359) (lf 270359)) (node (lf 57730333745161) (lf 1080983764853276756) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 118754235899992) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 8707809040083765051412) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174537) (lf 1135039055815114776) (lf 31338833174537) (lf 31338833174537)) (node (lf 794697) (lf 122607492284428) (lf 794697) (lf 794697)) (node (lf 138554908754148) (lf 765686707470549000) (lf 138554908754148) (lf 138554908754148)) (node (lf 1008895937198424092) (lf 990910671452045348) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 110510650499205) (lf 963880284506996808) (lf 8707746009480191049784) (lf 110510650499205)) (node (lf 7010591510958326464662) (lf 138546787287080) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 134148203995172) (lf 123159866687688) (lf 123159866687688)) (node (lf 1958079) (lf 882796790993436684) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 963849490866176016) (lf 1062957271447568452) (lf 5838921751)) (node (lf 1614019) (lf 963875879145603136) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 1004411581708681284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440955) (lf 7231871355800711905300) (lf 3440955) (lf 3440955))) (node (node (lf 1564827) (lf 5637472280) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 122606687084582) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 747672307484426248) (lf 16846250155) (lf 16846250155)) (node (lf 107212047712272) (lf 990883183660941348) (lf 107212047712272) (lf 107212047712272))) (node (node (lf 1941675) (lf 8855274910680699322396) (lf 1941675) (lf 1941675)) (node (lf 102158438020455122562727954) (lf 120952655151116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443449529) (lf 891787497708158984) (lf 16443449529) (lf 16443449529)) (node (lf 117660831105064) (lf 828753594928267302) (lf 117660831105064) (lf 117660831105064))))) (node (node (node (node (lf 1335435) (lf 1008913530592428078) (lf 945847188192903206) (lf 1335435)) (node (lf 1974465) (lf 963856087936303132) (lf 1974465) (lf 1974465)) (node (lf 51133264076869) (lf 882786897200971796) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846119099) (lf 7969903241739952013320) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301985295) (lf 123156241842260) (lf 107759119401020) (lf 5301985295)) (node (lf 94905178124558541550665770) (lf 8264979114614571089974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321755) (lf 122607492366386) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 118753161871372) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 8265006115321614434320) (lf 10537361547) (lf 10537361547)) (node (lf 113812943986823) (lf 1008916274136907848) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 972886377539240006) (lf 1990891) (lf 1990891)) (node (lf 3342675) (lf 828743702276407316) (lf 3342675) (lf 3342675))) (node (node (lf 15100813469) (lf 105558753935384) (lf 15100813469) (lf 15100813469)) (node (lf 893021) (lf 882810539452432392) (lf 893021) (lf 893021)) (node (lf 16040943823) (lf 666607518621007880) (lf 16040943823) (lf 16040943823)) (node (lf 10939072536) (lf 107756703416356) (lf 10939072536) (lf 10939072536)))) (node (node (node (lf 13221568645) (lf 1135014320695902262) (lf 9002839868166017318962) (lf 13221568645)) (node (lf 3825623061) (lf 900819985864507432) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748119) (lf 122606686879780) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719069) (lf 81366276538380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87970662170760) (lf 702640708586242064) (lf 120953259130940) (lf 87970662170760)) (node (lf 8389107771) (lf 7379562422871689527354) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 1004410481391730744) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 972888576092618764) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 963849490866536464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745223) (lf 8265105228598277226574) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1062972121162809418) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 8707745989688981749780) (lf 3490145) (lf 3490145))) (node (node (lf 100617059360903) (lf 1135020364117164056) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1062972116733624328) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 6272640657369000624136) (lf 16443662547) (lf 16443662547)) (node (lf 107212853018652) (lf 972886377069330468) (lf 107212853018652) (lf 107212853018652)))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 909828284765143096) (lf 13356032135)) (node (lf 7852236821) (lf 963880277192015912) (lf 7852236821) (lf 7852236821)) (node (lf 48934106505241) (lf 115455096930340) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105591) (lf 4026826764) (lf 2105591) (lf 2105591))) (node (node (lf 5704458261) (lf 702640712344371216) (lf 7969939303522319876164) (lf 5704458261)) (node (lf 11806492703664705601592) (lf 9298239979323086733370) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 118760074313788) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 828743699055018004) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 819740897712504856) (lf 221199) (lf 221199)) (node (lf 119310502109321) (lf 1135039055815114836) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807456308923179341512744) (lf 1099000919121363032) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3187075) (lf 9002983966861419020308) (lf 3187075) (lf 3187075))) (node (node (lf 57728185999397) (lf 85767544438812) (lf 57728185999397) (lf 57728185999397)) (node (lf 794641) (lf 6375833612) (lf 794641) (lf 794641)) (node (lf 2023639) (lf 7969795155348894924808) (lf 2023639) (lf 2023639)) (node (lf 1134996726765027356) (lf 120953259130916) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 109960357789828) (lf 1008916280780783688) (lf 8707773031077955321912) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 1008926169741606952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 860288695038050342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 93462515236876) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642887) (lf 1134986279256391696) (lf 972886378143219782) (lf 14429642887)) (node (lf 1613893) (lf 1135012667535818816) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 1004418178778546244) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440961) (lf 9002758786880050085908) (lf 3440961) (lf 3440961))) (node (node (lf 1826967) (lf 131948911853592) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 12818571324) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 882780298318807048) (lf 8389533805) (lf 8389533805)) (node (lf 878301992559493136) (lf 93462515236900) (lf 878301992559493136) (lf 878301992559493136))) (node (node (lf 11142112669538808283150) (lf 7896071240443822080028) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361344659) (lf 14966128652) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153056760913395896) (lf 74773770502152) (lf 1153056760913395896) (lf 1153056760913395896)) (node (lf 123158389325864) (lf 8707691956389057855526) (lf 123158389325864) (lf 123158389325864)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 91266444918822) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 7600959364060951412764) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 134155384815628) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615707) (lf 7748515291257270468616) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476787339) (lf 113262784577614) (lf 8707836081472738623544) (lf 11476787339)) (node (lf 35737953558569) (lf 864786791604420654) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 1004413778718703654) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105597) (lf 882806686598234124) (lf 2105597) (lf 2105597))) (node (node (lf 84626873552489231146975240) (lf 819734302656217104) (lf 8707854105766852788298) (lf 84626873552489231146975240)) (node (lf 109964384813188) (lf 8855446067257749012544) (lf 109964384813188) (lf 109964384813188)) (node (lf 843811) (lf 107764958167108) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 7969795161945964691476) (lf 3178821) (lf 3178821))) (node (node (lf 2214830097) (lf 900819985864507416) (lf 2214830097) (lf 2214830097)) (node (lf 893003) (lf 74773166129160) (lf 893003) (lf 893003)) (node (lf 139104396091621) (lf 1062924286097981448) (lf 139104396091621) (lf 139104396091621)) (node (lf 927831143100301328) (lf 990889780730806308) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 872488965) (lf 878304194132918326) (lf 9002983976757023670310) (lf 872488965)) (node (lf 3959873587) (lf 8043744272225569259548) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610133) (lf 1004418175557320724) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329235005) (lf 8117513223126915891208) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222795) (lf 1008923977362178134) (lf 108858631045180) (lf 11745222795)) (node (lf 138001260109979) (lf 8855337975369133785142) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398294557) (lf 1004413779524010034) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293449) (lf 891820483057057804) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 7896107262643771342864) (lf 12550627467) (lf 12550627467)) (node (lf 7896134315035445444742) (lf 8855401035659521736776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8929278100447367282850) (lf 1062972120894373958) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 909808493555843092) (lf 3490135) (lf 3490135))) (node (node (lf 303139) (lf 927851479636181016) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 909832137216704520) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 801715503818375176) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 107215269134360) (lf 129749620326436) (lf 107215269134360) (lf 107215269134360)))) (node (node (node (lf 2617319431) (lf 107214866645050) (lf 1098976173398392882) (lf 2617319431)) (node (lf 3422855189) (lf 900822184887795752) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571270) (lf 12818284580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975708) (lf 882786895388639244) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 1099008059235991612) (lf 10403094675)) (node (lf 8389107741) (lf 9298023806540972556346) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766813) (lf 1004423675531460664) (lf 139103053766813) (lf 139103053766813)) (node (lf 3473693) (lf 1098993765584617484) (lf 3473693) (lf 3473693))) (node (node (lf 121506840682645) (lf 8043744265628499492880) (lf 121506840682645) (lf 121506840682645)) (node (lf 4899512329) (lf 9298167932724164952142) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1004423677276291154) (lf 7047274535) (lf 7047274535)) (node (lf 3342691) (lf 7748542319452104507412) (lf 3342691) (lf 3342691))) (node (node (lf 1035927981531652258) (lf 138546787287064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 647185) (lf 122605478772748) (lf 647185) (lf 647185)) (node (lf 16846315699) (lf 7305658325498614562824) (lf 16846315699) (lf 16846315699)) (node (lf 864780749122306076) (lf 111057654333476) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 40133852274697) (lf 1080971125838446656) (lf 1098979471933276216) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 963883575726948392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 120952655151140) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056431) (lf 118753161674764) (lf 2056431) (lf 2056431))) (node (node (lf 10470203538) (lf 9297861653864642740240) (lf 8117540277710028996676) (lf 10470203538)) (node (lf 17248559289) (lf 8855337980866691924032) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 12818645052) (lf 1827023) (lf 1827023)) (node (lf 3440943) (lf 990873288056274964) (lf 3440943) (lf 3440943))) (node (node (lf 1319067) (lf 85767544340504) (lf 1319067) (lf 1319067)) (node (lf 118760746303624) (lf 9298239994716249522262) (lf 118760746303624) (lf 118760746303624)) (node (lf 7181262891) (lf 129755190755432) (lf 7181262891) (lf 7181262891)) (node (lf 3539325) (lf 9003074038853966594068) (lf 3539325) (lf 3539325))) (node (node (lf 10994736881380318601250) (lf 7084369465202851627036) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7584096273) (lf 122608834625548) (lf 7584096273) (lf 7584096273)) (node (lf 16577781943) (lf 7305739390291907379208) (lf 16577781943) (lf 16577781943)) (node (lf 102265520603176) (lf 1099008059235991588) (lf 102265520603176) (lf 102265520603176))))) (node (node (node (node (lf 1335429) (lf 864786796906020910) (lf 7748515307749944885286) (lf 1335429)) (node (lf 8781505959233624260750) (lf 8855337961075482624028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 860278798225293332) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980599019) (lf 8707745983091911983112) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 1080977171206242382) (lf 1062950674377801784) (lf 13624500363)) (node (lf 4362543129) (lf 927837186387722286) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675210) (lf 1062972118746890278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105585) (lf 990893079265738764) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 7379535378184181071888) (lf 9003002015344788996178) (lf 84628054252200188107210760)) (node (lf 1630279) (lf 7896134315027861192776) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 828743699323617300) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 900822184887795736) (lf 4362346521) (lf 4362346521)) (node (lf 5033730061) (lf 74773166325768) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399416036) (lf 6567707497755597504520) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 981874338628845584) (lf 101159096746020) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 1409392645) (lf 963877534855512118) (lf 9002812842170206535722) (lf 1409392645)) (node (lf 837769598262853778) (lf 8855419025868775440412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 1004423673115541524) (lf 64327135043605) (lf 64327135043605)) (node (lf 114852675792889672658288700) (lf 972852293282758664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892968591) (lf 1008926176385433690) (lf 111057654333500) (lf 13892968591)) (node (lf 1126004372998078618) (lf 1080963973643927606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 105015306682418) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 990899676335603724) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 9298059812248247402512) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1004418179181199434) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 1062930883168141332) (lf 3359067) (lf 3359067))) (node (node (lf 1368227) (lf 1080973869248479256) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 972852292678778888) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 891787497707962376) (lf 16175194349) (lf 16175194349)) (node (lf 13086916632) (lf 945863679390810148) (lf 13086916632) (lf 13086916632)))) (node (node (node (lf 10134560903) (lf 1135009371618508858) (lf 9002956961756329164850) (lf 10134560903)) (node (lf 4094107669) (lf 105558753935400) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 972858889278226444) (lf 1056887) (lf 1056887))) (node (node (lf 14161207443) (lf 1080943082922508304) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 516143) (lf 9298059835337991585850) (lf 516143) (lf 516143)) (node (lf 1135030266232520860) (lf 107758515421244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3440927) (lf 120953259130892) (lf 3440927) (lf 3440927))) (node (node (lf 120956816408724) (lf 8265123208911926280208) (lf 120956816408724) (lf 120956816408724)) (node (lf 7047159881) (lf 1080981565829988436) (lf 7047159881) (lf 7047159881)) (node (lf 16577781959) (lf 1099000918718709842) (lf 16577781959) (lf 16577781959)) (node (lf 3342697) (lf 7969939277134040809492) (lf 3342697) (lf 3342697))) (node (node (lf 31338833174565) (lf 1008926169741606936) (lf 31338833174565) (lf 31338833174565)) (node (lf 7584096335) (lf 122606686879756) (lf 7584096335) (lf 7584096335)) (node (lf 8389566549) (lf 8707610875103090622472) (lf 8389566549) (lf 8389566549)) (node (lf 927831143905607708) (lf 990907372917112868) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 79791760605869319544422404) (lf 109956800512035) (lf 7969876246530466807864) (lf 79791760605869319544422404)) (node (lf 135802102669491) (lf 119852807913512) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 129755190755364) (lf 15101272279) (lf 15101272279)) (node (lf 2023647) (lf 134148203511820) (lf 2023647) (lf 2023647))) (node (node (lf 1237015) (lf 900799095143464976) (lf 990899677141106756) (lf 1237015)) (node (lf 581699) (lf 8043708263219759530048) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 134155384815676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424567) (lf 6567788569145960087572) (lf 3424567) (lf 3424567))) (node (node (lf 1826977) (lf 100059182333976) (lf 1826977) (lf 1826977)) (node (lf 7181295691) (lf 9298240000213807661152) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819)) (node (lf 734172510832263184) (lf 882796790993436708) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 12550758539) (lf 837755298235498524) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222141603906) (lf 122609640030220) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577667257) (lf 828737105206640648) (lf 16577667257) (lf 16577667257)) (node (lf 113262784528424) (lf 7231925408891845099558) (lf 113262784528424) (lf 113262784528424))))) (node (node (node (node (lf 1335431) (lf 963865988708352046) (lf 9002893904764476096550) (lf 1335431)) (node (lf 12953444497) (lf 8043708243428550230044) (lf 12953444497) (lf 12953444497)) (node (lf 64327135158341) (lf 1004403881905946644) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 891787499989942280) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 117658683621460) (lf 945863679390810172) (lf 3154255887)) (node (lf 12886417590) (lf 8855446057362144362542) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956382669815962) (lf 1062972119015325738) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248821441) (lf 107756703416332) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107144219) (lf 7600923328666862616592) (lf 9003002018643323879512) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 9298086864632337252424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 1004413780866187334) (lf 1990887) (lf 1990887)) (node (lf 3162451) (lf 7748461254658811691028) (lf 3162451) (lf 3162451))) (node (node (lf 6510092321) (lf 1135009369000722456) (lf 6510092321) (lf 6510092321)) (node (lf 761925) (lf 860285394489851912) (lf 761925) (lf 761925)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343)) (node (lf 1080971122617221136) (lf 101162049536036) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 4630683653) (lf 1080963977066709046) (lf 7231952437086679138354) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 9298239962830412316700) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 1098959680724262932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245789) (lf 1062924286098735112) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035172900632860393480) (lf 1135030262339436640) (lf 118754235842620) (lf 10035172900632860393480)) (node (lf 35738222026781) (lf 8265123229802647207990) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321693) (lf 105015708975160) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 990900775847247884) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 8265069165716397735952) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286983) (lf 981897974504915022) (lf 5973286983) (lf 5973286983)) (node (lf 7852564517) (lf 111057654505546) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 7969876226739257507860) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 981897974504865816) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 74773770788872) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 74773770305544) (lf 7718199347) (lf 7718199347)) (node (lf 123158389325848) (lf 1062957271447273508) (lf 123158389325848) (lf 123158389325848)))) (node (node (node (lf 13355835527) (lf 927848738507571264) (lf 9003074055346641010738) (lf 13355835527)) (node (lf 7852204053) (lf 1135012667535654952) (lf 7852204053) (lf 7852204053)) (node (lf 48934106603545) (lf 111057050353700) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007711) (lf 1098959680723648524) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 7084252365015470014480) (lf 909834883848290372) (lf 1220629)) (node (lf 1564847) (lf 1135009369000935482) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 122609103093820) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1099008059235991564) (lf 3195173) (lf 3195173))) (node (node (lf 270351) (lf 9298167898639304491024) (lf 270351) (lf 270351)) (node (lf 119310502125765) (lf 1135026961187029076) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 1062968266563772504) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539313) (lf 9002956945263654748180) (lf 3539313) (lf 3539313))) (node (node (lf 57728185999399) (lf 837755296490520604) (lf 57728185999399) (lf 57728185999399)) (node (lf 925769) (lf 105015708942348) (lf 925769) (lf 925769)) (node (lf 7986667575) (lf 7231889363602151653384) (lf 7986667575) (lf 7986667575)) (node (lf 1008913529384468508) (lf 118754235842596) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 79174032212100) (lf 981894680869027912) (lf 9002893914660080746552) (lf 79174032212100)) (node (lf 9076653869361651925158) (lf 1008923970718318632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 134155384815652) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 91266444738572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 981863889644093456) (lf 1098986069003403332) (lf 12282159251)) (node (lf 1630403) (lf 981890277923520576) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 909834883244310596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 7748380189865518874644) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 117653515862040) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 105014769737770) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 801715503818178568) (lf 15772246187) (lf 15772246187)) (node (lf 783715955024183312) (lf 91266444738596) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 1933482) (lf 9297996768450533867548) (lf 1933482) (lf 1933482)) (node (lf 102158438020456222074355730) (lf 122610311200780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248755897) (lf 909801896486076424) (lf 17248755897) (lf 17248755897)) (node (lf 119857706909736) (lf 7231952430489609371686) (lf 119857706909736) (lf 119857706909736))))) (node (node (node (node (lf 1335443) (lf 1080959579020197934) (lf 9002956955159259398182) (lf 1335443)) (node (lf 1974417) (lf 981870486714220572) (lf 1974417) (lf 1974417)) (node (lf 64327672078421) (lf 891794096455729172) (lf 64327672078421) (lf 64327672078421)) (node (lf 9298289549712696230074) (lf 8117477194329896861704) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956875) (lf 123158389325908) (lf 1062957271447273532) (lf 9731956875)) (node (lf 94905178124558541550665754) (lf 7379562420672666271798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 882810542271004722) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 120952453562380) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 8855301925681393827856) (lf 12550643867) (lf 12550643867)) (node (lf 127008023060679) (lf 1080973869248577608) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1004421477447696454) (lf 1925315) (lf 1925315)) (node (lf 3391829) (lf 8707691946493453205524) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 963875879145439256) (lf 12953329809) (lf 12953329809)) (node (lf 761869) (lf 882780300131205128) (lf 761869) (lf 761869)) (node (lf 16040943791) (lf 8707529810309797806088) (lf 16040943791) (lf 16040943791)) (node (lf 13086556184) (lf 111055640952868) (lf 13086556184) (lf 13086556184)))) (node (node (node (lf 13221666949) (lf 864793393975787578) (lf 882803388063383602) (lf 13221666949)) (node (lf 7852204083) (lf 100061195714600) (lf 7852204083) (lf 7852204083)) (node (lf 135804250415303) (lf 105015306240036) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224653533) (lf 747678904554258444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422724115) (lf 79167521751056) (lf 1062970465587003452) (lf 3422724115)) (node (lf 68723570860061) (lf 864793388674187322) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 891813887665029176) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522841) (lf 990902974870536204) (lf 3522841) (lf 3522841))) (node (node (lf 85837127663781805736280076) (lf 981863889644453904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964745) (lf 9298122896727891165262) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1098989367538212938) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 9002893894868871446548) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 117653516222488) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1098953083654496264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 6567788562548890320904) (lf 16443662515) (lf 16443662515)) (node (lf 783715955829489692) (lf 108858631045156) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 7305658333200028598407) (lf 981891934036115520) (lf 945857082320977976) (lf 7305658333200028598407)) (node (lf 7852040213) (lf 1008916274136809512) (lf 7852040213) (lf 7852040213)) (node (lf 53332287332425) (lf 122609640030244) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105583) (lf 107756703219724) (lf 2105583) (lf 2105583))) (node (node (lf 5704491029) (lf 7895909104260166680592) (lf 8117513256112264724548) (lf 5704491029)) (node (lf 96718788228421268288241696) (lf 7600959383852160712768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 118753631862844) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 81367887282196) (lf 3162407) (lf 3162407))) (node (node (lf 778267) (lf 837755296490422296) (lf 778267) (lf 778267)) (node (lf 118760746303684) (lf 8265123247394833252438) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282128667113555558440) (lf 1062970465587028060) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3219847) (lf 8707854076080038838292) (lf 3219847) (lf 3219847))) (node (node (lf 57727112224777) (lf 1008892084880736284) (lf 57727112224777) (lf 57727112224777)) (node (lf 925713) (lf 14965768204) (lf 925713) (lf 925713)) (node (lf 2023607) (lf 801715507442368520) (lf 2023607) (lf 2023607)) (node (lf 95668450738216) (lf 1062970465587003428) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 109960827576454) (lf 1080973874818842696) (lf 7969939296925250109496) (lf 109960827576454)) (node (lf 1515577) (lf 1080983764853276712) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1004403883113906214) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 828760191729549324) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 783705505637187600) (lf 1062958370959196230) (lf 14429905047)) (node (lf 5704851525) (lf 8043744292016778559552) (lf 5704851525) (lf 5704851525)) (node (lf 843877) (lf 972885278027612228) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 9002776801278559600660) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 138546786926616) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 107764958093380) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408036) (lf 891787497707765768) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 837759150552727568) (lf 828760191729549348) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 11142328850567594819598) (lf 8043645193033766928412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 129749620613132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 135256306548920) (lf 1062924286098374664) (lf 135256306548920) (lf 135256306548920)) (node (lf 131952334995496) (lf 882796790993616934) (lf 131952334995496) (lf 131952334995496)))))) (node (node (node (node (node (lf 1106053) (lf 878301994572759086) (lf 1062940778772791334) (lf 1106053)) (node (lf 16040452263) (lf 900805693018800156) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076883) (lf 105013292859412) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615675) (lf 7969876220142187741192) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624270987) (lf 963883583041880142) (lf 990893080071340088) (lf 13624270987)) (node (lf 35737953558553) (lf 900815588623450158) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139035) (lf 1004418176765280294) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 891813885987192844) (lf 17249050865) (lf 17249050865))) (node (node (lf 84628054144109948558278664) (lf 8264961079325340647440) (lf 1062960569982451786) (lf 84628054144109948558278664)) (node (lf 1026930679425286276) (lf 9298167925027583557696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106994141370981130044981282) (lf 107759119622212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 801722104512135188) (lf 3195205) (lf 3195205))) (node (node (lf 4362346525) (lf 100061195714584) (lf 4362346525) (lf 4362346525)) (node (lf 614413) (lf 122604673400840) (lf 614413) (lf 614413)) (node (lf 16175177957) (lf 1098953083653816328) (lf 16175177957) (lf 16175177957)) (node (lf 89619862028304) (lf 97863514603556) (lf 89619862028304) (lf 89619862028304)))) (node (node (node (lf 1409359877) (lf 864791194952532022) (lf 990883184466690086) (lf 1409359877)) (node (lf 102816619585683) (lf 8265105201110486532124) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 972882532805312532) (lf 64327672045637) (lf 64327672045637)) (node (lf 68726792364093) (lf 945830695518486536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892706443) (lf 1080981571400237142) (lf 1062958370958917692) (lf 13892706443)) (node (lf 138001260044443) (lf 927841584434233398) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369947) (lf 1004418177570586674) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 909834881834975244) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 8043681215233716191248) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 9298122893429356281928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 1098987173548294214) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 972858889278554132) (lf 3539287) (lf 3539287))) (node (node (lf 319523) (lf 109956800512024) (lf 319523) (lf 319523)) (node (lf 7315628045) (lf 1004413776705437704) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 828737101985251336) (lf 1974385) (lf 1974385)) (node (lf 109964249595928) (lf 134148203708452) (lf 109964249595928) (lf 109964249595928)))) (node (node (node (lf 4764803079) (lf 1008908582051905594) (lf 9002893911361545863218) (lf 4764803079)) (node (lf 7852154917) (lf 1008908577555300392) (lf 7852154917) (lf 7852154917)) (node (lf 8191327264458147414166) (lf 14965768228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606910172) (lf 891794094777597964) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013707411) (lf 79170474541072) (lf 7969885260326791331908) (lf 12013707411)) (node (lf 532543) (lf 7600959380553625829434) (lf 532543) (lf 532543)) (node (lf 139103322218653) (lf 101162049855544) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490077) (lf 990910671452045324) (lf 3490077) (lf 3490077))) (node (node (lf 87971467575444) (lf 8265105194513416765456) (lf 87971467575444) (lf 87971467575444)) (node (lf 57730333745221) (lf 9298239990318203011150) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1062964968028889170) (lf 6912794663) (lf 6912794663)) (node (lf 3178857) (lf 8117477200926966628372) (lf 3178857) (lf 3178857))) (node (node (lf 1035923583015338118) (lf 981902372551442456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510207049) (lf 12818087948) (lf 6510207049) (lf 6510207049)) (node (lf 16309182643) (lf 7969741112153366380552) (lf 16309182643) (lf 16309182643)) (node (lf 878307490923020316) (lf 1062960569982205988) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 40134926016521) (lf 1135012670153392192) (lf 7305793459875714990136) (lf 40134926016521)) (node (lf 93696104730989123407757334) (lf 1008919572671741992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103971162662587912732344344) (lf 122610311200804) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056415) (lf 120952453365772) (lf 2056415) (lf 2056415))) (node (node (lf 10000416900) (lf 819734300642836496) (lf 972885278631592004) (lf 10000416900)) (node (lf 1153027620231119008) (lf 9298059838636526469184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 6980100156) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 81370840072212) (lf 3457327) (lf 3457327))) (node (node (lf 1319063) (lf 963856087935844376) (lf 1319063) (lf 1319063)) (node (lf 118760746287240) (lf 8855446081551400173658) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040960235) (lf 129757338239080) (lf 16040960235) (lf 16040960235)) (node (lf 3383707) (lf 801731996492808228) (lf 3383707) (lf 3383707))) (node (node (lf 10994736881380117200906) (lf 819740899725983772) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 111057050353676) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7453313342881852227592) (lf 16577650871) (lf 16577650871)) (node (lf 107214866432040) (lf 6567806593440074252326) (lf 107214866432040) (lf 107214866432040))))) (node (node (node (node (lf 1597573) (lf 900815593925050414) (lf 8117450189224807006246) (lf 1597573)) (node (lf 1581231) (lf 9298059818845317169180) (lf 1581231) (lf 1581231)) (node (lf 51132995625029) (lf 1004396185324437524) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 9002893888271801679880) (lf 16980599003) (lf 16980599003))) (node (node (lf 909820593553129611) (lf 1080977173353726030) (lf 9003074058645175894072) (lf 909820593553129611)) (node (lf 3825541145) (lf 963865983540953134) (lf 3825541145) (lf 3825541145)) (node (lf 8191345281055680184474) (lf 1098983323579875366) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105569) (lf 101162049536012) (lf 2105569) (lf 2105569))) (node (node (lf 84628054252200188107194376) (lf 837748701165731856) (lf 1098993765584797778) (lf 84628054252200188107194376)) (node (lf 47834058006599) (lf 8043708267617806041160) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 7231952420594004721684) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 102260219002904) (lf 6509830169) (lf 6509830169)) (node (lf 7315628107) (lf 122604673597448) (lf 7315628107) (lf 7315628107)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 1008895936393117712) (lf 882806686598234148) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 2483134469) (lf 981884785264377910) (lf 93465468174378) (lf 2483134469)) (node (lf 1089973376620322978) (lf 9298140883638609985564) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400518164) (lf 81370840555540) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672121417788) (lf 8707836055084459556872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7600842263877932630150) (lf 1080983770423492698) (lf 1062960569982206012) (lf 7600842263877932630150)) (node (lf 1126004372998013082) (lf 1135007169977679926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057749) (lf 1062954527366152242) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490065) (lf 107759119400972) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 927820693713305616) (lf 33537051025421) (lf 33537051025421)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (node (lf 7047258149) (lf 972888576562495562) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 1098959680723976212) (lf 3391835) (lf 3391835))) (node (node (lf 1400995) (lf 1135017065582231576) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 990896930509520904) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952557) (lf 909801896485879816) (lf 17248952557) (lf 17248952557)) (node (lf 117658683621400) (lf 972885277557686308) (lf 117658683621400) (lf 117658683621400)))) (node (node (node (lf 11208302727) (lf 900825489529700416) (lf 9002983983354093436978) (lf 11208302727)) (node (lf 7852236857) (lf 963875879145439272) (lf 7852236857) (lf 7852236857)) (node (lf 1777753) (lf 108864469516324) (lf 1777753) (lf 1777753)) (node (lf 1056863) (lf 990873288056143884) (lf 1056863) (lf 1056863))) (node (node (lf 12013756563) (lf 1134986279256260624) (lf 9002902928456405270596) (lf 12013756563)) (node (lf 1581247) (lf 927843783457488954) (lf 1581247) (lf 1581247)) (node (lf 1135030266232520860) (lf 122608700391484) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473695) (lf 1062970465587003404) (lf 3473695) (lf 3473695))) (node (node (lf 120957017759892) (lf 8855419019271705673744) (lf 120957017759892) (lf 120957017759892)) (node (lf 5973286921) (lf 1135024762163740756) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 990910671653404760) (lf 16577781927) (lf 16577781927)) (node (lf 3244397) (lf 8117513229723985657876) (lf 3244397) (lf 3244397))) (node (node (lf 22542605918217) (lf 1080987063388209176) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510206993) (lf 105015306240012) (lf 6510206993) (lf 6510206993)) (node (lf 16980549875) (lf 9002758780282980319240) (lf 16980549875) (lf 16980549875)) (node (lf 927848736091652124) (lf 1062964968028782628) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 79791760605869320014209028) (lf 109962102210632) (lf 8117450199120411656248) (lf 79791760605869320014209028)) (node (lf 101717107859607) (lf 123151745450024) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 129749620613156) (lf 14564384969) (lf 14564384969)) (node (lf 2023615) (lf 828753594659684364) (lf 2023615) (lf 2023615))) (node (node (lf 3691192343) (lf 927820693310341136) (lf 8707854102468317904964) (lf 3691192343)) (node (lf 614467) (lf 8265069192104676802624) (lf 614467) (lf 614467)) (node (lf 123709890961569) (lf 891820491177246788) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506487) (lf 6789149498030877360148) (lf 3506487) (lf 3506487))) (node (node (lf 1269911) (lf 105557411561496) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 12818571276) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 666607512983797768) (lf 16040943787) (lf 16040943787)) (node (lf 878287698908119056) (lf 909818389160312868) (lf 878287698908119056) (lf 878287698908119056))) (node (node (lf 15772115115) (lf 7896044218846057807900) (lf 15772115115) (lf 15772115115)) (node (lf 102157552558725185994768402) (lf 118753631862796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248985305) (lf 8707691939896383438856) (lf 17248985305) (lf 17248985305)) (node (lf 10939433000) (lf 801732000116785190) (lf 10939433000) (lf 10939433000))))) (node (node (node (node (lf 1597575) (lf 981880387217866798) (lf 891803992664358950) (lf 1597575)) (node (lf 16174669969) (lf 8265069172313467502620) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 122605479100436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 8707754990291166740488) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301723147) (lf 117660831105108) (lf 972885277557686332) (lf 5301723147)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 860288695843356722) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 108856349261836) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 864770298930003984) (lf 1098997064119681112) (lf 6107389979)) (node (lf 118211393167559) (lf 963880277192114248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 945864779774967878) (lf 1892547) (lf 1892547)) (node (lf 3195219) (lf 7969822183543728963604) (lf 3195219) (lf 3195219))) (node (node (lf 10805813393) (lf 900825483422728216) (lf 10805813393) (lf 10805813393)) (node (lf 892997) (lf 105012487749640) (lf 892997) (lf 892997)) (node (lf 16175194319) (lf 7969660047360073564168) (lf 16175194319) (lf 16175194319)) (node (lf 1134996725959720976) (lf 1062950674377408548) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 4630814725) (lf 1080971125167358006) (lf 7969822200036403380274) (lf 4630814725)) (node (lf 4094107699) (lf 95663149137960) (lf 4094107699) (lf 4094107699)) (node (lf 103367511432038939215052822) (lf 1099000914557960212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180253) (lf 1098953083654569992) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731956873) (lf 1135030264486920288) (lf 1062968266563715132) (lf 9731956873)) (node (lf 68723839311931) (lf 8855446061760190873654) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 122607895019576) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 108858631045132) (lf 3424537) (lf 3424537))) (node (node (lf 51131384569869) (lf 8855364976076177129488) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 1008919572671791182) (lf 7047028807) (lf 7047028807)) (node (lf 6778560549) (lf 122609103339594) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 8117450179329202356244) (lf 3408225) (lf 3408225))) (node (node (lf 30239724216359) (lf 1008919572671741976) (lf 30239724216359) (lf 30239724216359)) (node (lf 999912930287337614) (lf 1062954524547579912) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 1062924286098178056) (lf 16577896691) (lf 16577896691)) (node (lf 131954482479128) (lf 1098986069003108388) (lf 131954482479128) (lf 131954482479128)))) (node (node (node (lf 11208417415) (lf 105564055699520) (lf 882806686598266936) (lf 11208417415)) (node (lf 4093943829) (lf 927851479636181032) (lf 4093943829) (lf 4093943829)) (node (lf 53332287348809) (lf 122609103093796) (lf 53332287348809) (lf 53332287348809)) (node (lf 974959) (lf 91262015537164) (lf 974959) (lf 974959))) (node (node (lf 1946361877) (lf 7379400270195359711248) (lf 8707773037675025088580) (lf 1946361877)) (node (lf 1581121) (lf 8265105217603160948794) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 115461539381308) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 747678904554389524) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 9298239956233342550032) (lf 778273) (lf 778273)) (node (lf 110514274869385) (lf 1080987063388209236) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1062972122102333528) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 8117540251321749930004) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 864776894657396764) (lf 57727112241161) (lf 57727112241161)) (node (lf 598033) (lf 122607894986764) (lf 598033) (lf 598033)) (node (lf 2023667) (lf 765686710423339016) (lf 2023667) (lf 2023667)) (node (lf 1080953531236483100) (lf 1062968266563715108) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 900799099506311300) (lf 981894683016511560) (lf 7969885253729721565240) (lf 900799099506311300)) (node (lf 9076653869361651925142) (lf 1080981565829988392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 860285396503117862) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 1062940778772611084) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 1008885487810969616) (lf 9003074065242245660740) (lf 14429642899)) (node (lf 1663171) (lf 1008911876090396736) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 1004413780731969604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375425) (lf 7969741118750436147220) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 119852807553048) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 105015306608690) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 828737101985054728) (lf 1941613) (lf 1941613)) (node (lf 878297594512916496) (lf 1062940778772611108) (lf 878297594512916496) (lf 878297594512916496))) (node (node (lf 1433647) (lf 7379562406379015110684) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 12818645004) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753999134936) (lf 972852292208787464) (lf 140753999134936) (lf 140753999134936)) (node (lf 119859854393384) (lf 7969822193439333613606) (lf 119859854393384) (lf 119859854393384))))) (node (node (node (node (lf 1597587) (lf 1080971124630487086) (lf 8117540261217354580006) (lf 1597587)) (node (lf 16174817425) (lf 1008892084881096732) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076821) (lf 909808494965243924) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072701) (lf 909801898499457032) (lf 2072701) (lf 2072701))) (node (node (lf 9731956871) (lf 131954482479188) (lf 1098986069003108412) (lf 9731956871)) (node (lf 94905178124558541550600218) (lf 864791189650931766) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 1004410480989077554) (lf 53332555816989) (lf 53332555816989)) (node (lf 3350935) (lf 6979813388) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 9298023783451228373008) (lf 14698127515) (lf 14698127515)) (node (lf 127008023109831) (lf 1135017065582329928) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 990900776048754758) (lf 1925283) (lf 1925283)) (node (lf 3539285) (lf 9002839851673342902292) (lf 3539285) (lf 3539285))) (node (node (lf 15100813457) (lf 1008911876090232856) (lf 15100813457) (lf 15100813457)) (node (lf 892941) (lf 891817738707189768) (lf 892941) (lf 892941)) (node (lf 16040911055) (lf 9002677715489687502856) (lf 16040911055) (lf 16040911055)) (node (lf 95668450738200) (lf 118753161871396) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 107762072748165) (lf 900827140340645946) (lf 972875381952970802) (lf 107762072748165)) (node (lf 4094058533) (lf 1008906378532012072) (lf 4094058533) (lf 4094058533)) (node (lf 119311441649815) (lf 122607492284452) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527069) (lf 801722100888010764) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5570207763) (lf 819734300642705424) (lf 1098999263142838332) (lf 5570207763)) (node (lf 4362575901) (lf 7896071256936496496698) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 1004411580903374904) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 111057654333452) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 1008885487811330064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57729259986953) (lf 8265123242996786741326) (lf 57729259986953) (lf 57729259986953)) (node (lf 134156258156740) (lf 1099000918181838922) (lf 134156258156740) (lf 134156258156740)) (node (lf 3539297) (lf 7748524305053594992660) (lf 3539297) (lf 3539297))) (node (node (lf 127005338427527) (lf 119852807913496) (lf 127005338427527) (lf 127005338427527)) (node (lf 647241) (lf 1099000913752653832) (lf 647241) (lf 647241)) (node (lf 16577880275) (lf 6789149491433807593480) (lf 16577880275) (lf 16577880275)) (node (lf 819744752848519196) (lf 1062958370958917668) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 990893079265771576) (lf 1122313)) (node (lf 11363464596172407341076) (lf 1080973869248479272) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 53332287332377) (lf 118760074313764) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105567) (lf 108856349065228) (lf 2105567) (lf 2105567))) (node (node (lf 83418980732527781374738436) (lf 8043483056850111528976) (lf 945863680867319876) (lf 83418980732527781374738436)) (node (lf 11806492703664705601568) (lf 900825484228100160) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 122610042732604) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 882786895388770324) (lf 3326247) (lf 3326247))) (node (node (lf 188431) (lf 864776894657298456) (lf 188431) (lf 188431)) (node (lf 972888033719779464) (lf 8855419057754612645974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282160193960214593576) (lf 1062972122370768988) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391869) (lf 9003001981259928535060) (lf 3391869) (lf 3391869))) (node (node (lf 57728185999369) (lf 1080949679992406044) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096329) (lf 107758515421196) (lf 7584096329) (lf 7584096329)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279)) (node (lf 107214061027368) (lf 1098999263142838308) (lf 107214061027368) (lf 107214061027368)))) (node (node (node (lf 109960827576452) (lf 1135017068199903304) (lf 8117513249515194957880) (lf 109960827576452)) (node (lf 4362543159) (lf 1080987063388209192) (lf 4362543159) (lf 4362543159)) (node (lf 138003542139091) (lf 122606687060006) (lf 138003542139091) (lf 138003542139091)) (node (lf 8657969249) (lf 97860561813516) (lf 8657969249) (lf 8657969249))) (node (node (lf 963870385950048390) (lf 8264925050528321617936) (lf 1098987168515031110) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 8265105220901695832128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1004421477313478724) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 801722101559345172) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 95663149137944) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 122608834625599) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091627) (lf 909801896485683208) (lf 139104396091627) (lf 139104396091627)) (node (lf 864780748316999696) (lf 97860561813540) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 11745452199) (lf 8265006121918684200988) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 129757338238988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753998905528) (lf 1098953083654209544) (lf 140753998905528) (lf 140753998905528)) (node (lf 131954482479144) (lf 909818389160493094) (lf 131954482479144) (lf 131954482479144)))))))
set_option maxRecDepth 524288 in
private def p27910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c13c427b85a609ea1fec2f907f90ac616882b085570b4415542a985a20aa20e4c1ad039107160d681c4839706b40e55135835e44d2116c1b1045908c60d8823087ff0be41ff41c3835a070a194c2f506511136271844c8897138c225444989c61122139c2d304e509de1698276846b06c411a422f836208ba119c1b1046507c60d781f086570bd4195432785ea0c9a191c2f506450c9617a832486f70bdc1bd437d85ee0df2201c2f9080511162718444888f138c22344f789be13da24ac4e1092912462708490891f1384247449389c2124a896c2f7225913d626f84f489e7137c27944f989be13e28fac2f523e9473e17c91ce8e6b138c39a414f8362053a8a9c2d322a5480e01e9140a403042439c86b78eb21ada0e3c551038d1c96377873d0e491bb63ac86eca03b04740a34ef59dea40728ffc147023e13228fec54f0bf147ee29d830aa3f315fc2c28524a3ef049c07251f580b6154419540a58152029401042ff85d60bfa8f9c517002e45ea8f8c4d70d0613aa895c125225545fe341845f0962036409b917f23dd470e8f485b0a1b7436c205842508423cca86dd0db0832105479a50db9e9a10b486d4a9d953a470c4b882871475470e14891c2a01b183c2628644953b265c54e82891495100617c84009deb47c477a842d201947c620c84151de547be0c382b5022604ea8f6c41921b9437e216841921bd1b2638186c8a3b706548ed4609822e18241f48478a3d71844155430980760c228f4c5950b26149209bc4d7031212c42754135a3d247ac09a81371add47ae6cc81311b0147a66c88d79026637e28f3c04f23cb00e403a50eb9e7a43ac20690e2a3c73d7c8788417221910062e38400a3c3046c0a351df89c6178c18e844aa03b3bec80e84172029477661b8d4d082e3442858cf2f2162105c84f440181a610028edc4d70d0613ac8b882de855b0b4415651d9809e01d28ebc0c908054756007801700e9474e01c80e323a3004c03a51cf89c2138c1fe51cd8a9e152c33a51cb881a105c70351c985f2032420051c78c220ab28b3c68722cd0b9e34582e6a38b0be420051c3930a0a144cb51c18a86011c2ae806d237f1d2c352c7330d4946f63f687ab052221528ddc03900f546e604a81fc855f0b4415751b785a2184415751b5823a052a8d9c52d0ab916762d0859d0a4911a6219846883cf06a404081e689f71a4c27d438f871e439c19f90c6871f0d2c19990fa871346cc1c48ead07163b3a1c4d1b3071e0e24758438f871e46ce7608ebd07423a9a8d8c39d07320e1c86951af8cc619642ff51ad85a216e42de82b0a3570e441c690eea3530b442dc85bd0555020e0d4808303cd1c2e399870a8d631bd435851a787420e8c6c251a58a26145430e51a38a16143430e51378aa244da8d0c0dd0275467e33486650cc606f413d8177041906fe3348665037e08321dcc4df01460ee28cec2cf0d2a0684173519b8d2a13e28ccc68b0c8d465e33e82dca32b45f43428674a3270bd427284e30655464634a84df034213ea8c7c0a30175463629285cf0b191016069840484cb0b2c132516d858e45b28c5c2f500aa02b419541c7835a016c10381c6a31309a489b518788a211644e25185823e046c1bc51838dee1b8e3b386e2a30305ac0be80baa2ff1cdc360c7610d8145f6306860b0a4945ee0d681c6a26f06b489b5179859e0b9a8bbc60f098a191a8bac58f036e07f2325c4e5015a192a8b9c4c50c9145c637f873b8e7a1cea8b7c2cb050a45b60ca82e0a2d7182408b829ca2d30b4430c91678b2619d28b2c4e105a2186c33a4307807a0c1a0a7c5c701a608c20a6c14d02ca053a8b1c54700920c528b0c0890a32145c28981f1024200828afc1cf03661d7603586a38daa1d74351515d8e8e1572300c6110ce917f6300865b0bf919063438640a2b71c843b386b2a2b30774035515783ba06ca842c39f21091d5e1cc906c8e9f1d5c3a751558b52156a8a9c5e701fa09da8a8c5c50c3608ca39ac5e701fa1122075c18902c613ac36587670e690396307849080ff03ac00580e480fb01fc003807ca29f137c27d514b85ee452a8a6d14501c1452e2ba808d06f5452630c82aa89ff13fc2ad5145818a030c0c046dd8aba451436e464b8b460ee2182c2f30609192632486590c9544c60d891308dbf13941dc469f8d3e1b7a387c2f306151a6634c870ea28f031c07351458eb61d1a8a0c2f322811b863ad86e08e330064074469d8d3a1c623a4c54306251a6e34d87488e231a6c388514385e60c228a0c53d061544fe3ad86dca27b15142ae46ad8ea61ab207dc0f701f6008289dc0f901ea008289cc60f023e124289bc05b03910b7e16382dea26b021410081f0a267031c1185131818e16f4118512f82ce05bc0a5512d8236047c1be5129874a424a893c16902e2052a85ed1271d420e8c85e5127874a0e8474e41b3834a06ca751c1ad0a2a08a40e5423da25208f48934e7f9cfe396c1238ea2847b08f47d38239208944ae330865903da0aba894d129049e08dc1258f8a847b08f41298f7ea24f449c894d129048609647be51299f3208fc81d51279f1a40cc1239064a24b2cb41ed892aa2470f4c1eb83bf126944861ea83d907862c4288fc40908363d3a88ed11d223e00940148e3aa23f44746c4802f1add4476013802d006635c288dc19505b9) (ReplayFast.packedGroup 6 0xe5c63652fd85da01ac1e8855aa5f700a4914515d80520cfc023915d0d320bb40d986d90d4a0f14035515d8a860cfc8ae52f985a20b5497bc575011a07c294dcc0d05a60b5494d850903894bd60039142a5e7002c38752f18a260dea94dd29b18191a8e35181b2a5370b4c16a870f000e070a891d29b22462c441e28928a5df0b4c16a855100b6072a976c35706110c462a18310a5d7014419452e980761c3a973c6610cde17e2972c0d30b8e08d23a7c56b0b1915f63a7857c8d9b1b9c36652e38b7a08ba392c725256d4b862dd863f0ba54b7e19f8543008e099a96ec53d061146ce198854323654b6e06480e6991f14f463dc35b061131de167829498731984169866f059e0a542fc4c0d981a31dc16982cf187208e414a8c7a981b0b44169822f250a16f46068c8f04ba30e296cc2d305aa4b5e02781c2a5ab0b0416352d385760b0455d52d1a5a24b4c58883d112514b4e1f283cd12414b464958b13079e2cb2914d229036517062e285c0a59f181c31752cd8122061409e52cb8d26466a964c19f09f54b1e0b78494a58b1b7c1dd921d86e24872961c1290c361242960c09d013e008295fc68f25751abe35781e4a57b044c303829c862b068418a52bb833613da95cc19f229d4ade2ea80f303711bce37686f2a56b12dc53952b381fa1132958c18f0219441608c814681a30e2439e90d3074a4412066c0d1019a0602957d1031d960e3487452ad896612d42568a22a5570634160867d051a0b72954c67d0c0a129c91752a785a204740c052a5823a0aba951c06524a14a86257845f23b54a7e2d180ad077509960798264a53b00f407351b9832a46e294dc3c107b60f4c4905299823a471a8d0c115094a468294bc1e9055d1b2e36586b702094a36946812304594a5602281a6a51b053c946822ea527035c0c1813aa523181431746bb8d761bba947c23322a2171c248528d8b8a1242945c03900ed4a26112916aa50f089414e5285818e08b2941c0fd08954a0617c82f7091d09962ea8264a4ff173406e8f5ea4fb05c436f527b8d9204f293cc6b70d9549de364862ca4eb05c42495271829a449c0a59271017549ce22f91eaa46b066c91a5271807201c4929526f8072039a30cc61903de0aba936c03921d60082935d0b91e4e10b484b5269a1d601d2933c03b0609499635b86fb03c9498e2c485b0a4c344dc1b2525f807249768a280e6a4b7047c261814aa4ab07b492a4737862e0d72397c72f0e6d11ee37a847aa4b30b7c09e92578d8e1bfa8cbc689232d49561138020a4a7046408d8020a4a303bc086524f823e052a926c5bb2391492e08e91b6a493196c3318646a48f07c40fa52458c22191a2e0c5c10ce9490e0cc91b4a483157491fc69b0da948f62b981f0a477186415752398c1e130432352138586484a91bc66b041948d634984f8a46714f48a152318cfa48be16f922d8c5e48ae3a086f8a4531b6c386522785ba46340865225a27609e2911c61b092948862c38524a43f03cc21b46c98d921d9208bc11708f5487618c8524a437013c8bd52198b3216c290bc53b06054856078810ca42719f416f52118aa20ca2907c17101754836302847aa417036409d5209862e0eec335844aa40f061c902c68105bd470626184f88d5f1abc37f5197898e465a8dcc68305bd46ae30784928eab1c043aa519b833e13e28cbc19b09f1463635d86fe88f30fa423c516f843201f28b3c59103f91a7634e8708a2bf066c8a7511b81e20422875c04b009a06023b3c59707751d862cb85b08ebf0c5c225475b81a6171c1194759800e004c07447538a6645723a8c539231903ae26b80ea8e930cfc8e047458052457a3a1d0db21d5182626c86088e7b0e4c8d547338c1a459a185c2f706151cc616691b8862b137c8cd42c7858e465a176c2ed0e910b86341916e83cb0b1c17041a983520792188c2ed0621099e176831483730b2c13341a7834e06e20fec2cd03f907ee16681fa85370b2414d41e38352078a381c2c722350b7616382dc85b70b1c16d42d9858e0b621f8c2f107e10c4e176831287db0bc41f643f585e20fd21f7c2f107dd11ee26c847a8e031c0c38046bd8e061af20b1c73d02c51b1e39e86c68deb1cf439846af8e7a1aba35dc73d0d751b6e37a86da8d4f1bd435346ab8e661aaa373c7530dcd1ba63ac86e88e471d6439147418ec21d7a397c7610e5d1c763b0871c8d2f1d9c34b472d8ece1cb2390c7670e411bc63b386f08dd71d9c375472b8ea21caa368c75b0da100163ad80048e2b1d6c38a45078e86141a368c7410a0d1b3e3a2850682c71b440b146cd8d9e058a365c6cd02c51a5e3658162800b1a5c00251fb807a1c3a14ec2c905390a7e164829e88f3136423c443589b610d221bc4db086d0fce17883f289d7135c275511f8846447a8fbc2f323f547c627091f6a3d706548f851d785a247aa184c2f30611039627080e489f7137c27d42e7859e0b9a8e3c2d1238d462617c91d6a2db15448c441bf8d0645b2041c565010502a605481bea30b0bdc8c244058b8e10128a8c1b122a145ae164916aa2c70bb48b1430785e60c1a8a4c2d1229144e62629138841b0b5410643bd89ca0ef2246c4e109190c0e179830286ff0bdc1bf437985ee0de21bbc2f706ed44ce0d89132876f13941db43b589ca0ed21ddc4e5077509d6169827484f3)) (q (ReplayFast.packedGroup 6 0x138c2709210a41f16f42e94fe586b23efa7dcc68105b51d2e915862c80df1a8c037470ba41e2fc495992fd05f64bbc5fd8fe50a5a3ee43a5870b25c20bfa97ec409245e2fb2977cbfb09c613945e581d103ba2f345c3804f23ea00e41ae807aa5672f145ee825717954a561348294a41f2fec7f2852d241e4bbc5e2803525664a52977d2ef09be05b40ba84e100fe052c97dc63f09914bbe9178bed17f6483c7f2852d180a4b8420a9294a45f138c270922ea5c300dc5e5529585fe4a5438352b3885a105c6028bed253716ec8e752958d363ee292cc147099548be06483fea4230be4202520fa41e2f5c5ee8bcb0be60964602520f83b62f2a5f2cbe523ea2f328aac4e109ca44662b583769fcb138c272832d06960cc45c38be51f7f01441924fb98a5a138c27291b317ca47d45e685450aba0cb41a5832500a22e1a761c689098e4aea75cca23093a2872751c61b02520aba71cc67d0c0a48ba6b7c05b2421359634685fe8c031a1c3004d2782ca483a691c2691d4608c2670cce1048e09246c44ce19b1a09746d2457984d208b223ac03b007a11d42bc8d9e99af1a342fb8cad8cd616c22bcc03b007a15e46c44475807611d412e8cac999711c427d4cad84b636a2603c60f091911d601d84751b71140628a81c888eb095c6ff43f58ad60dea1b6c57506f90c062948c0700c348fc0d94003807600f40118009000e14f429d830106da000c20c80611c720e7c6c34061800e00240118003083232b40308ed50832149c73681dd0a1606cc36a869b0a120fd42808ce487eb07740d986d30d321b6435286d50d36303475c832908621c5405f83f508ea0df41c28ec280c3001c004802300061064030839f1fc9018600380090046000c20c8cad0a4e07740d986d90d4a1aac1a880b300de01ac00080d900c2024a656cccb1fc5000e0018cac995f0ea434686748007000c6ce83f3873e35ba001c50b0a4e14241f98387073e000a436c4c9023e134a38dc4c909a61b3e08f84948753176c23940039eca3ba47a485b303ba455c1be837b0da61b6423a83a90d321c54352869f1e820ca421883f506a202cc001806a87e7149c7298e3b0e361b5434d81dd06a216a42af436d8a1614240118009000e32bc1f986cf06da394c71d8e550b661c6c36986990e2a21b41c28e4890db0df41bd847507520fb434f84310652391a38dc1dd0a4e06ca1b6c50b0a4e1424178839f1eca3ba42d981a503ba1c6c7a0836d0da606ca1b6c5430d321b4434f836d07520dec7a4471b83ba16cc194843103660e1c3698f490e2a0df423a83ec8d9f36246cf857984b236421f9c00b0012001c66b83f304ba35c41cf8db687e733841f9825d073e15e234fc543067e011c189457984923e221f9c50904ba0fcc0ef81d7073e3e5c6868f7687e71424293825d0b6602fc286850b05e2096c12a82310d3e1c4c38d874d07e20fcc218847506520df46918543067e011c189855b10da0dac36785791f8d348e7df83931f711a7e131869f19de3dac1348f8c9a1b09a40e44d058c22190a677c5452529338612e825b1cb5335e66b8ce11b0d33961a8915499c339b40ee835114b1335e1cf8fe504ae4312668c269046132be6568caf22320e7c7694ccb84ae430a657ccaf04ba3f82657c39f04ba39a2656cf61073e3942650c08b011a0aba636c5e7256531a6191832b00a20d9a631c02f005235ea62cc47d23112f660c3925897832f045ec4bcf8c7e2f1e29c85d297832f1c5e0823f179d313e081806c988b14e49704bc197822f1a600c2ff0d3a0fc25e0c2d105a64a145e082d105a6097411785bd180130e616a82cf044130361a88543008e4bf2603c5430b520cdc2ad4bf780d646fc2ad4baf8a86156a5d4c2d5059e46045cdc5b104412e5e0e2850925ea070a5cac2d5059e46041104b8b8b7647120d5c51b03e1010694d8041035614bc2968c488357341429b8c6880834a6c60681ab008119be289858c83572e4c0d58c49193a099e11f8cca835730e40d58b93187a2e546208267180e090462242678a724bbc62792d91716011c0158c690662150c0bc866f0be6112c62f8baf0c7e318c20d82ff0e0a1a641338433249a31625cac237188906ae5d481ab047e08e45ca8c390a722e6c5cb4baf85a60b545d785d2976f001c00980e6972f00dc9778ce519a232d419885f319b64b645cb92fb05fe10242e985bb19ad2e6e01b92ef0c7e33946688cb519c20cc42f98cdb08360bfc97d92d9172d2e5696c8ce503ba2e5a0d5cb9325de06ac6568b9b03ba4b645ca4b9b806e2e6c0d94ba98b9630e25cdc6d50d3646ca020c2d105a60b540208b9b1752004c11a8baf8a2a07125d4c2d305aa070a5cfc047020201b25cdcc9d072e32ba5c9c2d105a60b54283c22f045a1454176c01303950bae16882d31a1a4b8c64e41ab85a20b4c65092e31a4d01060208d051aca0e945fb404198da010496c8b9a8083010496c8bb680830e2c17592f90082158c5c9404187160bac02085b503550bae96c8ba483570b4c16a81c3038a4b64008851317520df423e83a1175d01061c582eb19de06ac283871125de0b4c16a81c3038a4b6402080110a262e7c5d2837b06620ea41764cefa5de0b4c16a85410a86072c0278b9e97274b645c94c6d99de07746364cefa5de4bfc67783971a454bfe8ae8c6d9892) (ReplayFast.packedGroup 6 0x14142af929b04ae09443588cfb197610342f98cfe8d634a6c20b8cd88d430f0c533455f8a0a01b42af825d1a21157e282806d01aa138c270842d23ba0be420286b08a0b01b42828c4d085a31d2280c0130a011416282929b18b914160368417189913f61b0847280db01b428691cf0a7a14ec9708505083213f2036c06d18f600ec8fb92e10abe10942068505253613f22afcd31070a355a282cd2d070a352227ecd3f070a35b2036c09709c6138403684fd25e60ffa27ec4fd1756106469b8bbe89fb035488e92e102fe05b427e8bcb18ae317405d893089fb14bc0ee80db0e9101b6282855f12ea13f42098c5d17560774014833f008e1a8403681010be6330a350c6a10d321a7c1d592e11a5913f628289750086319c5d8852f03ba0cfc27e86a10d4e1a643a6869f0786156a27ec5f309f925d64ba8d63083235124bac42b082635322afc2f309c61384202929b0abe10ac386cc750d630914659455f98ce358c1238caa8a0b141494d855f1ac610946a8455f8856107c6ad45058a0a107c2098d408a0b35142068d5089fb33145d88027173d025e04b84e309ca4c5204bccb1012e347412e82511a0617cc60741a58052349204bc0971722040c0ee84df09c6037e4bc897508a225ca04bc09719a6025c5e28c5304ae069204bc4e309ca47d461d80970ac2139427191f504ae31fa04bc4e509c647d49848c81012e035435483971919025e32f866d012e3f942fb40979a06037c62940438a8215142a180431722464c5dd850509fa025a282c5410a8a150c0218b91232634548c98cbe808715142a185051906010c04b8bbb047e30ca282c5450a86010c04b84e309ca47d45dd84fd847e334a021c043089e197c33685ff0086113c32f866d0bee13f42de850504ae2eea282c5450a86150427184e51842320c281c2690462004c68644fd8a86151465840438a8615140218d031776037e12c8c92812f138c2728ca28087150c2a28d1d0be6150c2a2817b09c619b42728c0f17ca340c0218561177608e467b91f504f244c463c40438a86151460781010a8615145f28d0303be34745bf8cf3069600ac5b984fd0a06141426f84e109ca4a6c5d18417017e0bfc4e089b1137e1c143868707012e1ac4353869b01be01b42af8115093e010c33f80ea96ff150c2a2854119922dfc68acc0f19ef150c5dd824b19a52f961298bba96ff2f942a08cc90a8615145bf854304b6334a664c4e309ca0d541914b7f8be6340a5b9c4e309ca2dfc8fa8b72997f320c0278d0c9963079c5e24ca3994647d463c4c998cda197c2ff4ba389c6139464391f51a312e4627184e5174647d45c84c958cbe19b42fc4c9399a630ce27184e5184347d463f4c0f89c6139465f91f518f92f960f389330a8a150c5e2c4e309ca2f92351c6a300d92eee27184e5262d1c6638c82390496326a38cccb7047e3262385c6a70e251aa62b081e70d52079c38546d1a4061582354d20317c11596134822e8ac3079c5e245578e8e155a178c33b066233fa177c28d0212463416e41e785de45541cf8c71034b0bbc4998565181e0e7c61981e7034a48bc6a441e789c613942a285431841069627084e5034a14bc17881e70ac20dda178c081005e14bc27084e50d521b4c0d98d2503a22eec646803923ce02c4049812d0e320de20f3c2f10dc21b440f385b50b660a5c6588d671ad91d160228744981f0bbc9808565181e4c0464a930109c213941bb850b23f60e946494565a2aa0bbe98982ef19920e4c2b24ce5a612314a66ac03923a2039a2b2cd3b126633242948c5719aa33942b281b299cb24cc68a85290daa1a6c6728ba700720e9467b853d22860cb48abc5a90aad339636a869b1a2a14a40ee8ce499ab34fc12c8cd49a7700bc62b839319913496297915699930e1c69d4ca58a5e06ca610cd2523ea32322bcc27904610bbe610931305de4c1498c42ef89be138497d82ee8acb076c0e88ca485df4c141778d3f071a3442177c39905de4c141238c9e85df4c14499866702ea4acc06391eb03e60abc98c81a50a5e15e4369839919ee344467d8cf319260bbc2d985650da115e6017852f03664c6c0ed81d1199215e4648531b805e14bc0d981db03a209641168cb704d231fa98ccc4d071a315a98bc5450a864c5661d91f518a547ae2de8bcea2e3065434181e522e247aa989cc21185b05b40ba814709be13842654c21985a3082498c3ab016624c2616c39d1859345627184e50a8a150c64291f51a2949e693c81069fcb138c2728fe499e7138c27285450a8632048fa8cf29a3b138c2728c8923ea347292cc0391a57013c03d4d0389c6139464891f51a5530b66998d03260a30b2681c3931abd30b61c68d02984330b41c88c209acf16f4660c0c70465329666a823f190a33046528269226134de26f816d02ea1384901925897f7117c59943138092151c18943f18b6a0fc2499cbfb070e0e7c69b91551acd24c627184e109ca24c41f48932a62304b403f530f81e2063c22c867b261b4804275519380a2464a984c4e309ca4c22985c4df09c24bea984c05106ae0c92983c16d02ea138406a8133029211dc2098a1ca60b14ec8fd530380160ffa980c4e109ca02342ba837ea5ff16f411952ef8166236a970c4e109ca0de41bb80090a161c3a04cc3d91371025e04b8099000948ae915862aa567))) (q (q (ReplayFast.packedGroup 6 0x65c4984e1988e217da70ad15b0219384607b84029adb05bc13d4d6381b21ec26afc493091a048c8e24d5ba31a1ec26abcba31dcd35461a5833f1f51352622c8b4c9947011c6518bae9a8b451407f4d4187922bba037c02900dd34fe06781808c4f189c311908a9a7704a409084029a6f00a40d2833f008e1d72698c0fd04f134b623685fe8daf38d4879833321f915f62be86d69a4b059c2254d1da20e3b441c690f299c30334201415381ae04120a8cce11b3e09146ef413f827e05440a0410f806606ca085c10f02a6042a68cc1590275345647c88ef1a230f3447b4d03831a489a67fc75b04f533ee7da8e6b071a3f1a67bc97101ae2762679c97b14e2117c53f4c95992a3ed41cc8e6a99df2c141e08af099c704a41584cc980b645ea662caf1078e2c12658c0571961330e6708db892a724dc1e08952956703c40778ab2997f386471b83311c1d32ee02c843f06511ac606b86b0996f0024008807a8a7f17cc29f4cb3809e013413d4cb184de072221bc5d5061e10da655c0db0211329e19f834b2199328e8df806a993f082c2d24c9b9d320e2c74a4c9999323eac1c98e5c99330e941c58e60992b0e5c1cf8e5c99270e347504c91832e051a646c051064d0bc633e82f0991700bc1804c8983164a8a643c4bd24fd2dfe0678b7e990b00bc0d9460185a21802641c2cd22e932060eb8cee98c700dc6314c7f857a4af263ec19b238131e60c3921298cf066c92d47038d061c0a62bc0a30ecd314e2709138909b314c62b884d056a1f6a62bc2b705861f0a629c83d10ce0af43e24c3b866e0d0c7d44c3388fa0df2616c49924e530860cb9270981f01441ac91ba9803179c9414bed83d23a8a5f2c4c324692efe5df92d097af047c2484bcd979a0d4419b8e10979b43e419c8e26978b0164192438f871e384c1978e06977f2efc5e283cb07c62d0a5e2cbbf126a0f244a94bbf87c20f7c1e38936977701540c04bb187a60f5c1ea895297572eac782823f1dc52eae12b82411f052e7e0cb809f03012e465cf8bab17220cdc7054bab97562e7e1a28b9e97572e447004ba7865e0d0c87f4ba39746414c12e8f069747091c1228f62973f0d4419c90ca97230d0c1978e1496ff05d40b98b738b8208ca498c4e5014606023d8c18d02111ebe0d682f50aa245f23b1c7af0f621492395c1870322063445d47098e12037406b899a8e13257c06d89f88da336c46ed823f1bed1ac61f484a51e9d16d611282608aeb15d404684c506f914162cd852488f7199436f446983421a5427b4405811612141be43f18d0a17da178c4a70c0a4a44954876302a211ea0bfc19922f104ce50983cd145102f612e8249187d01b60bf80bd00da2fc469b8d51072234c48aa83a71aad01b605e929b00da04cc69b8d448267025c05e806d0866138c0b6817509ca34dc9018bf50ac2052409982f10782284a178cbf50262338a099c4df09c613842728b3b16ba0dac69980c1a2aa0e7c6af406d812e01b4203843309be138c2748b4a80db125c94d84df02da05d45f681e70266035403681490d6102f60bf80bd03ce2fc41f880bd0ac248bc0f385050a5a05fc04b82f117a62fb45e592fd0b6a0304219803718010fc60bf80bd0ac210148988269193102f6282817f012e0bc43688931017a4acc036852d006a0bfc384872b012e0fc412b846919b10fc62348c5c817b025c0bf89310da2141403682f10a5a00d417f87090e5602f40368097048a4a6c2348ca6817b025c0bf89310a0a01b4178852d006a0bfc3828715187e02f494d824518ba10cc1f846d18da224c60bf8c6104ae337a368c06d02fe025c178830d06ba137c2718b1708b22c6a354c5bd19a11416282929b19f51416368809702fe33fc219806d05e2138c58b8097061a0d720bfc6a902fe1414368c1e717c11416354817f189a10141288cbb048a141464f417f8da22dfc647893100da025c0bf816d01762e441d592e116e62fa25c8c33f0086137c272869f166e24bc34c80b307ca1d1c5e5852f0ab52dfe6478b7f170f079c5c34b7fa536323c5d58b871a6e4b845d89307174d2dce05988f092eb3ae450f49318d5225d449881e70be62f5a498c6a900da2dcc0ee8931191e095c6674b7382da05d406a814702fe31346238bcb191e04c45c780bb25dd25d60ed81df189a323c5c746a992ea1aa40ed8c47179609340f346a992ea025c3548251154f093462346a983ce1aa45e58bff006e0c024bac5f30e9924c612b8b988e9b310c5eb81e70e93095c65b4725a4520bfa333c667187e095c64d4667848a090462345058cce05d42de8269046208bc00985048abf2ce45ab83cf128110163a48725192201b404b840519020cc43a6852d05fe1c1c34d855f191217cc8d98c7d03b630ea392c25b18fd10162028c8700da035404b84e109ca4b8464283ab166a11dc6168c8a880b01b42af809702f6138c33684e109ca0be41f3840504f64a6c8e783ff192a146c00c827d06fe32141d58b33154e175407987250869157e2af874983ce2f322afc55f012e0cec271806d0e92321c2198b168e93138c27087488e9b00dc61d474985f2101494d8c79049232422afcbcd0e92321404b81e700da1d342af8c8a8e9b079c06a8c2c8e93025c227830d25c20d72358c4e9143d157e26f84e5075613a459b4505838607fc157406d80da) (ReplayFast.packedGroup 6 0x4ece197834321494ec61ea83d3077e2d0a9d7c53b06114eb608693aba31a0b629d4c549075a32329d3c04f26f94e5e25484b516a14d869b09396a74b403c0988ef29d53106475453a387023982887d10f082e3d8a8f8d1f11cb54e7620a842d273a07447a853a19dea4dc49cfcef303a2437c87a5377a73a4ddc775539d882a10b4770539ba18640240e88fa6a7333ff47cd81d121354e1687a81d120293bce76f8ef303a23ce273cce791cda0744769500f9ce639740e88eae9f63403c7d881d121d91a869c283d90d412b1e56383c315954e5e50283c31419409e0cf918e9ee703641b583e91e8937266e48f7303ba073c81353958a9607126a4cd4913864e4e22889ca9a93117c6a45391a00237dc0e78f9ea71f4214745538d87aa29fa9c5c45514e94e261ec8a52a70f15241b24c9f8a96327a811ce2d1b8e07446d84e2f9c5e408c0e78fd6a70b29a41e08a7e9ed30e141cf83971d4d38d61cf83851d7537366e690291fc2073c71a4dcd9ed236dc0e88dcc9ed307747b453839bd20d4484153819fe6075c830531794ae29741e68a5ea6274c5c989537f814202ea9bcc06902194dce6be83311b0543fe1a5833321fd47c67cd838d1f393fe68f883f49b9337246d981d11c613f1673481cf1ce935ce6b981d11b053e5673481d71cad3dce7ed81d71ee53dd677a81cf26e514ce2998fe29edf3f140eb8f6e9ed33ddc0eb8fe09b4f3c3c78f84151e29074e0e98f691b6a36840ea8da69ed33da40ed81cd1b953da69bc8dec83a73da40ef81d303b23dd27b4cff91ed2075c7ca4ff983ba073c7fc537d8a9645ea9bdc54b040e45ea9bcc1d11b7d42069bc842d082e42029bcd075083241aa714ce291b26365420a8d9e9c534de421684171c514de670784191c094dde20b8fd0a6eb3ecc7b681d71b5537069ba8dfb1b5207446e05375a6ea3e8c0eb8f6aa6eb073c0ee9004a6e73bd40eb8fe321be3b9a9b8cfad1dbe10647db536f963a2c2c1e68b1aa6db0f6458e536b8a5e1d129b4ca5f0786295a9b3cb2308aa26aa9afc2b526bd4d961e983d5116140c61ea83bf14d1375e1e08b129bab40c46ea83431bad40c61a89030a68f4d1c6fd83431be14d1e1a8834521354cce2e3933283134d1c0c453638cca19743235351a6a20f641ea8ae2a6c30f541df8a18a6bf044c5ec507b9d220e1c83d522986860cdc8334189831248a29aec0cd07fd4d6e0ca818d13554d668908b2ca6a706343d94d419e9e105479b4cc5998a2b8c9a98ae4998b33141ef8d40a6af0eac43553558d02079275bc3331d6d40c61a29030a6a70f3456e535195ca0f4c58245ab8d0216aa9a7c6810b561d54902534d82ce05dc05d534ba1560e0484c534985ea0bcc1af5347831206340c38968a68b4d1415b82c313e14d1656c82b514654ca60f492a4a417181c08986c98d9218ba39ec8d3123d0e2633986710ade07c49948085030103461c480d10e7a0e9c1d190d6834f01240d3490b897a482a469c8d311aa0af448553438af64b3a9a0c2b90576280a82dd05720c60e2c82d414181ae0502469c2b70586234a99fc3c516854cf60c6818311a94cee2b3858c93fb12744fe53399e1a40cc1228f8ca66f162c292533587b22472999c0d308053496692914ea663199432e8642a65f1d6c39a51078cca19ac8835273a65e49cc4d5532f87be0f244db532d85722aea995c6730ce2032c69f532981124c1a993c9ff15820af458353258192038a991c2b713d54c862a4832aa63f0e3479d531d8b7a08c2977c0a3076d2b0e9778ac30572280298dc3c3142d4c6698c8351066e384a98cce2d067243ea0c4c1950312063c4af5317a62e0d1c1a98df0a62f426c1a48dfaa62b2c241628a00a62742d484b834b1bed4c1e2b781f0a6031524191405d813e03e402e52f38a124bca97ecb0914020af45614aa381e203bc551515ba366456a97dc851077e21524fac2b3057e0b044fa5229933e060c4ff4141857e48a492b814099df33bc1ec83c315dd4bce28585a4a5df0afc15989f2a5a30afc1608a34a57b15b41bd52b390a20afc3e548ef87b60f0447752a3800e00240575291844a0992941c32b06c9218606e8968893f21841e0885481d7127c08a80eaa4ff035c06d89e6a4e70f344d251a1857e4682634cc6906b9496e92d92b6a4e306dc95b525b8d764ac28e7c67b239d48a60c382bf05b9489e75184caa427145428d85a49a33035c15f81831a320b72900c0d9031a0b0c25e82c71a331bec37f86b70d8e34628f3c1670891470613b827501f245ea114c6650cd608a48e0827aa3bb11c495c51cf831e117c06d84af261947060b782b0a15f06b40d882749a333464084475d80521d740d245058b3e1412649d0af192642728d9c2f905ea11128c9c25b1fb104de22f818f01b2480409b51759f7a0ccc7d9515b81f6112a708c44b1c22111289cd1c50929441e24a816f089943f606d89da8d931b2409d50f98b9a3d9214dc607053518c625c85cd0c613ed625c82fd01b617347da8108974f2e9c87a8337219d3ed6217871d0d69386607e827a886b03cc21a4d5781ae036c5104cc38cba19ac70c4ba3852617e2385cba31aae3ed47f1406b808e4b7c385806a82a3054466150cd9ec60d0c79e4fe580a20eda7dac24904ba3e1a7d4c32f1f653ae633d84af09d5389e1f484349263)) (q (ReplayFast.packedGroup 6 0x1c4626c84d70b2e11b436dcb290d930f545b346a781160df22d9c66b075a113205fc345176901ae05f806b18d60964673455796ea2ddc569829916f511969b2887886170e5c625406b80d60e5c1858c4a87df10e423e8c330a360ff21f6c1ff19910c461088cc886170c4418586db06aa0c0a188c30b00d60e5c36d8311066e0d446788c7b17410c4605f806b072e1b6c1f68cf1073e0c421f6c06b0b5202fc2958556862347ec353430b817e01ac1cb85a90a561b6c18883ed070a155c6788d1306160c0c01d836487db0cdc1a68d1a862302fc03583970b660fb426d84d719fa33e41a6840b062211921f6c5b30db60fb41a8834d07dd0fb636d80bf07da47ec614825b19b90fb636d80bf07da109420591fb18450fb605f86db18e61ca438a83ed23f6308c12e8c5a8b6701ac1cf839b070a02fc5f98be708fa4ccc5e4824717a10fbe9768bac80d702fc1f785b300d64c1435344678d1e13ca035c3ef00d61b6c974406b87de16cc982806a862334f41f6406b88ce0fbc2d9806b06220e7436d80bf0e1e485c364871101662e2412e8b8c8e23136c26b8711062e2d2c813893a8e23137426b8b3723ba24ba364c38700121c5c05986c907ea34bc2128c1e8d931c5c38884db09ae0c5c3648947231e27240cb8a2701b230240ee8a748d93136426d9027232224644a284db0986130446e894b0caa05740ab864f09b60b0c46480d90d911c5e5d6842517111c4e16192308e2330ac2128d4e8d3b15ac292431180d61b6c1b2830280d71b6c05f83110e1e485c9828c7b00460d54353806b083210ac34e46a796de2f0a34ec6db0e1e0024982869d017d01ae26d8b89181230740ee80b300d51a765f1838704ba30ac611940d183d0c4636d80bf0d3a1c3c0048023007a00ec90b83550e220fb438b83110e261a9c5f1825d17862e24059804722b12f8e5e48c5b18ca0e1ca068c548e2f347c5f18d17070e503468947118e2e1c441888c1d04ba314234ec6db0e1e02fc01e869d073a2dbe12e8bc88d3b0e745e145b387de1b6c05f91fb1862097463743ef986a0e642338c3517fa02fc1cc8395070235a42b5852b17e60fbc5f585b3006e2f221f7c47d1866002400c808701160fbc5f784210d390fbe5b784d50d3a0ffc216843b07de2f0a6b4c39917cd35862d68674986b30d405f4d598d124ae21dcc5970771119e36d80bf065a0d0c19b8351069a0c0c678846717392f6e34484f28db71b6c5ed80be9a97137426d84d7167634a62cb8d0f8d1a16c2666c5db0bed31ce26d84d708c92f6e29d8c73073e2f2412c8bda98e731bc12c8ce88aaf150c18886990aad31661ab83048db702fc36d8c3498970e7c5ef4c35989609646664c1b801201d25dec39b1a111b6e36d8bbc98070e5c6ae4bf9872a35725dec399072a2fca36dc399179202fc36d850d0a4e00dc2d98399070209745f58bc318b22f9a34ec4dd09b2136c26b8b19166a2d245a8831708d60d722d9c41505fe1a741f6c4d909b616cc1f646db8db60d0c1cc8bf88db7341c19b8cf106a22e741a6846799fa312c12e8c0f18350fbe0c08145264902fe05f832d280e0fbc68740bf817e501c68740bf817e0fbe1f78302817f4b7c5de8d69281230d46018d4b017e356469486db18e502fe26d84d70206103423380bf1a7b1c543944c0387de300c1cf8387073a35ac69e8d610ad630cca07c0090e1d50362b58c32a5bf00ec38783ef8a7635ac1cf8c028623137426d8310817f136426d80bf07dd34a626d835b06aa2ef496f8d2881930324010540b8d261d82a04cc03280e343c1cf93051ad5501e1cc8c028db71c4c36d81a4a80b173c2e88504a4430b4c2ee86748aa31604910436d811a0db202dc05b0aa15006349859709f205a41dd5175a80209741238f009aa350146a891748aa3154419354059b6a36ac1988daca807178c22554019dbe09247c053ff8b8208ba9fec9d900c625822dfc5c30b7e19d29fdc5b90b6e19d29fcc6110561459e04d9166a7ef06dc39846c18d821be416c53f58bb2175c2924c8983220a1c9328c88a66f160c99b51f98d1a47e42eb85cf0bf14fce2ed93f1862e1d7c0bb83baa7df46349aa53ed8c1e182c331846f07e21744708831d22f9006e00d837ca7d7173c1f853e98bb6112a1fdc3fb09294f9e34793e588e213ca1bfc56b06fd4f8e191930127b7153433a52d3a5a64f6a9f0c1ad041948de91b827aa7bf0aec1608abca7bb064416f53db95ce0acc56653d98b760ff2887d10f21e94f5e01e8304a7ab0b0433e874b25554f4e33286590b6133fe07e8c010e6a332467f406d80da24ca9e8c68f229d4f3e4368c9109a54f2617a93c8a68b275c52a82bd148528d615b8a34a64f4d14993420b84164e9a516c4b1093228b2914d22920e20cbc83c4c9f8ade327a99ec18b2679477634791dc9a63179c6984cc98aa233229e6d3cd03b607547b853cd9faa073481053cb873e0e1474453c98a9214929e2d3c5072e4f1e1cf8e84a78b41cc1cc8e90a787002c009807a9ed34c1c0fa4ec19ed23b0286bc56d06ed3b0676083870732435a760ceb107023b029e0d0071f4a074486053bf94be0f6452e53bd801a005403d53bb83a2443a9dcc74321b6108c2048f549a9335245ab5001a16a40040e88f9ea76f2c741e18b0aa7433bd49d08399273a39e29dac03b23ed) (ReplayFast.packedGroup 6 0x2324161927725991c460bc806b0b9619540ae81570c9e136c1dc93d513f51ad603584d509b622a44a583dd16ca165c3b393fb0dbe0c6434e85b08773172c1d8c2c5121505860bc806b076231f44278715124a05840bc84db07ae0f54464821d139505860bc806b109e1c5463e84d509b617a445580bf25d614242cf894d02c20ee438883d70e9e087446e416180d602fc02f844f18fa172c0ab816101b2041c35a871d1412125c17e842e9413466c5ba494d8c1e130433a816b09f12496035884f0b9619540ae81570c9e136c50485f31352253459384c11249253648582c3233a2b8238acc7d00d6172c32a815d02ae193c26d919109e613043e48ae1141226a459386c98586242a1d8c17909b2136c59084d902f2136c38a417982f205a40bb80a307621b2426c84d7129a1d7c1eb8b288ebf176c237875e947f0d749748364887b14e42d840bf887a02fc68343b182f205a41d886c988da453a247cd4f073a2fba1d8c3b102f2176c22544899a4224a2220c6630882339a225c0a302fa05dc26a867508960bd418f83af062e135c5f98d6b0c2d112e226848907690ec60bc80a302ee01ac33583b30762112c22682f90b7611b42cb84d71ad6308a21ec34306a22e720bccb790d9227340bc846f087a0edc5be83ba887b01ac42786c9147e05e421c843d17020eb469e848f0c7e2d7a5c0c60f00d6135436f87110cea18fc0b98490947f05e42378a3e90eb059c0a3471390ea1c4a55ac8f707ba29fa1fcc37305ee03ec01083f90b6528fe5bc86c9139a05e4227806b0c9e135c4278ab506e217cc2f48b7d07760c8438885390b1a086c109821d22f601f469881d3147e29744bc88f7191229425bec37105ee01ac42784d70b2e0eb423288ab0ea22cb48838b5e96f311b40bc471190ea1c425afcd0907322ff255ac6df1a7a35ac2cb933b1a71242e25e9277121521d61ca8bbc8e231c4426a867509061c4e6018d008e232df41cb8b808d9305e436486df076e0c5c38846c982f211bc0bc806b09b2135c42786c9087222ac43a46c98e261b240bc49cd8b3e0c7c1dd48ab96be0d0c19b8cf090f3050c07146c980d6136426b85f308da27344558b2910f20eec18f869d0b621b224a7ccc7068632e243ccb29075a213c636922905062ad2389c17900d6136426a84d70b7a1c4c23788750be611b48a989cd156a0a0c5bc8cc727f60cdc1d68cbc8e2705e426c84d7076e0c5c389887588da2ca2389c7130f0f14345e8471386861c4c67a838717bd1c4e286830282f301ac26c84d70e2605e433585970f0e16ec66e8449062e059c8a786da8f0f19ac8d9859b00d6384418b8321075a1e1c29e9143001a4f223c3c8751ad614120bcc71300d6135436f83bb02f20c5c18f87868f93354c3e48cfc8f0f01ac42787870aee136443c92b90b62253a43cc4d909ae2ca417e8c4a90eb136426b800d10ea22ac5d692b900ed213e29e83028f0f0bdc03587870a7215ac00d47879a1235542118409186246246a3469d85ee14e434e471380d6135426b87870dbe0eec17b8371062e0c7c68b830319f205e4292871319fa357443c87c9869a341a389c65502ae135c17e839510f24644279915f0982213c3e4871310fd05e69fd85bb02f133e63c386df07760c5c68b839719f105e62db8179089133e636f83bb062e0c0c26a8b7d19fa456467c8441091219d28acc4d516fa101c68084830bb619d268bc06b09ae14f429c85b117f2345c67e8d07069a16a45968d5d89e611f46394d1780d614f429c839717f334246aa84090836351c23e8d5c8f0f01ac26b85971a261e1c29e85391ad611f41d684f31a2e0d74596910717f23422883c3970b52341a3c3c06b1a2616ec33591b30b36167c3c385249aa70d0c1a08d529ad701ac29c853d176934e669c83811a11344e3358d1319b91e1e2cb866b001a1c3c3c384f3229e13040b3933b08960eb476047878b2e135c39b84648bbf1e243c38bc90bbe19ac28283f70891177e30b86750dbe177c1b8852498cb05743278c649ad30f744974d3d870a0e5c67a4d358cba196c9f84bc98a2a146418f8d1e976b2ed45e48cf49a5f048c01044458bb61112690c3dd1659347e28283b507760dc40bb94030a49346e1818d179a2e33f41978d1a9a2f0cd41a08cf0975b345c67e83451759345e1a78341173911ee0b7817708f61252689c665075a4b1c2244ce782e20ebc24a4cdd888e11140bb866b077531460cb918e89f713ec349819b18a131ce9e885db23cd31be91682dc8037006c2924c6b8bb61122632c2c301222f62628c4d109e5253e4a78c511655253e1eb83d5129d316e34792b898ab05a49e84c5187ba249a61ac65d0bed30ce1da83b70cd630a60bb844c9847141445883dd0f1d307e1ee89469813183c24a4bf390f20f5c3c74beb876a0edc3329274891f1234247866524f92f9e094922297a30c0c5e84be389b2135c5a84a2989b6135c5a543b989ba136c5048a1307aa0f5c51483b911b92f4669a83811a0d2f261c28d08976b0e641c08be697430ed436f8439063e05c430b8494971b441c1da46178c26185c2924b778b2e1b7a492c4db0d1e13e48cd819b16ea2494504809109762fca5bac4db07ae0bf446e84bb1a012dbe307864496bf34841978d068e53028c1dd4717962e0f5c49d471587aa0f5c5af821d1289)))) (q (q (q (ReplayFast.packedGroup 6 0x19540ae81570c9e2cdc18e93eb168a0ec44db431d89ba135c0b08b370896136c59d85db08ca0c742208a17087a222c44484d9167e01ac2e5865509aa05740ab864f0a4a26dc06c807f16e230bc2498b45232a1ccc2b38b430b5230c2249c90b057a2b440f78ea286170c2c5af448f824e34ba225c46502c2123c26b84dd16221f2402d84db167601ac2f98d31129e26dc2258aa8891f213c0354465887a137426b816108ca2c4468d84d702c213744db84d702c213742328b110882285c21e806b166e22ac06c8c8f228600f460e8339171111960b0843d147e136c26b84dd0925112e1448a668883136c26b84dd02c22cec24785b70f922c44220831d0db511062f185b7091e137426b816109b22cfc23284c5168a2cdc24b811f087a222c44484db167601ac2e586550c9e185c29285bb0d9e1cd48a58aa9136e0c2c8d6862908822b443b287170e02112c0ab864f050e0adc16e46db89ba135c0b0848f0b6e1f241ae8b108bc7137426b816100d6136459f8465098a10f42dcc51b0ba516de26e84d702c216dc8919121043a2d0a2dbc4dd09ae058426d849388de2cea247c16109ba135c26d8b3b00d6213c237843d02c2137426c84d7167e1194387803b001201ac901884f111622242478617136e0ee41fa8c450d9d0ee61dc8493073e2e140818bee892735540818bb8891f137426b84db16760c7451f446580d61194901814c88cb01ac0b084dd09b2135c59f8711023e10f4445888909b62cec3898465029644bc0cb912308de477a232c6170d3a124a225c21b15dd10f603585390a7a10f403585390a7a1c5221ecbfd072e2f7a1b8d27b0c5905862f185b706e2225403585390a7a05842dc8d350896123c26b8b2d087a441c5fc8b1a887b35ac1b8c5b702c2196c2dc91b31a6a112c247843d0cba135c5e485e308ca14941b886df01462ec424445e38d1a05822dcc5b909b6112c26b88a3114a123c21e81610cba1a345b083dd07aa251c59180a3258916e622584db09ae058403585390a7a123c2db87130c762d8c6b58b4b17f215ec3468b608b6f01ac2f78160891f05843478161091e197403584d909ae17bc34693f30db5123e26c84db09ae1a3c5ae443d82c21a3c26b843d09b2058432d865d00d616ec26d8b5d07f20c5c59483d50d1a2d9a21ec06b0b76058432c865b09b6135c21e849117ae05bc2db85b90892123c5a58a270976350c20684091856480c68045b982c2196432e806b0b7610f424881710776146c2ab87130c7216bc38b45b782c2196432e806b0b7616dc21e849102ca05c41dd850d0d261a2427a874f0e26155e1aa884e887b0584035863b0cb210f4225868d0bde155a2dbc3b519ce1b7a2abc4db09ae2d845b18b4b0b76143428d886d0b1a15ec220849488971a3c0b0444197f235546a39203081a30c221ec16100d616ec32e86590cb60fe418b8ce70dbe17bc347806b109e18ec29185210a36145426b868d0ea21f2458d8b2d165e15ec5fc43f998520eea0b0c06b09ae058421e871d07f216e42dd844118660c5c5f18ce70dbe165c58d8b570f0e15545374441887a058426c84d716a201ac1fc85bb0e3a10f40b084d70882165c6898b5707aa11bc58d44418b6e16f426a84d727f6459497c855687f31c7421e816109ae22a446e844111360fe42828ba106e214942f1844b13990fe626b843d02c201ac44d88a90e3a14f429c876116ae35ac1ee83d5127e2c6c051831706c20eec038807307f1110638e843d02c201ac26b84410a7a225439b8b1a88831c7445488dd087a058426a84d71136110246ec2f905ee0bd45c644418a0a2f2468f86170a4a0dc436f817d088219d2454c43d02c22f8a44ac06b0a7a1f2238ec43d02c228a238bc5390b19177e149817e887b177c0b084db087a2d341ea83dd162e477449d443d8bbe058426d843d043a24ea21ec06b0b2e136c0b085df112a13540588717087a4fec0b58cca887b165c21e8471199605a43b08a3f0dbe0c6434e45df88da453c0b38169241222a48af91910bbe1c7424b816109b2281c58c8adf0982319458f48a987ae177e38e816100d6136426a846d229e4ae40b3816902d624f42ef853d1ad61f2423e89230ecf0c5c66e471d89e611b40b084d909b62d248cd81610e3a136c49d471d89f205949408161233605ac0b4806b09aa136c1ee8895169a1c5c2cb9401087a4fec90e86de8e2b0e7c1cc8d088e2316e42dd8bd6877330c41cf8bc282f304a430d82ac82c3058426b817909b60ee44e446b58eca1c0416f43b982f2058426c84d709b62d7403583b9144e036c3888b6318a649345b886b48e23136c0b084d702f21c441608aff0436086460f8b608e23187c26d816109ae05e403587150ba61c442cb933b16c215ec674471580d6136c26b853d0a72352c5b0910719d11c4626a8b7b27f50ee626d84d707722bfc16780d9025a172c32a815d02ae193c03f86b507622d8a35ac4db09ae228c45284d916ba13543079405244219d455885eb0506304a1dcc0d9025a136c26b88a3114a13645ae865509aa05740ab864f07722d8c307940500fe0a345b88c130bd619d20b0c17909b2055c32784db02c211c48a7919109e6457c95c816902d6125c35a89c715fa28944a2809102830a340a046b5892e05e403585cb0caa057432784db09821ad43888967133a) (ReplayFast.packedGroup 6 0x382419f90c881a31f44422889d246a211444e91970b420342422cbc30f12211442c821b07ca227a422cbdf17861e24068811f113204744228bc917de2282068c2f305ee03425f7c58917dd2f0e5ef811f1132047442282f305ee034410c885917922f0c4504bc9856e2f225fac59707692fce1e0888497bf2f7c44e80e50f1248d45f7c3dd113d2f8e22c8be30bb6225a5f1c44f08b246cc44b4bdf81ca0f6c3c44bd9889e45c25e8c6850c892f2617982f7093a4d2a5e1c58907b2227a5dec2591f051ac617c87f10fe61e743fb86b10f752ee62e183fc976b4f5c0a44bad975a096450a4bad975a3bac1218ed8975b090412d8f8a974318f431b8674973b0adc9674b8d893612d42568a1c97131a1423985fe970b15342ed92ea970311fc30e4b7d896612b45394533a2ea14ca51cc28d050628e22b3c5670ad219d25bdc395073a3aaa392c5370e492de62dd85d291bf0f9446f4b759aae03744b54adb8bba28d634285fe93e74bf451a89f305862b6a51ac2b514692dc664c8cfa96cf29a41e78a7e96c717540788e15243d2d8657080d30e692d7e347915e96bb3ebc7e584171dc52d0e22f8b6081ef03dc6354b418b76100a59fc66b0cba17fa59ec5cf0ba21492392c0370e49224634888909677268c15d898a884b49ac2128f2108423cba212c423084a427a562c2c515892cd63458d0488971a6c225488d873e39ca3c9c793078a2232388c7111da21c441cb8eae96673b9c1208f8695df0f145774a67878a299a04ec0a3013a0dea594c3991d1d2c9e1cc8e58961b0e045864b2183ee3322586c3991d75266e455899a95fb18fc38b49b9879e26e2576d1dd00e9000e182800306052bae347846d25712b862f38e188a6714cc7db46f38576089494486f304c92b468df855c956315c4241837c955316fc2014a298a7a174a34fc6990d3d2896123825904ba3bfa50aca15048a095c8224a159e5e08fc7854a13856a481a09ec113057a04f22dcc50b0b712826143925093d3077469b49bb99b626ec613825718bd271e4fa934113d126ee62f82d105a64a1411f8ca8936b02c41104999844a40ca4b1c5c10469253e286858c929b08148bd494ba5320ab430a85d2819300e406440998132273c1e189b681330f0404c49258cfa04542558bd891572494455494588e24642492c945124a27024a2c21907ca231a492c219118e0f8c8c88471134d242e308919891bb19e49a148ab8436270a454c5090a2a174a451c69102fd177e34885de912b02b42df8ce091230a4c444c5dd0bfd220e23f83fc90a742046d347138e263b541cb8eb28f934ccc63647a986b6499a3c3c10b0e6f06349324733873a0e6c758472f870e42b238ec38707323eaa38ad2f326751c4e1cc839f21ed1c461cc839f21e51b6e2b5837c8d9f426c19b90908d9335140c046558caa3a141c08e888cab0e641c39068887b0e5c21e464f874a3e5a299d175208e091479e452d8a5a14ca314d06d20fa105c78b4609873e0e5c75545e39c6a3b2c1c391028b6f147c288858c8b431474287858c89e30db476044d9835e4f8226acc01199234c2249c2d301ea34fc13bc5dd04ed0bae929814684cf0bac1338c4885d7312416882d3193a0bac942825d1831112e2a2855a88830b44169822c887b0e641ca8ece877306340c888ca8763004460d437187ca299a060cbf501820e1c699431d863a3c2c20a8f02863b10b420b904c861714ec3a741618a5e07748ae415d893230b4397860882af0b542d0867481cb065c0a540bf9aea361c1238d7080d7039418e816100d6137426d8471109e11b458688ab1f7e02fa072c31d08ce0c74185846502c2137426d80e50762284a072c31d27a20394035853d063a0c2c387803b001a002442784972406119422582f3232205842e5865509ba13540ae81570c9e05940b3816b033e13c48ef83710772185c1fa84950b7614942ed85670ce90dc64b188c5133226ec161809106e10c2e03580e50a7a058426e84d9087a1c3c901803b061618fc1dc89b4861701ac327815702ba136426e865502c20c748c88aed0b961102072c31d2322058403585cb0caa137426c815d02ae193c0728aed087a0c2c220cb4108824f42185c06b0c7e0c2a220c9b5033628543648b34887b119c18e40e581ca01ac29c830a81cb0c7423287c902c2137426d80e527a2059c21e8a1323be281221ec31d089646440b0806b0b96195426e815d02ae193c1d891df16162c5456e86c913490ec618e844b2322058403585cb0caa13740ae81570c9e136c22040e5863a1194225919102c201ac32a84dd02ba055c32784db01ca0ec4575843d1425119626192be887b2cf459985cb08790ec603585bb18e60c72072c31d089646440b0806b0b96195426e815d02ae193c9e8819b01ca22443e687a910a61b2444140e589b6193c0ab815d09ba19540358161063a039417c844b0c2e0ec4292444b8d12130427943b189b6193c0ab815d09ba19540358161063a03949e8816b2322172c26a868f09e611f41d88bb50ace19d42ed844196662bac59e843d8d9226ca1d8c31d0d1e066c0cf816b02c2137426a84db142623642ed83dd0cea164c50c40e5a7a2066c0b291910b9603946398b3315d62cf44d986c91425039626080e4863b112c26d84d709ba058459d846f0bb6110450b806b0b96)) (q (ReplayFast.packedGroup 6 0x1dc290850f0a3a145c0bb88a10d620dbc40387630ed61eac3d38067061d201e403806900c61e0a403c07705e60bd417b8de31bca379c197935686df475403b82f50f3a1dcc3f5836f00ca379235fc2f505ee1afa187c30f1bc91f9e6f283311bd91f46199834b20f115e62bc849e8f83175421a407780ee1eee196876f802e0bcc00782f5185d1afe977880a81d7307c3f6407781d601dc3d386b185e60bd409cd1d506c103ae5fe807705161e7203bc27d00ee03ac8ee81390fd60a44358413982720b2617982f5172103ae075807705922ff2075c0eb0f5a04e400282f505f231b423946b1893e1a440ce917882bb0bcc17a83608273005c007807b01d701dc8ee82f505ee4bbc10e8219093e46f414887fb079a1ffa03bd1d50f5a001403b847108de03ac13e87ad05f204e4358849f05221f9c3f987f10ff645fc0ae87bb0fee2264629849718be200a358c2d70af31a44432857889b7059c8bc413984fa0b24432849f114604e2164c28705221f8a09cc0eb059201dc238846f0f5a1dbc09c8289104a20b43bd882b100e1f0426d80f100c6025408980d924f104e63b782c90f5a1f9c3b987f30fe21fec3ef87bb09b603c404a81130962036434b86b30d7e041c059813880ef1f448f98017001e01dc13e81d3002e003c03b82f305ea1ac23e8cbc310ca0b5c14891bd0ee60f2c3f547c78cca1912075c28d01d51ac65c887ea81d709f4432849f0d2245e40ce883b0d6203ac3b980950fbd1ac63488579a2f2059c8f9867a81d720ec13e8865093e15e4348817f0d6246743e887c7105603bc3fd82f905ee2f9c40187ad01d61fda41dc27d10ca127c348817f0d6245e40b3828923e620ac33dc5dd04f113ae33d84ea8d6309f417c82f5107631b4147801f001e038c2bc849f05f20bdc5f3919d099a1ac241dc2830a42007c13e85790a1e174c00780e305e60be441d87c10b9a0b148584579893e1a4443287ad0a42007c308917902ca059c15782ad03e6151c8f986430bd215e2639c8ad06d6222a632c68909f1317e15b91da989706349aa4c4985e60bdc17c90d32202105c7a3443587d210d21d5c2f505ee0be47a283ab1e7d31163c183cf07ca21ac60f887c90170f1c1ef888e85930b24166880a98631dac3c087aa8edf060c0c5876e985f01ec5c84c2b81e21ec2613c74b18f1304e0da916697fb086424f4bef8f5a151a5f1c21f0f2124961409270912f103486e4869880e3cca42ec2c31249216e1a690ca8f5b2174434885d10b6225c3d384530f59225e22a845b10e1216e227885a86bf0bcc17a92c906bd217642e844f17dd217642e88a5112e113c290850f0a3a145c3b1846110e6216e8ee885a90bb225c290850f0a3a145c42e4b0d85864a4c92b92aa90d321a444e8be30f5921a622884550f69217622f876290b70bcc17a835fa3aa0d7a316c6050cfa18b242cc1750ce920fe2ee82748ed304741544705865e0d0c87d46d1a5de22122a3c2f305ee2c3486883871d5511de12c82571eb50fae95783eb08ee4342075c67b01d50fae1c583ea88ef0e4c75543eb874a3aea1b7c7f3061e1fb2002c2f305ea0e3c0024313a042073c7ea42e983ba075c7b8402b843a21f2002d34905e600147038faf0fd60bcc0ee90e6800b4d24290801f000a0ba441482311f06089441f8f9f1f06090c5d5802b1fb10ba69a4800505d24d243d3828f0fd50ba67c882f91f960bdc7e18f9f06260acc174847718250c4e149849e85d30b5c160917125662204761887a800b4d2400282e9062608fc3f581dd21690ba69a4800505d21fac0ee81d9039e420c134902086270c4c00f800f01cd0ba6290801f001e08c417480e706270be48258f05082e21c2174c23f048a3c9c11f8247217220a4112883f0a42007c118802a80931274987402b8a42007c287800f0ba64a6407440058a42007c00282310da100166d885471bd214dc01586d126920bd417c8c6d10e60bdc70d8e231c261da4290801f05d209a41198dc7052e012460983eb07d20bfc3828699000a0dbc189454785f2388c9a48521003e0bd411c8ddb046208cc636829710e6304c1f48870805700ac01b8db0834f151c0d348559eb6105c88548518cc6190a3e3c2cb059a201a3d2c16f01ce324224fcbfd093e1e0617a82f725dd127e24f8bfd0f0221a400f800f05ea0bdc17c8689183a21746138851257211ac42c92ef232e1e94071885b10aa3dcc3e34c2797fa0bd417b832d25de4bea5fec86517fa0882604c2f705f23022611c44f27712ff660f8bfd10a91e0630f8c230b42309c60f8c2b0f02477497d4c2b8c3e308c2d08c1f078a2152613c61f1846168417a82f717ea127a611c2f305ee3b0260fc2f505ee2fd2432c21110c930762608c02875311cc1d4844c9837289450a4c1984e20722609c2f705f220fc5f38876980f3e540ee8fc485cf06641734865841e2192601c2f705f2301a5fec3c50f012fe62378bef8bb646ca432c21310c92f7e26188989793176c23691b290cb2f0c42a886507a21e025e1c5a305ea0bdc05683bc91430bd417b859707791f2e88490e5082a44523ccc4ad094222b2068c0d1003e005c179800f259648d43b788a10f9601dc3cc80e300ca2f0c5e48e09082e36625e4c413081e364a5e1c2f305f2365471284291c09228634993e49133047c9404845a1da) (ReplayFast.packedGroup 6 0x1e7c1f480e105262012070c0e110120054006821900ea1f743ba8063036206b411283cb1b7a07446ee440b81b2204a1f4c0e110120ae415d87bd05ce2082082c18b00c604121e5c7750fba06c400a800d0f3e01d40318da4871f035c3cf40e1836206bc3b487bd0a4614448eb82a9104205940b88175058a03841c785d3075706c450a8fa6871f0b3c006914c86df40247d381cf1bfd03863de82c503620074006879f01c2035c5128edc81d704a4075435f836206bc8eb4333897a204a187c30f0bfa177414a42f9800a1a348e142f788b230aa17ac5e90bde19d2179c429082e41fa170c5450a5e07442ae42db8cd630d2164c5d90aa50ac658c8ac9163e2c5c3798aa0843f436c3a18c2310a9085e33e874b05b505761c78341069e0cd470041398842102c86e4137883a106c20390e28223129425e84b116d103ce7ff83871ce103ae0d881af0c360ac2071c187030a1dfa068c2c1057e288a03bc0771be20cfc84d407786660cc46fd402b9a4e051a00fc6810f0d003e0c693ef0f6100163dd87ad0a8e03ac068849700560444238800501c62292002c139001e1eb42a380eb01a200ac088801f01ce11c417c82f717ce01dc17982f501e203cc424889d01b60574429836100be0014085849f0d660a4c37592911065001600280770f5a1a0409b415d800a01dc290850f0be6174c31f8f1b0b523c7209cc7ad0a8e03ac068802b022211c424b80e30f69044623980050b4e148400f850f001e307407387a710e222042e985a101b615ec87c402b81d61eb42a3801f05e6003c17c811108e221cc43b887101ce1e9c06d83e900560e04799411181d6007c179800f05ea03cc45288ad10f6227407387b501b60fa41d5888b0f0204e2079c0d1092e03ac071c00505ea0bdc1e683e5186203cc07186d10f1103ce44387810f15038e002867f00ee1eb40c780f101b64c32068c0eb01c60342075c7ad0a8e001417a82f705f211bc5e48c3310d60f3443d40e385f20bdc24686592502059427c8c0311320bd45f580050a42007c287800f01d2174c07183cd110a1f3c643889281c7148428785d3001e007c074889d116e321c3ea40d18f5a151c06880e308e200141ee83d90f21038e00283dd0f0503463d6854701a20bd417b92ef0f5a151c23880e3001e007c07380050f3231241ec8c7281c72fcc44e40d1801e007c073807705e60be443987a710e221dc06d83e91e2a3ccc7a785f3084e3d5203ccf751c5100ae03b82f305ee0be47a28f311e2610542f98f4a802f0cfc8334005800a03ac01580d100ee1eb4071801717f201e4432849f0222087c3bd878b0eee1dac07981b724b504465f1847106bd01e65fc82f50d62315c10b91dd00f220cc40d81b7022101e603b87ad032a06fc37d86b70dda01e441692150f4501e603b85210a1e147428b80790ec649c43d0407980ee1eb4928401781c60014075802b01a2005c3b78078822301dc3d682f505f2222c8b386e50d6e1bb495b88a50bb611343da80ed031a043203cc07705ea20a43c18c57042e21ac408809b0b2206dc0fe86e50dc61bb437b92b705c221cc5e4887a802f127c00b821f0f05005e24f8865002e145c0e482f3001e0bd410f877b00f21ddc0db8dc51b960cc46e140e381c621f4002879501a220dc01580770f5a1edc0778111093e1afc0c688b3021a2f243c086b3114e223c39084368223001410c879481c700143ca80d1106e03ac01580770f5a2fe48ee88a70f6e22cc2ea80f325621acc35b86eb0df6038c0dc40058162475400240e3836e207c1708864800b0574058801701a2003c03c8005059220a2002c00f002e02c403c80eb0056034428b81c900ee044443e80051b7e06dc1098810800b1eb40078017016201e400285170392148400f85f301c6219440881b70462373c6d082471b79038e3d6800f002e02c403c8077003e0bcc17c8c45032221ec5e487a710e621c4551810d0baa38a435980e30e422f7c21a88768223003c00b80b100f20b22075c02b01a21ffc3f181110ee60dbc3f583cb01d50dbe068802b0ffe1f8c3588111859601dc3d682f518ae085c3f687df09ba026c1b78bf923ba1fcc3ce87fb01e21754958818f0fe21acc35b87210d2e1ce421a81111d721fdc604880286df0bd400b82f3001e30bc3f5402b80be05741b7802b00be0b221b7c6830f3a20943d3430f8d1a17da09bc2b31a050346187800f0526127c17a82f918da01dc3d68017026e01ec00285f306de063406888a70ffe21f40788069021a15e49d540d1801e005c03d821d093e063403b87ad05e60bd406886fb0d6e1a0c086810b01e221cc6a8825d197d1a0e341878300c61faa068c49f031a01dc0df82d925aa0afc06885790d0701a4032877281a34acc43d8881098e03422bcc2f305ea354412c8cbe86df003c00b813700f60bcc17a8b910f4d04de09b82f305ea0d8410e91d4826f0c3c149849f05ea0be463687ad0f6e229c078854700ee1eb409b430f85ea0be463680770f5a2fbc2bc830f0f6e229c078836f026f11c444f88b30d0645c409b849709321f6444c88ae86df1ffc3db8077002e0bcc00782f510fa01ec0348806861f0874187867b23e62f0c8ea82f505f231b4358836f0f56202c034882580ce1daa405c07705e60bd4403c7e71bc51eae40387a6861f475417a82f918da))) (q (q (ReplayFast.packedGroup 6 0x86425584db90960f943be44ab802a003403a80e1035a06bc26d8dbb1b46374c0db81cd1ba20a4c25544db81c206c40d681af0aba09cc25581b7044a3f9a255c2b90f7d0a7e14f885f09b210d61ec8862853f10d40d881af01c6475c14f82b50fa612ac343821d0b12136c1e787610f9912ae21a829f056a12ac3e9429f886a06b40d78fe91ef614843e987f90226061c0e681d105b21bdc37884d9053e22c4329934f073e39ea290c1af1ef606b47f484d90a3a0744817451d87b21ff226cc1af06be038a21ac1b1035e038c8eb8847086a03840fb8221036206bc07191d70efa1a1c2c483cf0ec2210221ac1b1035e038c8eb8165843a045e1ec884a81d70acc13f899881c7038c0758435022e05943f488010fea1a0c315877103220e14954416582ca038a08bc0eb022e10d43f480e103ee18ac3bf822107b6217c5f2884d0af1045e288851f035e045c28e43cb835e07d208bc0eb01c6087408b81658a2206b4006838707021c3c807413d835a05940794117835e20043f287710cfa0f2c37c874103ea15dc1c18b9c81c703ac21a80e3027a045c3f487c50c56136208bc117086a2134315868309b3102c00285230a22147c28c800d18ce006c26c83990e1e380c7d581dd21a9045e2da81170fca1f0c3158005086a03840fb85230a22147c0d685190442102c5f2801b1ffe3e740e78df4822f18ac21a80e103ee088408b83e98af21ee208bc0050816181c33e85230a22147c0d6851917ca006c7ff8f9d1bea073c3fa877127ba129c37f86f5022d04f607583e90c5e04f445a82b7108d04f63178521043a164415b813c8d07200415b87e48cff117c8b8462f886a144428f81af10be07d433f862e87d30fa421a87e90d0614440d6800d0d2f1c3c1cc93988d0706b4738816582ca396a317c3db0efd0fa61f488b5032a200407081af03ea164445c858f0c5d164610e85908c5f15dc28881ad11721d3c9a78fff03a23e722c8c3db0f2d0fa60d781f50cfa164437c874107d218bc288851f0af219fe10e858c8c5f12cc3fc459185be46e49a943e98cfa03ac0d783e90b2218ba2dbc21d09570f643eb43e9835e181c42381f50aee065433e85b707b608741f4413d87b61df2071c67f01d6148421a812d109a038c3f2821d0af1038e21a868301c612ac09e84bd10ad04f609e87e8895710d40d784ab03e9038e21a821d01c504f609e86c50d5a03840d6821d0efe025405a8e71039e396a341c4bf18f21be43a0867d035e16445ce467f886a03ac096884d0b6b16d4315c21d0a4116d62bc880081d706bc0fa80eb100216d441c81b1035e0aa408e87db01c206dc0d6867f0c5639c233fc0eb086a219c0d881af0552047415f87da8c57144428f858d043a02443cb40eb886a06c40d782a9023a03ac31582c10f8918ae16280ea8957144428f858d012208743bf40eb886a0384075867f036e18aa075c1b1035e0aa408e82ab0c0616d40758827105e12ac3df467f835a16d421a862b05020a547f9462b836206bc154811d0556180c07587e90fea1ee4255c187095616449184435843210d22eac2251fd516d60d881ad035e0aac15486631ad916ae2bd8dcc8b43066492745918aee07d22aec1ad035e3fa40e78f7a886b157421a85798816143a2aec21b0ee2151e1ee87fc886b06c400e800d08691486288851f035e14762c681f48a2f1e3c28e8015001a145c03a8da88a3b1fe403187b28a2f1fe40708015001a06dc0e681cf106201d41498de08a1f06b46e044dd9dd208ec7c443e9973a38e41f444db8efe1df415a876c87573fec84681d11f2d0cce2d587551f710386070821304220ccc1d5879289b306b424fcc071ae635c2246c68f09f110de23892be886b10dc0738bac88170054006807487d31e34075877c87970adc9ee43ab87860f743c24333815a168c26c416583a23a7a070c3330f7a038440683ab10420b0c0b28015035a003410e83ca875705941c7c1af06bf16240fa433382ca08743ba833307b62062199c19b07ae332c4074165866605943de835f232e20621afc3d910390b7685f8fa1048e41020b2c38f06660d7c40480e1101a0afc0c3881d0d0210d416e86ff0d8e47bc24b833302ca20741ec84a91032205c3448b6e86670594070880d10420ccc3de82c308161bfc37b86c70de2123440b80eb101231fc1f480d504920eaa246c0e1101a04542558b0d0f3d0fa6070880d097e47ba199c43510420fa4404860701c2203415b881d0d0215ec3cf8813031a0b1c37c8741097218ba0b2c0e1101a0594410833305860adc3de83e910110cce40e81651042172c070880d0d020ccc3de83e9101215ec303862b0eca1c047dc843581c220340d881ad04fa1e7c143883f10090cce0b288210b9603844068333102e123421a433381c2203440e81651042172c34080eb1012181c1998c26891b1d943808c78886f148c28885d2886b12ac316440b81c22034955879e87d306c40d7876882cb20740b281af03ea18fc31c83d909f220620b2c81d01c220340d881af02ca4fe440483e910320acc20587bd032e0f943ba440b836206bc0b293f910121e7c2e580e1101a06c40d6828d08161c0c37d86b70dd20bdc2da881515c220121f4c0e1033e0882070c21901c200540d6800d07971f7403a8dc084e70a4c0d881ad04ea09cc32d84da81c3) (ReplayFast.packedGroup 6 0xf9e1f38c4704ba1c321f3c25904b61c6205ec3e7253648bc05e417b82f61d32333c667048208fc38cc1e71795199e11186670e1b079c5ee466d917e09fc460417b82f61d243b9817b80da09f4386827d0cda05ec0da82790e321dc43b9c253049633b23b8c7190e9331d41278c468e3309f48988719187e08dc623470d8e1a1d2460a824b182d1d2612887488e1b310c5538c0a89c31384147828b132d13864b8828d149502f627084e3017a48443868c248eab1d5450746e5831a1b923b7c93d095e25423b6c3d1166d1c366a6825d18b902f605e8c371816091c60840bd817a1c323b5c76b07061db23b5d1550ed51db61ce8be8812f011402380968ed74b843b58d0b074e2f823b5c3a107462ffa3b2c4030b76182c32247638b46139416a88948ebb13048cd4755a64627da3a8c5af1ac11d2e22c83cd17f51d0e2278743079a270c2288c6b13951d0e22789b108a231ac4d947398cfa12fc048813c8e5f332460045fb8bb617ea381d24103491b9607882ee8da33d5c88f8f368d7f1a3c36f83b502d2453c238846d06511ac6048885c8d2f01645dd46838252186c96184010559052626d81488ca714dc0a442499f4e09247bf462f81560082315c4b522e1185e53b83cd14c917562dd8d3b238d16de1e88d108b6b183c321459d8cd619742fc459181b60a3422a80f11ab60b622bcc03d25b5009e0138c4e8abb15249ed4005800a2cf22a8c005266d032600280c88a8f001430b448f800a123a175c00505d514de00292528a5b00149f64525800a47e2291c00527e9148600292248a3f0014a02451d800a154228cc00524a9141600285048a2f00146104511800a4b02287c0050b39136e002926c89b300148f444d7800a4652255c0050ea11106002917c886b001489d40fb800a03ea010c0050041102e002852487f7117c655401d803a003407343e98d0e498a1e5c18d27590ee673781d11d1d0e3e0b988588273107409c43338b86220a139c5370a5906560ca83b88247048c1fd41f98bae4faa0d7c0c70881029600281f701c202920b1c4611f69055615e920a82834ec49ac413d831a050209dc28d1a31045e0ee875c81e712ec9cb40e985664d02071c1872341006e071838f022e04ec00d80e90fc1006e08b801b027a06b4079813d02aa045c00d8f9d070e396a0aac117035e07d42bb813b03f204f40e681d101d2038441388350b1e0cca074c0e9036200740d6800d0bba1e9413d413b8276038409e81b1035a058c0aa87fc83f3086408b4163836e175209dc4d9035e06c407191d7027603a40d881af01c6475c10e919703f104f609e80e3035e03a410e82190362475c8cb8163056607e2112c0a30dbd07e642583d9108d006e00280e301d2148c288851f0a3244b400d8165898a03920aac0e901c60f648cb87f8827b136408bc117036206bc07191d702771df41ee884a822f03a41e5813b0ffa045c2ef8834822f03840d88015035a003408b413b879603840d88015035a00341ee877104e61de408bc225036e3d9c7f781dd00ea36f2074c13b035a03a408b81550f7204f46e0415581d204ec1f440e9836206bc07191d702761f0c08b80e905662eb43e2919d02aa18fc0fa415585661f142f98468827b005400691dd00f504ee0d881af01c6475c0aa813b0efa102c3b882b90a1d03a600e800d01d104ee09e821d0432045c0d881af01c6475c0b287e50fd21ff40c38a130dfe1b1c08986892336125c3f7813b01b21e6a0b2c13d0432038c0d881af23ae1f9415a87e8827b045c0718165098204f20b2c19f18ca038a09ec005035e07d410c80e30362475c29185110a3e146400d81f9035a003409e80f323ee1cbc0e8871c82ab0594058857902aa086c2a3415589b205521afc689247105960d780e306be02c40b283cb81c207dc110429f82ce09ea0fcc2b9057e20f20b2c2b901c606c40d791d702ca09cc411416581c606c40d791d70fca038400e81ad001a06dc42180e901ba3b5c11f8eec822f06c40d780e323ae045c0b2884705721f4a0b2c3d909b2045c0d881af01c6475c42582b90fad058e43183d910bd055607081f71369045e0d780e302aa058c08b835f07b220d208bc163036206bc07191d702ca0a7c08b883d0432086c26d4117836206bc07191d701c2045c0db87e4822f06c40d780e323ae045c0d881af01c6475c070821d0efa02540fc429f836206bc07191d701c2163c1af884a82cb06c40d681650ba907e68dc918303f905960b180e1036e038c1e585890a39058e0aa883102c603840d68e71036e1fe20b1c0e10a2206b400687f9036e0e643878ffc82ab14440d6800d04e6055442f87d302c61e3c10e88b10d02059434b87f882cb06c40d780e323ae211c9af84bb1135058e0aa81af01c607d42c483dd116105560aa83db02c6044c0fc4163836206bc07191d702c9055613980e102c602540aa877f043a10d20aac0e102c602540aa81f98b6e1db20aac0e1053e058c8dc86ff0d8e06b40fc8f6b03623fac0aa84b5048a04ea0b2c1650ef9058e13980e301c207dc0d7816306be08820b1c4d704e606c40d680e1059a087421a819523721bfc0b180ed0bba09ea14fc29f04360a7c25587f90ffa08641f2877089570a7c0d881af01c6475c10c84ab108e1f4c15c81ad035e145c7f444ab853e06c40d780e323ae)) (q (ReplayFast.packedGroup 6 0x223e0cf80ba91173fcc0e890608a6f006c0a5814d007214da443cfa11bf2077485d4885a1663a6c1c890a891074ad44ed488182de023c21a412582de04942e2827a90fb100410f487b9b82296243bc2a5019e08d2093c2af02420f241554125824e049430e487385a610d40108181019e09ea438cb850bf121ae24786a6909700641fa471d8e3a212c72e486787023afa432c97114c228ec52e8a5901de473a431cdeb210e07747c9404995e62bdc4cd8afb00922bd242fc9bf138212744e2485b9b920e741ca900e901f349c8c0918f101d207640e8a5090b329e44be845915010e0e1ce8383072a3a9a3ddc4e30f75215e6038d7e8e0b12d425689da866b0cd438290c7066e439a19ac341066a216a01ac0351c75215601d8c5890a73fd47c781d120e121360ea81db1ed9212e38e93a290930e541cc8e8c87730ee472c43cb92e20f2c0788a5a908f0b440c048438036001432148418cc219cc2d8483d893228ba41dc52f0f5920de41b8351068a41c241cc65b195920de6f183431bd920d61c28ebe905f14bc014882e8f5b075c3d648339ede36ba418c1d11cb520be0ee8ca2905b0b4c20585e10ac24702415ce6b070e3f1a414d3cb20f50f2e52583cb12e120964128c9a904f02240104825872644a2411c4cb0b6a134a410c50925e9207e2f0827a903b25bc22c8a4e9037291c3038a809033148c2fb4817896e27f240ac3811d79072e8fe85f90bba072a30dc61b19c5204e2b3861c902330ec7d48fbc901f010c195480d8b7e4712405cd5716ea270a3bec6910ef920260218328900f015c0e142ed85da08c2402c5e107451ff63fe937306963ada401c80306c11f767cb87dd1e39200e1b3846f264120063428670850f22f414388e68fff137c0e447fd9d4a3abc19f8d7a84e309c41d147f588be1fd23fdcaf509362bda3fcc42908211fde208842d23c518562b4861508150bfe17f899b15e6116457b47f588aa251a17fc2ff08be115457f476f8ede126424e89428fe700142ce47f185aa15748c547ef882e10b476247ed819a47123f5ce451caa105472547e9a63e3d222f2ce451ca60e2c72445e18bca178420547e187b21f823f2c15700091f8e2b883a28fc30f6c4a947dfa28217f23eec245207104a609481808fb717ac2f883a28e1736c47ea834b1f5d0546299815106961c2a3ecc56122651b5e2f685f507451b3e9d986ce86631b5c6538e0d0662385a3dcc5230bf101de03b87b921211f5e2a984408fab452c76047d38bba17e23e7c54f18311f3634286428f8b198c32c85f88f871f0c6d583511f651f0e1a183451b691efe300916509911ef619f8ca28f7703fc0c047b9a14a0d2c6f947b7a0ca0974786422b8456102a3dac52309ad1ece7d1834b1b511eb6022854517ed095612a8fa68f5735942fe85390a451e9e06380208f4b012c7f247a38a7a2de23d0c7a101b6037445d47a1918e035c46d479f8f3e39ac2948e688f3f14bc2988ed08f3b123c248479b811e00823ccc2a103e91e5e12c825d1e491e5612e90b88793158411843c787920f1c5b6479384b208fc826448b89160e3a153c2a703e11e46307812a8f1f091412890368f1b3a8c99942499836092476e405780ae014c0c0478b82e24614896859b07751e261e688ca81a7034c2e38cd08f0b14ac89e4783840a06023c0c01901cd199e01c866688231e042088f55084e3cca208c40f08223cf23c0cd411ebd1dfe30886448efb17745d14153830e0a340a9477b833240723bcc1810a6e199a3bbc5db08de17fa34bc5e701fa33fc5b080210a2204940c0404380861a5a3bac04324d11576021855c8293010c0a4475180861d4217ac04305e91dce02193fe8acf010c2b3477180862aa23b5c04317411b2602186c88e9b010c92e47498086258a0abc04302ad1c66021925e8927010c249470d80864d72383c04316e516fe02185be8d83010c9fd467580864f8a338c0432441199e021914c8cbf010c5cf4601808618022e0c043195d158602185c089cb010c95340cd8086033226dc04309b5138e02190ea89bf010c8e644d78086135a219c04322d10f9e02191448747010c33a418180860602071c187057e1b0407143279c3a380c1d18d7e85ff267c228899c81bf037c17f8a6f08b229aa17fc45f2715079e0218697064d05ee347846d199905d610e912282db266c4e282b7131d04ce36a869b175d03060ff81f4817b4d9c04bc45108be26a2036cb1b162e11644d340438cce025c021806d04ae15840f3926f018e2f4a036c0c107ce01b4499804303a214bc0bd80970be602f466c870d19be33ac019840d0266333c1a382ff0e0e1a6c1704133a6122f746458cd281830f9c3b5930b0181010e0bd83e7012e17cc6308667187e16f438c80bd18ba24cc3b580c1179e04cc6268347008504ce20680d5188e19c432f84df09c605b40ba84e5028e33945e584330b6204c40998b4a808731c42948c5d0be631842068043189a00d417f87070d36455a04bc09717322e3c12b8b86812f025c1f3817b0e921d340f385f317e11d361f3817b04ae17cc66f474987ce05ec2f98c60812f24cc1f3806d03ae199c3b580c10e9230fc38c85bd01aa2f3c04b852918e11d26499835307ce01b40eb80430a5e1c0a04bc93306a6025c021856115a2009a1f3c3e718ea33b412b81e71809) (q (ReplayFast.packedGroup 6 0x8ae115843d17de037a1f6c37506b2335c32c82950bba21cc1108b29265224ec07e87350eb60fb413d493b86ea0d6466b8873165201448f282950bba2d0c13e893b07db0fb40fa493b86b2215443a827b10fa053424b893b04560f7401a4b2986b22d0c439837519ae088416d8659052a200442a81f503fe134c21e8bef15692bce07382ea90e7084466480b9052a014403980b706ea215400d81f517e621ca49dc93b127e231c22c8af290d70f34594437586b22f4c14a83750be22c9c29c801b0d2e08742f88b270e2d1a5e586854911650dd61ac82950bba0fc416d8bd300e602e405b821d00362154028821119921a5c43980190cde31a4112837510d6060413580e704912ff67db82431f012fae80a90f503a23eda5e9c35910aa01448f281f317d62f4c1104249975a09225e9c29500362ff42f88bd297fb177416d865907e219bc5fe8533175a0e6473f4bfd84d208340b8918b055e4cba5f5c3590d1a16b42c488a1061d219e1cc886695472a8c5f5871c9027204c0a34b4f96b2461c5a74bfb95423e8a5fcce5b07323e6a5fbd093070e3a525f9c08d1d812fc68d2855c97df3ec41ce900e824b09ac3fb826d030200842b3812507452fae80781d1070e43525a4c36d0c95209e13587f7104e060224ecb4f093a2d2243ac16f10e92fa61e9938c97cb0edc394859b08092f8e1ec932693731e241f289b890e717744394be18bda21cc14a49b58ade07c23fcc23324261c1a1e7c95716da0f3c5a347cf8f9e486c9d391a507451fde06589b48887110c21d835c8857151c1d144118fee104421587f897bf18cc26f84aa91131a3c4444bdd852a1a3c51cc5dd0bed25b64b6827f12dd1fa61478a388bcb17943f48393074a3cc25e9c2d50a722c9c0fc8b78806b00d46a4448b837a0b22066c48b0199211e98e85bd019f033c0658847045d2f2e2b6837c93070a3c14582811305152e29c858d0956152c4594bc98cf608c25e1c6850bf1269e4d380d7140d2eee90d85090a2a137c31a85d297470f6c5ab47e38ba6484c360456d8ada1f8a5d0ca6f14e20f944784b9f81ae042a5ced3a70e512e6628287288ae315b42b886d687ff11f41ff4ab5956a0f6c1ec88f8971f065c80e42e185c214bc0304b879f7e4bac2cf822496f316e438b420b809e082c5b9c6710ffd07e60fc850f11652d9e00d84d6918b174426b46978d2e06c45704789919a1e244624389876e0ed494f816902ee0e225b0c61103e115be2b9856f0fb52d0e661868f0bfa19643388294967b0a2c147899a96530f944974b2785a617742b3466f8a1219ba01bc58b0f7100ce01b8032963f3cac7d1825d21852c6634287b8962f17843b5480585a62012586c1f90aa12bfe95e8ab107452bd6262814c806b00d49c989ce806b11545a14031806200d2019c02f0066391232cc6630cb217da55dc36d02f24bda50dc2c3157522ce34288b292cb287c50d845912c91db62af8af307ca1db2579c91722e224fa568c16b028d16de50c88e3079e28c21b8cd1516ce34542db8370897b14141dd41558306036425e8154929f146c4a74acd80164742550caa104ae08fc7834aa1a0860914795499784d2158455043fb831e0fea175c01b05d521de25a8996905f0cfc417477f8d161dfa3aec6890eb9184e2e288768247184c0914ac988fa142c1be80190a1a100a562c01b0815137e0da84de9553153c1d1494b823a252a177c18d05dd2a9e2f38cfe8a3306c428c45178036145a551d00b070e39ca550c5870036147426c855294f3265c25c8a3294cb4ab44cb8a1e94b72ca4838460984ae096478f422b8c1243a41cc8eca824304841154a1594b63c3c206906a937f28544df4a63a1d20e6c8724a5b8812108c78a49ff996621ca4fec9fd058227fa517c25904863e124cfca25133e0a3c528409788ba025a512c28d051625e2511cb0709722bda40ac39d072a3a521c1c38310291fe620987f921c528561ca839b20e5284e5938f8e93ff0b144ff49fd94660afc58349f195f60b144fc45c78b8e34ec3ad49c587ea446400c91508a4342bc290499d909226741ce8e848457006c11582ae937f42241cb906e936b033c0c049b394c60f045374511803614424d4c68d0bf12676424906e9333266415f82b9158126664ff82b313e1265e25d84bf16b1258e0c683918582258a193c391064d258e33e8c6e928f495c09f493d97563c9c7cf8245207d24ce5ac8ad3056e2bda473c67d24560b1a45fcb7b1d8e0e6487242ad8c9216d4265422b83de08ac15648bd81d22b1207dc0fb089122e615a8acc871722e46bf838b1b0922e61d2838d1c411fde8f187f723da10423b8c9f526890336066877091274f3c0a64815912646c440a48b78bb628d245ad32b045922ce29188190c660e8a1bcc08b06f1015e02b917a9027047c409447f88fe1322189ccc906c10ba681182e90625204e0b9838f023a204a458c2a50e0d22be9a6867a915b22b44578fa303b237ea457c1db03be36a2456d0611f1a07746f0488b91163e347b581d51f45222e44581db039a4012216c42d08324252453cd911de2073c76e469785a61a5a452c397073e3a52450c6c1178d227e96b83590aa522760da81c509bf010426f489b8aba202244cc48309911cbe3978ae0912b07740e790188b2306342c847ad8a561eb2449d1b11d59) (ReplayFast.packedGroup 6 0x1e2e4b8828314751de63db8f8c8e931fdc11947438d2245e2373c2cf0ef6051c3fc81710f160eda368c6b909a51b3e9d29398846b1d2411a850d26751ae68ff814c8b8f39ac0988ee88ae342dc1cf8e9a82230444257883c8aa30e6484e454b81a227c2200c40115ce0b144fb41eb83d62c6a052c0a505a60a522a4c245207907ee04a81b703f61b9c35c41298bba04a2272c2c116b110ae88f842b083e21a2215d11f112e1b42184cf351e9a103c7ab4195832a217a0d5c41b083a2faa0cac459093904a628783ec814b029403e80b9016e4f0c65b93bd032a04a42f581ab061200e492c89ff0529100616082bf141d0c2609480a525ba02949e1807d016e02e40ca8129035617cc62d85f10bd6084465b8295061226d40fa43cf97e20ca2184c07d04222e3c0bc843d177609ec0b791c7099906ae98e92ff04d61e640c04129832a029403e8211017202dc9e18cb7277a0a542ee81290072199c92c843509ca27fc11981ab03e904a60ca80a500fa084465b81290d0a07d4321857316c104a6052807d0252316c0ca82950bba0c241e780a500fa04a462d8892825302940ca82950bba0c2403e80b9016e17d429f812901fa11b40c0886d087904a614a80a500fa084405c80b7278632dc9de847323361524268812909a207d40bc930703e2144c215412984d604a42004549814a01f48cd829504224f0c65b8b8f0986100465987cf04f605bc64844019ed21c1a184c07d017202dc9e18cb7277a00ec18480211a5627fc28684e30f3208ca1e7c4d3087907ae8b88ade832b02940f58195277a01f410e85eb0be2159c2f985390d2e1c5a0f5c1950bd617c42b380a500fa17cc29c80b7043a32dc9de83090a9612ac57e8515059212f495e8382832b029403e8195170a07ac1f881f3042232dc14a821d0cde323497582db044a2a9c75186da83d702940ca807d196e17d40f58051233611b45c38329156215720f5c295089e02940ca805100f600e403e8211199221540f980b9016e08749e193bd04fa11cc07e8ae10872060420093a90a920e0c1e78551045215c458f81eb06862fda0f5d3bf27320e640f545718706125c2b8917126a115c62b882b326a115c65698bff148d10062fa88b10dad0f3e9e7807c87972b0415d8b0686ff0acc160917115b10dc65c7830f9d4613320cac0a5275e02949e1926f014a065414a8c0100fa316c10e8335061e4db458d430f90fa09220cac2950bba029403e8211017202dc65b827d089e17d4187837123361c641bf875d0ed61b6c38693a7032a1b3c5d382591021065603e92ef043a017c9db83cf0e3a06541e543cf8e3a096412b89391e790dfe052807d016e084414a85f506e202e48cd871906fe2c9c0f9821d27861344751858d0a1a21ca1bfd19b164e08746488b8f232e319c5f2858d25e6468c3384371814a01f405b80b904220a542fa8473061f177407e8c6d0302171c06693a704f50a7e1bf838285371b6c1db41eb906239c2092d0b70b5242d2052c0a503d617cc1ae853d147d0296092829f014a1a34187835b07622fbc76041959dea1de459440a5814a11c45a140a58ae207ac0928221253e0a5449d85dd0762006c13e8cd5132e00ec05283f100ea10d40f081e903fe32cc111840106e200d406f82ff032a4d5437b86f1079e1d0c160939b05361734569437186e23e7c44f886a86e32cdc1b8499783d60d742b8c12503d6088494f83b10ae20a7c1ad8ec0853f07ac092829f0b5a335414a85dd0d1a24ce4cb824881d303a44fa8abc853f04940f9822103d602941ae8471053d029656680a4853f07ac0928221253e0ec41fa82950bba07ac1ae85f50ace049466a844f04424a7c0f98acd003609f41c18733053e1dac499822918061d6c1244c038706125c1b8876d17ff24e4551429f8b1a134c264886d0a1a2fb40a38233053d1cce1348248887b10f43994bf387ba4cfa577caef07b60f0448a4aef95de246a399c73321de0e7c7564bef8b621d8495e4be1a6ee4dc25e9c3c31ad12cde8008b3703a2445c12d8f58966f409412d8ef6885713b421584d096534e7c77a493987020e643f78e489267162c2a8850f0aa514762eb85d90a3915c61bd850b0ae228fa052c03b06b601d405282db009e08321e7c3cf126625541e88b4492670f341f2893890d724cc435855e95e700e40a281430ee92b0e332820c81e703cc50f4a2787862cda49dc46f1801227e7e58ee308323f623a5ca2708aa25a23a1c0350e961d0a413c46f27d1049614a8073003602e405b8071024a1774413893b030203d4579889e927705bc13d81ff22c2486a44fc071024a02dc05c807300360a5441386670491049609281f48ef34e749dd412580e601c405c80b7024a1c64175448b9c860e1c792412580e647dc108812487db122c26b4125843a477400d807300e202e405b81eb06ba17d42f683ed024a162c322866508820b2444f826f04d21de412441258bda17d42b3801b0b1a19bc286921b052a01fc5f08019024a199497983b7194221ce1198248824b006c092824887db006c265829500fe123c0c0826b04910dd656183d9133108ae5588ec083d721cc56683ed0be217ac1ba835910aa24ec14a81f503fe07ac0f4820325fe1f6c3608ae104f6059c9e88b290c6a08aa594c61d1d82120c115493b8be208840fa87610fa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c09c813505b904667519333023104e63e5813921e21024886411985560aa42e18d3a803f1e1c897814d003e162c08c80bf053607cc2fa85ed17a24034332860b231213f45e8860b003611040ca919f0de5007e08c844f017e07cc2bb827d0f0e053400f878d04c1007e00f87fb0f0e253c08c80bf03e612b40ca82dc803f1fec3c3894f0cde046405f829b03e6053406a912f0bda20540ca827b05ba007c108840e803f113c13e84b9003d0656893814d04d206546608197254a2b0c11048159446372413482dc8ff702fc14a478da71212b48b8478783e61dbc08c426184fa25e45408a7f14a2063462586fb0dd209843b48a4710360adc2e688e684c3035413e82230b9a0b04130401f93a22db44aa8063003d1dfe03f87328ee728cc2518a2a8edf01fc208813504911d9653783d914e1184e5c986128eb7084418944fd8eb644dc22684fc8eb7449c10686f38de608822a7c815110d0b263088772823317b42fa844f017e0a6c00d82950232162c32286650882184430782c9042206f42a78ba085930a54110875b0592153c31289b28eb709a4124807f0de7349c072454f9b82372416487fb0c4a0acc56983c1159d04660f9866f129e09f42a78295023208442fb826904920b7406a86f309660f645ad46f395ee2d6449f89c10cfa018c3c345f79062157a08cc2950442103c08c454f94de2df44da41199b82372408c819701a1103e134917b064f2edc12441199b823724068912f023209ea068c0e913fa0344751881715f50ba67db8e0f039e4052066ccc9038a201c9ca854f02de05c4066844c832b04d408c813780fe104209ac75b266504660a691b5198102fe149820f05ca0b8c167829b03e602fc3c6824905ba01fc0a5811f0232039c00381c3026a2ca409b8765129e462209ac78d049201fc0a59127023e0b7420784ad094229ea05fc29305ca07cc13e80bf059e17dc32c82db0bae176c5e88127045e2ca412482dd032a168403f40bf8526083c172821905c60b3c14d81f30bda159c05f86450efe182c117824900fe052c8968382817f22ac5d0866f038a372409a807f177a052c08f912d0ede018c19380be826b09245e2813483570ba40d58dc8832b2d3c0ca86f28eb73a8c3ad42dd945e0b72207c40f17761c3209ac1351b91184e0e288070c26137a5e2cea3251904d60a6876f00c604d44ba478d8f1a10445dec07f236a4a125ddcdc91b82103c21c8793174e090c2138f80974f36e47f181d71ef11e4e11f82592092414c0b08dde881f37246e0879317fa109c2078fd08f271e4c12c840f27092e3e6dc82431b492e1e2f99190970b3b9c12d8fe296c32a8c1c083991c9239e412d8e98846b0b3c11a877b16873a8c2684b37a2de0292517ca2f1fbe08fc8284b2996522cdc1218bbc966f413c11f8fd8965342e481f82471f3d285e2db88e107a2285a353c56b0d4d033e0678230963f4a7c89b88308537029414980a5053645ba583c249029e087c58e892307ca2c6a3c6c78d25c92b7e2ae840a855f1b6c265838285370294167821905ca335456683b115be0d642f985ed0ace083c16781f3049208c41e4822d0b8a14542d28ea3055e05c414d4adf86ba029410c8acd19aa0b94167801b152e2b0616d83c904912a5e29c85eb16f2159c34b46f395562d2c56986f316a123261f2845108be2322373c6e7244e08b22afcbd30abd077e6b881df1cd11e460e284df0c2206d402081c50386201c26f801100261e421d3d1a71c1a0e9c6bd4a6783b2077c7ed4a63846e092c61e48a1a21e437c7a884151e711fbe65f90ff219e0cfc87a47eb8a8e12523e8c7eb0fde3aa475943a18742417a3dcc4410c85164e25891708513031c38342878b261f442c0801b0b0e1a4c3dc87e70b120a242d6821b03a60a1c435c2d311410a1e10e8a9d07ae0a1a422c5db1a591ff605483248fcf11c41b347d18512164c349889f08da1f44238821b09c11f4619693d30ec2210433a8b9086630cc43fe83a7074a2112313ce93073241d200bc0170fa21f9a2c9c68d10d620fc33d85dd01ea17e497f85bd0b262f1c313486b8512086c3db46018bb221aa2c9c5930c011fce620823f192d189e0e9868d043a1d8447745938036164c2ca87f28c4b0c6418f84728a3b1a3400d851d0bf1156e313908f0c4a4222144c8370ab50a16142829105122a5a142c98b050a260251ec17909910a1e14388ea944b10e49804a0f874a382200bd071002e378a4ffc3d707a623da1caca63072a0e5c889455b83a6169c52d8a130a5e156c63181b2910305dc440476f8ede24fa2adc6d50d36156c2a28ff5073239ba043c087030127c685e8e95213a0e9c84c49b5949a45c453749978b021eaa4c2d339196a1dca4c1c213199125b641f87b68743415c1d09062817b001c194406d817a01b23dbc9830f6d23be4778a6711ed15f62be81b2927723b452b83d114bd015e26f80568a9b067c9bf405b80b6153249cc72520ad22c651e827f1499227e59f8d0e912f35dc74781dd1cb1224e6648ff690fb178413c454d9a620c8c5e2854d04f120c62d1883090e723b41ed8a5c90d7176c194486990d238b41a18e0690d30d441a290e6907b36c419f8fba906302b410647e982e20832229c45313811f3e5128a508f6f1fa44b6478b8f160a0414789848f3325c452e845f14b1) (ReplayFast.packedGroup 6 0x15e2fa85ed00920a5416782e3003e0a6c03f803f06c21b442b3801b03e6162c3b585a509960ecc1d685050636048c247879a8093015c04e820f17ba012404e820f00ae007c14d801b03e619142698659262621a495283cb08c611740b64049813a084410780570092007c14d801b03e619145ee84d30cb24a9496980d104d2079c124409d8526015c04e8c5b0441027604e8057053604c6434834f06820d34705409d80ae0124169829b03e60884130809d1a4e4d34628865f064a177432c806d07e24a9496990b51f3e37dc0b090a2813b07cc02b82610092007c24b827d00da01fc2ee81eb084a0fc4200405780920b4c00f829b03e6015c04e84ed08da04c45c88d6f10620c8c3fe86748263015c04e846d003e13b4277821100920a6c09884c3232e253c33183fd0bda08241578207102508263c086db0c96079c1c0893a83cf0b4c102826f01f904c602b820f013a11b400f84ef04220124169829b03e601fc2f6813108021ccc068c83101a104c6260876b040e08242d1870d22320abc5b08a58813b015c1088bb1013903f60a28143030102762278049003e015c13e8211041e125c24440578526007c02480fd08e613b424b829b0aee09f45938221111e409c04f821f1722015c337809d0e2a45ec33886030702292c530896312e1015e14d804901fa11cc1109027111e027c10f8b911a4e17b400f84ed09de0b4c0f98637098e13048db876b00ae01fc90983fd26c22b1c15782b910f503f623680fc80f34d1c24f8079055622ac367813100d20d0c6cd40fd8526179c07e82d3003e0a6c0f982211a4e17d459384050872079c628807f279e0dc631b876b099616cc24a41e783e60a6c00f8049089e17d4593840519922b8421c82211a4e179c169849703ce324420793470b4a0dc42a593a10ee1169631b876b0aba1692207c27d055e07aa0f3cd2700fe051406381e70ff2492c337440598da046409a85c315c2137c207404985360d9c0248211041e0cb4169801f092e0a6c0f9827d089e17d42f6847108de0d842fb870310621db420282af026a0ccc13d867101f24c82202c2d306c211bc03f8143028a010c2024703840e08148fa86d711321b7a2fbc29b003e012410883610bea2c9c2378471065a006c0f9858b0c6e20043f885650b464c84003801301f2039c91b81350bee0abe9d0870280930a6c024836684c32a9c08c873480930b4c00f8497053607cc13e844f052617d42f6847108de088413089b506c2349c9a68cc904f6370424f876f032e314432f8c91101e200c06a80c70aba1dac8a88049055d1dbe03f86f284c30884227832d05a6125c2bb827d0ede0d849a68cc904f604d438180d500fe031c62887f9249609848b8896f14aa4c3c527476f81620cb41698361269a332413d81350ede01fc0a280c718a2203c3fc850924961d3c1c0478784ae096479e478180121e02381cef5114238a45f0854504ca1c0a3b7cef5114238a49b58be08de70e64174825b1de5170e31b85c317011bb66ec8fed039e3e02372cdc303a2382a1c0caa307320e0442b466985360d9a331cb1d07ba248a024d171009117de1b085650bed191616a858b0b0607e22e2c535071a398a10bc2b7042d12269a8917109110d161a183451c3d159689b81c7100914d67e084151f9113f686a83871d5d1016169866f0656462c418864b04de15ac202818089cb006c2c584410c8912de7cd903d048e427a24ed285226611262e292a485ef006c2c582f6854b06041528748883b288446d83d114210bde32286650fad0b763078bb8855728841f188da84cb09cc29a852f21e904e649683dd166103a60748a650271039611f82591bbe0774829401f81ca007c0cd848c81cb007c233801f062a03920caca73058a276a072c42701ca007c14d81950a96113c14a826908da3704526897314e629c44ed8a6b01ae19e43724195803607cc2c586890c8a198c33286690c16110430887070aca154c0098195043f11c42368324832b409c41882208273221c7d08725213103ce25d84b913c103960f9876e81a3370449d40bf91722b9a00fc29b03e602fc00f813901ca065409a80d1029a44bc06a80c701e6087c132827d052a217c39a82aa84cb45445eb421f844609f457b8b5714de0abc7dc86fb0dda31ac5a58265155609a46e040f3829a06bc06381f3083903460f98195026a039409c801f017e0a6c07980d1043e0b7414a82690e6a0bdc9c8421f81a20b7450f829500fe270413480d7114d03ce07280f3027106560f984270ed204e400f80bf052a17741f8819509d22ca20d5d3df15f60acc56a419587960e7473f40e5803e04e405f81f3052a0b4c0ca813504d2087c03f80c7083a06ac24c84af08923a8c08e8b6b01ca0f944a84449929e33020d5c29b03e615dc0d58260883b1a145e8924b0cca1c1a0cac19503e610742138769095a0f2e1e582c105662b62213c07f049110762ee83f085ef259425b8b4e85bb220c53740f397a2183c5c680f28557012424e81bf231a0bda0cac1950836107484f4195a172109c84b41398272007c05f829b03e609f414a82d30bba0b7409a826b04d211240ca82ab09ca0bfc1608b4e89cb38ac7e989b5039e407a157c4e515ed0aae8598df91f42400c0e780de832b1a145e886650c22183c383828900320534157413983e6)) (q (ReplayFast.packedGroup 6 0xa5440285dd05a60d14052827d065a0d8466480e90ac2102c18c89c50706125c3df8aef11de0dfc6e040e985a609ec0b780f50552203423d912f026e03a223dc4c9090611ec06588ee89fb1a3c23885fe89db219c27e427794ce38c40ed8db282ff09dc0bf85390036265c5bc85830a4628d213bc17f003611c42f785e904ee13b4167821b0a6a18cc17a851f03cd13b629c81f3003615dc10985890b0216b45e388a90b7a46a4360882d09da1edc4c2427782fe17a42f7920300fe33544518577042609da2bbc01b16f208842c186330fc9147618c84bc82ff14740bf427786c23324143417f84ee1a440bf807f049d09de00d82770b06162c58c4277849e15dc0f99305129e01fc89785a5198209dc3db899c8b4b1f1495245778bfa088423884c917da093c4a78cc1047910d64fd82b9157d0f2e113843485370f2c22f829a8a9726c44e183d1118d14d638b85ef0bd2159a259c49b09662d52283c4ad094212e45b440378b0618f401b4141a76205021bec4b506f913b653187f28857113c2154165823e0592272c68f1089132e0d887a6898f1e2c43244c58d0a210a088c97502221dca25bc24f226608f220ac88110f90c6e18d841481a316dc50b83e50b6e034450b44a9945a12c424c88de892b2d24418448987b64cd212ac68909822dba043c6a7010e1b6a127c4950912093c12a8edc849f093c1268eea892b1de43048f9904b63b6a247c9391f191226128824b04a63cba090c231024208ba23bceb51d9a399c0b08d8088eb0e1c72a40a9815211dc8c98ee288cf00ec419889508e90fb6048894086fb12fc1be40cb8196370215ac47116bd08a639e88d312220ad4472405780ae046e90b801e80af0d1400f9217003e015c18581f3003614ec2c6894f23f61c3c0058249046608c491d81710452079a047c11b011d04ae095822e83f315a41689149024e04ae169826d0acd015e02b822081533c9c3ca8f9e80af160c0f9801b003e14ec16a86850a46119c02b8bd109ca183c308852d015207e48fd870f06aa0534004800b05ee0fb40d1812b01fe1e0a233c01f0a76160c00d852305aa1dac2d181e688bb4c1400f444d88e2315436f422981561b7c11485048157192c66480aa814f029c28286de886b44ac010434f97620d3a139ccd10a2a3432132c26504e63edc2958fb2884b0f541df83d7126d05760ae83d907b6255a20ac0a707751046790825d213d103e168822c880b1c640a343fd82d2453a1e6c5830b16006c34b4049809201da1c6c043043d0316062814c87132f4c4a083c516710df62548b6886e34bdc1c4405580aa02ba1a7d12507ba0f64494434d8b9a29821a2c47117b90a66347881883c70a640f140c581ce03140a5434381fa1d620a0c14107b2375a1a0c94f0cde14e434e933b07790c861348506861f0acc4ea42e9957a0ae44fc40ab876e0ed4055937c83cf1f840f341198a9608d408c8410857b05c40b48146855f1e040738435018e09ea152c26b04da0a941c78180852f0abc17440bf8eaa02fc50d8297057a1d52174c259056338dc0e7902a855f0964072c1dd03a2373a065c0cb01ca090c5c78f6703ae3e1a14dcb3b05660b044ca426183a2362a11ac9c713ea22f2104cb31165e0f3458a41eb8f1226dc1e889ce83cf2fcc49a83c312a505b65f189f282bb25541ee8b6c814f029c3174151856627aa09ac3bb014e1b6a02bc65d0f8d007e14d801f00ae17ac2f88717172a159a02bc057003e18cc2f8801b0b06001426f85f30c7e119c14d8367117e216c3cc4057803e17cc2f8829b0036015c54b815c81a30f3446c409d9ff2446203cc3fd238a212c6af401f853601e4098801e80af099c4dd8349068e2eca024c7ef04b2354200fc07900ae012400f81f303d60864172919101a22c1c04e8b29199a01b2068c2e50036162c066c5831031032e6e080e5174d027624e830f2509020e12c8257219901e602b8049003e0a6c0f985ed02da17d403c81eb05c60864041846d013a2e44167866f06522024003801310f208d40a8409d859e02742b3827d129e1634065820900fe1e0424e814309861da45e591a30562226c06840cb826a4724124409d8cde0712041c1eb04322ec402b8473009205b403c81eb05c617d416780cd003e0a6c0f9827d10ca127c26986b9093a0e6404e4079809231dc00f863d0c6e160c02485ed00ae0a6c00d81f30dae07ac1718219272a032c2d2855d075a0ecc65d818103ce11b48cb84c106521c3403f801100264474095829704121f0c6ea807904ca06cc36986e101060d143cb90d883cf18f431b855d19760ecc2c58583279211cc21c83210b92079c92588b481974e540659197172201fc104c20911da0f7452f42099b821bcc24f40cba72a11cc06584c52496082409a8c29116908265c882490f024efc1be8380819701fc12481350dce032c22641eb80920a520f3c07f09960dc401f848e80af012402b816d841e0a5202bc0570cd1027625b82e904861bb202bc4710092007c14d85f50bda11bc14a82cf05c6086402b8361199202743688295059e1e040a180430d9202bc1d78381156902762b3801b03e6162c31b84c50ed6169492593c9076622d404e41239f0e3d9c0eb8da481a3034473f84b723e20e3485090ad02c237d2068c79317fa171429a8415071a39b204ec70d0b91) (ReplayFast.packedGroup 6 0x1eda289c01b042209f410e921b0a12144c395858c8a2318fc3a743c98cb609b41e444058d0a0ab214cd1af167e2dca0b5c693229e05ac8af801b0b0e160414c858909a2006c2c385810a461d442c48587003622a42a341a992460f6c58d4135826a446202bcf8b00ae3fc482981a91bbe0d440228e83067f02cc08b41a98352144215bc53b18f506a615b90530352412402b8ff11f1607447418c8b080a415215bc2b720a506a60d4833f208d0ade6ef8351056d0cfe829833f06a221546ef433f90aa0ade7c580b100ae3fc4829936b1bbd06a61cc8e8280af414c11e8f8b0bf2377c0ee8029067e07fc81681f70426084410781a500ae1b4c82a86e10ac606a482285a914a60adc2be45f9867e0844288c51120aa14de066807c867f414c19f85371bbe10142d49054880b101411e4537a0a63e2c0b08536867f414c7c5833f2076076c2978cc91d06412464286d50d360cdc5d7433fa0a63e2c66490490266377c202851120a904ce29781dd034a0cfc099410f8a5e04cc08740478a5e077419f80470d4514de66490488a230e7c7414405966e1b3c06642e7858a0b044eb40f981f205cc04493c4854b1e048f040f981f20b9c3db40f982e6006c34285dd0bf2174407c86110c1a18d422082a5037a1972152d12f0cf503e634285dd0bf2173c2e8817322ee2b6c16980890036465c1d184d90a0a0a945c480f9193e07d207cc2d30cf605bc0b3817701f2101440142a588de182451282a482e714dc0b985890112007c00d9197196e01f40cb81650db605043d285108e571a145ef8b188a6f162429b8089003e0b9c0abc5830b16006c3428b190c66055c1104537832e14dc89380ba8a6f1624044801f0a2f006c01b4511806e14da0b9c0cd02e618fc28b41738036162c2c185890112007c58c408981124c140449217019a4ed401540898a22022429e801b029a21d40b9870f0c7618d40fa800900161db4395876f03de4a6420584df0be62f223b7c173029a18ec0fa876d0c6a006c17a850f260d1cae044851102e6053431d81f50a7a1c3c004801b057a213c2ba872b15ea002c5a0803b000e18d443a83650aba31ac195476d8b7a1b0494c8203260d1cae29e86df0c96141498385bd2531144690180898c9202248fd850b007a07d499886870eda05dc0be91352532031c288872a8edb4cc43248687011200f40a287550eda02ec3d483f08edb30e43a640898c9207d42ba87552662465c15e8089049e1b7c34381e7014a00aa044c68b0332083c04481468ed3002c18247558cb62142395c2010e551cf661c8af289e313c40fa472ba26a2cd411042a7854e22c20b9c17315a102d60c880b488231e1c2084717808a073c351471586da44d436f46878d0e16c232ec14d03ea1e040f8457d8a6215f205ec303060a142405e42a580b631b2067c2a5019d140e28685090a050a6e32e8423053519767d6840d1dbd11e651f830287fb19741fe41b5822a11e2020c1b5008206b4462471381e2116c9bc446b852613521fec46b062e34d41fe83ba8cbb0c5c32e866b08d63492386cb2d22e22b9230bc61714e91c0e14980a48de73254389825907251bb636793c48dcf2234809426784ce0e645e046d1843a02641488cee84eb42bc13a85bd081500c601980308d9f086405246b989864aea357c3b5077605dc04346a380521a8a02cc43f00b11a9e066811a867b0cec19e8db48d3b02740ee8b7085931a1499882c90f9910462088f9a85db142428682ec8057065c01540ff8a76007a02cc05901fd1a5e13480ce867b0cf47de466988761fb2331d2991479144628880fc8c8b2ce41e08b568c53285431446439faa16a47eb46378c221a2432145c38bfa28d42e945738802471c0a843498aba0ca21a3c349068e36d21c5c1111b9105462e182bf02a102761c5809c871f17bc2f48567095614d42cf863305e900de31f8036854f0a2c1408a9e811302241c78573054d18be19288210645187691481cd1021185677c901b082e4042304c7c922a517de6ce81dd1dd1179e83782f31e3109de13b886284e3081c13845c9a63628c22e2ca0d07b2282a2e1d32d13ed15262a48f9a8aef08742bb45b7839a4042129c0171aa2094c3f745b395422ccc5fd4379890a0de22d2cdab06a63eca2ccc825192515de8c781408aa32fa49df433b907a0d4c19d8dac88f723e42bd88fa881f057c05a4393914a1544750409d9c1a380c1c98d7a80f301e404e43c9881e0f22209cb59094e2d421e6c56715bd0dfe395895e86fb104c83543458b324df20abc0050a46055a14dc4091dc106ae14d81aa85ef2b5c22a899282230df408841f983221abc05a417f838a4e548d28aa8826f29949568a788257185430e40e99b223cac0ee8edc819b05fc07481370436007c066853b059e2de41e68a3e819b05fc09b821b003e14ec17280e90036033409b821b02fe0b944a781f3003e14ec99d858d03f204ac9828248826f04dc0bf82f70b1216b42f8886b05290bde2f585f10aed04de0bf80570b0e03a407ac581003616bc40c40e982fe17cc0bf80e90436007c29d870f0016001c1aa835b260a0b94171820f059e07cc2f684710526159c0e1858d05ee2ad437380ca81d305fc2f9817f00ae16b42c085890426161c2d7844f03e60a5416985dd08de03a49828355126503a600d85ad0b5e))) (q (q (ReplayFast.packedGroup 6 0x1f8a07ac58701e903a607484931e5903a6721849d0a7605f47958edd0ac636440d286d50d361b6435286d30d3203a42978e43005e006c606839d091600a47918f290ad63bc489b81c713062c5c3a745638ac24ed479045618732390a24ec3991e41103e24e80cc827f092c11b824d1db1041e0c2813f0d861b1435b86ad081e041a1facafb0af62be21c1c9430af625021bfc54507050b568189368859f03744ac417d859e05f2133c7370f6105f60be830504cd0b3e167826702fa19cc33092170b610b3e133803b172905f60be805f172a05f402f9181059d05f613386730cc205f41ab8ba904ce05f41ab837e82fb05f45c1802105aa0b3e066884082fb05f433983bb0cc20e1c16785611752099c29d940f07e91586133835b05aa210429d847885ab008461c42cf8ce6198416a82cf174a00841e58b9a86ff46040664187830e4cf41bf455b8c6a18ec26f45438a721eac26c82f48a63214c1cc83b88a2733245ce4511809e496401091e489b71a3490c40458b7a28a2013c04509b6009a285c0a505c61dd2013c353004d136e8df84da89d708744bd43ef88720fba26dc1d70f090ffe998868687df0ffc00c83ee885b10b485844d58332051a259c02100e912ae47683c514ad12969fe88d6893b087400f4493873e390a166c2cd0d9a320a23ac141232e4d82225c40b0882159c3234419873e091673484191ca214c42258ed3109e4504196800b0076360c23a8ec90206094474787171cea09143548e8088eb09442f98e8e8897106412e8e508833480c76982591d3d03de07b873504610c6e1cf8834835f06bc3ec41b5894a06d200ac01506350f2625684b285a712bc20c42d18cd60f22157c053129900c617d803081ff161c07f412985a604a20d6c1ad0ac9007600e82ae824f0b44093431b800e0c6a222c01b0f710c26215830888630f741e28b128833063c22f84ea8783165c10e80cd22450cfe32283d9144d0ce62e483d9078228620c3c183030a061c4604337866e41e419c8dec866f0cdc1a88de485cf0b9c52a82bf13c1082619f8208882b08740108140878f087498b433f878e2d1c1ef8b4482a7063415f93ab02a5078e0668d2882c316dc7d9408184524c9c1f080be80e310c472a80811b3e00ec1828f630102367c9da8f651dd60d5c1ad8f4300e23d6a040cf631dd60cfc0d68e55082a3d94040827d0a76106423a8f4b0ad62c6418540819dd63c7c19f81f3034a3cbc77e86d301021b840f181611e85078e664916d03ee078c02b4419888a10646cf8eeb067e3d8a222c4191b3e169c4c18f431dd604cc7b1441988323952218cf3d07323952038c30d089e01c41b28efb004200ec8ec4419873e3d941cc93b51e7910561cf8e5480530d44297802903ae011408b841519490cfe1a88efb008a0cfc72a44158daa0f74225440d88da4fa21a0c31f088904ae05987ac808314e40d685ef05ea0104360856702550a7e924936309ad052e8e9814b053e01f417cc0cd03e90a7e0f982f9240610f20a5c2f92406087421e82f90072008403d8051224e006c07c834105f200840cb814b023e32dc901829e85f3480c00d8143028a0be439e8021278632dc13384da85f3006c10e807d07622bcc16a82d1019a07d40f8850b0a360be21e5c02101990ece2ad906520be1884831438383ae1b74640429b85362d721aec29b04a208e478084091e050bfe1d9835c85c3125c3168a7c85bf292c53082c10b31091e08e849d0551069e87090f708323cea073c8a923f9033e426885280431b3c0104073859e02e405b8718806f1584067402180e60b7c8fb82df004200dc10e80e71cfa396474282471d2614e442485110ca9039e16f8021006e087450983990caa267481a856b15fa091c313408b967e22ca038c1d119150086010885500e200dc9e240718042215401b899d043a19542b58afd06b217f2010c32d006e039c16f81b1017202dc0388073043a0b841dc8e8f1d0e2f5473785430fee00841c1899d0caa3a142b5808b15fa3a4c3a98699227e458c0d3843104c61eea170c2df065a00dc07382ff073201cc8fb8ff51f1e00bc0e882e0870701cc8fb42ff806e01cc8fb8a5a85bf00dc03993c504170d6c3ef40e7842201cc03880b9016e4b5c249921b0a1214542ee937b25b200dc2e180e706b6093c17a88a90c6a18cc4df41ed992a076c388411181ae43f201bc219006d032625c88dc806f006c01b408f9f9a1034772403784fa03242fe85cb167e46bc01b80b9042201cc0388aed016e1edc24984d5100219c40108677011e10f43d188550f3a0eec0738653031207d4895808d046a044444281ed05160bfa047c27d019246bc59f87b700e601c405c80b70926200410885dd0bfa2bb404741ed843a207442c87cf05be1be430b874108b218b44bb408f81ce023c80e84d2819300dc05c821100e601c4576827d016e08741ac835b0f6e0b4c2ee8493004210f415284d30d0a2f0c2e785d10c6a12f40fa820b03da1fe441f408f91524bfc8e040798da21a8201bc01b03e6144c039807104fa02e405b821d006e253c03c85390f8a1674973896d0f6e1d241e5867080f3006c039807115da02dc10e858d0e9e15a43878383279e134c38d808f019100de00d81f30a2609f405b8073043a160c2c580370d0a2c6425587770b9e18cc28e8079082a) (ReplayFast.packedGroup 6 0xc9eb8509000e0ca421c855b073e398a2adc39f1d8a09747254543a3ba0332240c6890c7e13ca1dbc4eb07b225e21b8d29f06e105fe1db8b9106ee0c141818ac90902002c286913881db135c08f817e805325f42bd897a804b39040128d8f0ab600a2012c0251e3500a61cf8f1c804b00a41a880b3004a3b6c0ee882f10763c447778cc91306084447c40298a863c3c05985a70b523c7429d8edb070e3c4c185856b073a00a44f48f191dde3c4431e80ec8aeb18e4121455b87964ebc787854387323902292c5cd00e1146625f894718f1143e22a87c0837306dc39886570371131606d80dd12c111e60788e2687cf05cc92443cd8c6a18ec12143478a4a15fc2c285150a862c62197c52307cd07060e091cb1c0a108c71141c19b26365c2048d94819f204406781db065e0702013c1d7004d0d0e2ad88a88097012c0268342861f04444ac80dd12e508ce1a385a4844f113c95c41b18362275c15c8a4283630afc187405d81ae0afc074403f843208cc10e801f03ea16f42e8829504d2084407b807f0d0a08cc05281b10ada102c01f801925fe184428c845300b9006600c822703e108ce34285f3052a213c136853d014a16f40d88233048613141e68478898b07d49c384c4846716f430882330016450226fc4df22f503de0b980f689b3006c26c42cda282002c5c540e183ee038428740f781ee17cc07c40f7859a4a6492586110036174407b913123f6200428f87d481ef1a148bb82cd25324ccc2e780f7248a492c2ba811d0c2217448cb84d501f21314052845308f20d9c09885c8859b0b3407c45c980da0faa166c5eb003617441668635088217241078295037a05348978d6704f517261668635029a1e041d842cd8d0a45dc00d85370a3e435c0448ec080d701ac16645c180d61b2a262c56d098916fe28f8536835306a41e983d7127d150e31985428b6f09a444e455388da1a3c2fd435986b21b9a22bc46308ae26f218dc31b1a3912166f7839f1aed107e9e98640876f2e441bb930306090dde5c8800317990c963328ab10dbd0c8e192832306ee04748d2435d8c520a6c1ae82390f1e3c12192c0430649078e0f18a87076e0f5c47e41e3876e23f41ee83c51526078c54643b7843a0edc20f821112fe2a4c0c6829118961bec35b8485150e0f7c3898a9115d62a3a242c21123ba2a4410e83d91525112e4e080d7143d107e1088a36880f0a3413f8986877301a41478b9e876f08641088a84811f023c203841f1dc10ec6306924682fb49242a9817c853b45ac14e811314390eae06b80e88383187480b4161828e058415b80cf073207041dc40cf819e214a1acc399072e39da0b0c14706b20eac3d480cf819e05821d5c359028e1ea44294359828e0d641cb83aa86b30e5c1ac81cd03b640a20e0c1c1039a076c73a43599fc207547bb41c19cd2075472b417183da4f120a3c0a5043201f41ad80cd087a029417182e500fa03340b88073028e11c42f9882282e3029403e835903820b941d88171076e0eec242866b0add05f60be844a8a8705f42a1450b82fa142a2d8c17d1261022e0be808a853f05f414f429982fa0a622d6c17d0d5d0b260be82c8869305f41a4403782fa00da1c7c17d071d16660be866884e305f413843cd82fa0f3229ac17d0a6905fe0be817e868705f41a140fd82fa03f22c3c17d15810a260be82888adf05f45e5456d82fa15ba2b3c17d0ad915960be8b668ac705f457f455d82fa2dca2a3c17d0f7515060be87fe8a6f05f43ed44e382fa1b5a26bc17d100d12760be87b488ff05f4333404382fa010a229c17d0ab905260be814885eb05f417a43f982fa159a1f3c17d0ed50f3e0be86c8874705f43a6438d82fa1c1a1c0c17d0d810dde0be867485d705f432f42bd82fa1702154c17d09c5099e0be84d684cb05f41f3424382fa0e8a0c0c17d0301070603e80cd03ea01f41ad80cd0fa906b610393a680e702940398cd481eb01b407a846108b62d2a07ac453139103b63d781ac81cf47140be92130b7d03561288f38815f0ae407440a7a2f217cc3244087831a2822041ccc926fa1ca203cc21d00f101860be8bb7015e1d32020c241048601c2011c17d00460af443a84ed0b5e16b41098589043a03342c385810036086c04183bb02ea319c181819b22be00fc0308181203a0bac0bf8b7f03821784020824881073324181806182fa0af443a801b050e0a5440f80370336018409893470f8617cc0414061843a21cc6e0849f07324dd412b8ef2804705f427685af0b5a084c0f98589043a03342c385810036086c18380230a461d440308b77077633241438295225a1e0400e86db1562002c751928f225e207a030c17d060e05d4633923503364f442368377028603f4227838d172205f4076830701aa2edc27086c904ce0184137838080c3006c14380e71059008e10e80cd0b5a449c0118175093a05f42c484c9043a03342c385810036148c07a875108e611fc2a3831f07f1008e0be817702d205c410e80cd0b0e0c1c27685af0b5a084c0f985890036169c633914f010e11b41528bb7015e1abc05586bf079e14542a088a90552091c11380a704ca008c1c0806089db087429b426794c2292c4b8867d04cd0186276871d00c2156224ec17d0b5e16b43608bce892708740668587060505d60ba8140891703fc2c641c782fa)) (q (ReplayFast.packedGroup 6 0x193433e8a7f150647748cb8a5f14e2277c23080f305fa03640ea842f14fa172c12a40cf89d6063438086bd03ca06fc33e8a7f150647748cb8a5f14e2277c2308d6280eb0cb45c8807d002b2e44196821d0d9e005403a80cf065a2e443678015196e4f0c05c80b709ca1a3c8cd8ec10ac60de42ee8546819f2e440258334802b2e4419a804b17220cb49e187290b36167c0d6866b245208642ce926f0f6e09d400a85271022033c0d986d50d361c441ac854507aa15620d8c111019905ce54c898108b22a6a0b6c551204e0b52088c11102da008410e836106ce006c29a86390c66160c229800482230444010821902da480c0f982111a4e00ac8a08007001205cc28b86390c66160c8db84df06f6074c24880f303621b6c74e8387215505ce0b6821d16f105b6088816d260a093a0b6c021022205cc10e816d0cde0d840ef820b065647d4003801107f1082e0108361062234c20efc173043a00840888361226e074c2a186a082e708740b6811102e6082c0ef874e841704442ce822482e704440b68021115e008410e80ab06161d6a0b6c5830b16044400d8b188223008410e80ff022205b41b2858d267615a4271416d88ba008408880ff043a4cec1088cc9081e0c2c112858d0a8600ac35082191b82349c30c816c8223008420781f30416349c8db8211043205cc07f93050e1e001c2a181110e66070a088c21d06ea3704074876502220b3a105c021041617cc1b2420b8416103c00d86330c720d542298b0c86f7006c31f853900420b342dd91410c8a00240058d2706f646ac5a0420b843a17ac2f8820a83bf143425b41d983be076c0ec8d82848b091476842178c0e085a158c2b1174d03ce07983a7232e125c20f8a6f09360f9c536441f81e60e9c8cb8497095a128453d83e78c1e05cc07c917326c614da1d3c0f3092e0e9c2ab83e7097223ec21b83d714c10fde23884f487cf03cc2ab83a7092e066c27a847114b223c491a83e314e10e9e2ab80f3032e125c24640f3874e03cc4ed84bf14e50e9e38283a7097629bc24b868923360e9c25d83e711e20f5c52c43e7892e11c45ed43a78e0a125c4ee93e713b21a248cd83d711a10dce17280a4836b06d432881d486d703dc20f4347862222ba119c3a704650cf61f380f707e10ade1028cc8846736045078e32803f07d4011801e823b3bcc12b939881db135c08e80ec80ef01dc6a8824b002d044e15c811283ab115423c41cd8b121a9a0a4c5d90bfd00c61eb8430805b14240a44015806200b2009c013002906a651c858682a70a340a94161889e0cf20a4c5150a3904e61b5813881d708cc38540c3804a030c0ed81d51dad030e77381cd1df1012e15b83cb166e030c03e821903e6012c3e28bd100fa02dc05c93c3196e093c01c91bb08fe14441fc8149236a1124075404b87962cdc061804b049d05260038051009e0fe43db92288097012c8dd40c3818613b429a40c3803618cc29c85f30b9e0bd41a3850501c24e9c0b083cb05a9010e0d4821d0cae139c0ba85c5023e05941fb8729044a0dcc021936510fe12e44374043832e010c24b85b10292002c06185c887ef139c24b84e90cae06a42e28165023e065c5da821d0cca2f5c2cc894f07ee11cc1ca4149832e05246284599832e05d405185b1092e2ed42cc8b7a8b8b06a410e84e7096a0f4c2e241a989ce12b40d4465787a60f6c1ec849b124e0874595406592f623e40328a5e8ca70084051934d24110aa6154807a8c8b0c5c5cc46418e4a108e0588423004918f6012825720c51586128824b0ac118a648383df1211189e1c08bc68c431a3c3e9461d83d207d2075c0eb25a6222a290c07f006703dc2dc402d806639740168ede8a1700848c7448ba52e07a43f443f98bba1482007c0f1001d0fae33e86b50c590eee1a983ea86af1454286917b103d082e1fc848a8227044c94341eb99924e541dd4075882a2efa026c1eb24ce0d6c105870306ae008401d8075159a142c0528cd5009a013c17288270c42086c9da80e91016187406f93c10b52161c98e8bfa8c43047411691f70436187406f8035278216a42d9461da0022ad230bc03b00f51826027807a8417464405241eba4ce00ec10540d181a203640f544b3809601ea11dc0e92672094411d8f7e81d7292c51d80eb1489009e1a9802680f712cc03d45fb843203345df45758c6615d22fcc20f03e20be222ec0cd043a11722f3c67b0f6d178603f8025098b13144d3437d80fe1c2401240b19d1602c46f4938f06fa4ebc3ab40b180be3a2c058875686fb0df406640b19d1602c484280cd242d02c61088de901623e44841938313d214bc83b874511250df68418f91004237a419680b10a5e27a43a2907706223fda0f5c9b903d50bce2f382f306f9156e6ab843b80fe03a2206c0c725390af63d48003065a0c141bb8303242e002c28691c50876156c20693d30b2e502c15e440d881a2ec21b5c3d706d5156e00591c508760cb4206817486d70f544ab42f195ba0f1448942c38ab62484493892d11ae21741b582c3073e0bc22adc3c5140a2c3c3588b14889308b42248230870705741c1857b1745155e5be8a81097229ba05ecdc9196209da001c3550aae156c05e8003242e4f5c7a9911104ba3f3a21cc25704b201c205ec355087202f22e4c1970ca516964ff88728ab70d542ab8303060a) (ReplayFast.packedGroup 6 0x8d611a80e885570874968427584d6211a133c07f004a04bc225425d965a117c38642398bee3d82114c1d304222e5a073c76901cd089e34e831a82c30cec0b08fd4842714a427f857c84170a549a6827a83f309a417182e50c2507ae01d860883c71a345f741df83be0e7c1ce908883bf3a441cd8e8c83b30b044be41d589ba3e5a0e6c25104723c220e1cbaf0f7a1d1c1e2869e8373076444b41ad81b6149203dc0390eb201ea0cac57b139e0f6c4664183830606460c2807104b236220c2c25704b636e20c1c0e906de09746d4416b82d6257c13f895a82d70a3414189e480230044004807a82cb147c133415f803612f204bc09701e904be06d886082570bcc012411b89de06b208ac09b127d02d604d806b127e0f6404a406b80d60ad404a809b07aa248a04dc3dd012901ae035809b128a281a04dc2ab00d70b5c4cd80d7233a01fc03582d71336025413e809b01d2065407780b51286041410786b303c61b8c2c793f6816b03a407780b5020a1acc37186eb0372057a05ac2c511b5026e14989e702ca2aba035c1a105ae266c3488095232e01fc8ce8293041e078c3c8811501d202d403589e701222412035c081003603bc1ee88db11e2060c09782b900d6243c04d8611166a16fc497411587ba1e8205ac3dd11e224140db8e3c812b02d43488065012a046c095801b167a0434040816b16b616d41af860f0a6e147c2af4095825628845a98115016a019408d8941030a270c4058b3d021a018c1498aad01de0b2c2e0809502bd05ae0958a21058a156c4e1415f841e078a05ac0b515f104ae08d894102be04ac15a8b568257046c1ed8940816b02d408dc11b23ba046c09581970a160cfa095c12b032205aa0dfc6bb1249064651081bf03222d5c01a862a837f28840c88b57096a2f640c8811b0ca60cfa0c8d1dd02372c7408d8b5b0256086457c83d316ae01944e1818d0cfa079437d86b70e262bac5a6412b825605ae10c8af88237270c10c8af902362c7410c8af902d628841e98b5703221a241134191857e270c0c682d90df61adc1dc806482d7465c1e98b56821b01fc4058024816b01944e18941174606fc05a8a211282018c1488191232e2d6c33e81e50df61bfc35b86f5021a0f142278b3902d6056c04a81e3232e2d6c0cd846509ea192c5a9849706d248320b5c291128202d4510919716b619f4031816b03f106fe4a080f1169a0f6c5ab83d707120ff458e40b59282024405a416b92820fb4510919716b6319c5a982c103220e7c95440b5852225040c880b50d5a1bf415f82d882bf0f5c58e40b59282018c05a815f02a504ae03282911385046e148806482133dc46d88fd502563f62040c1090436020207fc2690c25020607f808100460a542f9877e81030204349816b09e5042e05f82f11d460b0a07fc0810d26042c07f858109e6453c0b3808100362f7414a91eb103d042e011810a823306c490b410b8362012c0f98589023617cc90b807f037e042c5a18118837f37049a38cf701d106d624f838708cd06b617181a280a301441a4410b8436042a084c11b0d4d02060d8818b0102046c03e408182360d3c2c483c10436008c90b82130b5e07cc2c0817501fe006c0d18109015603cc4c18269100a16b430d84830102153a084cdc102163a8c084411b8222087408d418b8b4a08742a84165858a0eaa0abc01b02ae1d0c2c1858b03422c64045838f0bf5058e8cb834f232e006c0ba859702c60dac2c2857f067a449c24e89cd08e5058e8cb81750b2e006c34385850afe0cba046c07f0f420092042c085011a0ef2085c22907ae02fa084c4cf071503ce0e1805303d500de1718036819f0d3452c4065819e23e4538897b031603cc0328a4101de0a0c8e78a7f02120b04085410981e625ec5388065148203bc14191cf14fe033c47c818b0212042e5298163128a297a084c0f312f629c40328a4101de0a0c8e78a7f019e23e406d82d70cfa1ce4177829513be113c95f84970211019606788f914e225ec07981b514a61ce44ef92ab0df61adc146816501b606b4227847100ca042a0d6c1650d1e25ec07981b514a64aac37c8741035a29c42e692bf0d720b820dac16503670a4c8ce41ad81e60b1416089df0bbe294a0b2c0f314e225ec53f82d30e7e1c049558a5302ca0b142ef89de82cb25ec0798a7105a61cfc38092ab14a6177c2ad410981e625ec53880cf11f2062c16386ff0e760b4c53f86f90e821bec391905f098629f431685cb0aa6143c53b40f381e6294c541816513be25ec15f855a81e72a0c0b289df01e604220b2d197021329fc06783db11f103ce096897b01e62a0c162855a81e704b44bd919d019e23e400d81cd0ab60ae452483c50c2218dc2df8a68819f033c10c8a52819f29c407980cf14fd03ce275828d021212bc258849901e5042633f84ea819f033c8ee868f08da13ac146819f09f213ac53b80f114e2297c227818d0212277c8cb81631505033e62d8cf302ca033c0584165851a13aa084c0f1031a0364900810915061acc26087210e5a06d453e40cf819e09f427591dd14fe06fc37f873b14e233cc1698593185a03ce54189df02ca29f2067c0cf14ee2bac2a840cf84fa13ac07880cf0df61adc0798a5f08b61ec406d8a7081e709f427591dd14fe11640799170819f13ac07880cf0e3e1c9c0c681e5037e)))) (q (q (q (ReplayFast.packedGroup 6 0x9f414a84bb02764a4c227815b02b21cbc0fe81530446073c12f402d800a086404084010ae60544010c611007e1f32002c219000a00b40108015106d008610c800500a20cb400a818b04520864002802d002a008419b402d843a086400283d500a20f4c4e7832d01164d42002c043000a04440fa4005802a4d34002804300a200b43db80790bce1d7c010802901560dc41b684d30d0500b60028043022201440ef88292296134c014c01518a10016021809301f21a1408880510f6e01e42ee90af0052028c01680ab0ace0014156409381f2014410e826707b20432045c2910aa1010e10e80510086005410884e1011603e46289273041233141e3867926b607949b786f705824a8437181d31512304c588408b89c21782029c4d304ed0146028819f002a1a3c2468211111e014c1578343039500a600a934d04f100364278029001a11c4269400d909e11c4427846f059a17cc2f7802910da13240499141001a0024057853d18f6000c90185d3241e22a41c087eb257a078c628808b02ba0e7c20c83830af6036c1f98e47026638ea049c0292282003400480af0a7a31ec42792030bde11bc23885f3059a132443685d3241e22a41c087eb257a078c628815d032a022e3ee81cd03a900a6901814d015e14f463d884f08e217cc04580290125040628383c90825022e29e920318f602bc045814d109e4f9c09b40af804614d2045c08b03be0e7c7ae81011c65024e0578969043a0f6c45d402990ee134c0ef9203012600a41cf808a8053480c26981df0126045c0148003167d00a6269920303be024c13b8d0f0051045e1cf8476815f25ac1ec896881273d741288fdc80fb005403e406f81ba02ba017c02f1be20e646bc402f823e04646fe4001873e0464196802f0a5e01346fe81dd016605b4037811713d21b6400090a70d56024c1aa812d0ae2040c21d416d8a5e06946428d78823f0e7c6bc410580464f4a07fc02307fd03be03f82c28173115488d40b7935a021c05c8ae5114602da05cc0b9166202544d68043010e0b042c884e5164902e64d68043232e021c05bc0b70219010e05c80870086043404388a2808702e404a8b2d008626b205cc9ad016f0a3c032404380860972043c087135a17cc05c8ae5016e03fc50640b9810e113c05b8a0d04fa025410c892b135a036c0b18b310be6177c552806501de473c0828b2d0d66319c0bd872116561f045924087816e28344d6808701722b9407fc11f01fe2cc208fc08104fa02548cb8649092e097207fc18d012a173416092a101fe2cb205cc087135a02dc506821901722edc94585df0cb20b6c348855d00ca06bc06540b9812a06b40b18b30810f26b40b68ae5043201f449580b7141a066404a80db039213548828875023e2d0405c80871b2d072605b8a0d135a05b457281c90432058c10c892b012a036c05b8a0d04fa2cc415d85df15962a94032820f048e03bc54581e103f604120e4c9ad02da2b9410c807d016e283404a80db01d22edc0b188a90bbe07240f6cdc100c905b605b8a0d02da0b0407b8b3082db06342e58095016e283404080ff165a117c2b840ff812a319c8cb8b2b1662128c1f540b7816e0afc57282b9159602041628b31166a17cc05b82bf15ca0194171820f1516086449582c516621a2c04a80dd025a05b407f807f135a45bc0318d8b036e0a4c552416d816e0afc57282c51662020415c8acb166a471c2ea816f26222eac4d680b9812a11546358b24816f025406e812d0875022e7278e8d02023602043c06300c9020e6e6839f093d014600a81d323ba005410e816c80430d1c00ac02100a21b3c04580b7010600543478870810702dc010916f0d9e014402f821d0172020c032897114961a040c681e50df61adc0f68a3b010e113c2fe41ed8106008402886cf22de02dc05c808b0422087416a93c505e6144c025866f1a620c72041c02100a21b3c8b780b70172022c008821103da020c32a41ed80420144367916f016e02e404585308173188454e40b781161b3c02885fd00960bf2045c02124cd0146045830b009608940f68225004200448b780b9016e022c185821d03160b542f7848d08da0c94028807509c10896045804b06161bb2045c08b18b61052045c30b0d9e08940458c5b05f9022e01093bd0d9e087429c856b01161d3a112cb3f04490c7601092eb167e1ca2185c02125b90bf6010821d278a1c4464a81db0aa10bce4ce851727890bc646b83e514190bbe72d8119073e3e92143c2872182046484d83991d3d0a1e1cf8e9e826b008c44f40f5804620e204bc0231a1d01b607a809708ae01b2087c0230ec205d2085c02303e900e601c84b2817f2de4011c4ed00460a1c08c836080c31e04030402385de0a1c08c80750b12087410d810f03e6008c08580bf1d4604d2087c21b050e046403a8589043a169c040804b004622b45258a6111da27645fc80910a323a7c0878e96826b0a1c2cb813517e90a1e177804b13060204249828685df1604040801b0f5508ee31483e107c62ada066c0cd069d04fe11d813f004a095c1208f7c85c30afc6e042d98bd617c429e83cd070216e4454840a81e74a7c079404185ae010418e853285af10b407442d380760aa2041c04f22f6020c97842cf8a7a01fc2908781129607c2165c0a5204d0b1e0e982950bd609ea161c4c501d1) (ReplayFast.packedGroup 6 0x2bdc50f807f00ba270214fc2b3057e27b2089c11325122872148c2b3057e25720dcc7b3037105962e881648507020429f427b8986168213cc02309b50916122919884ef008ca05427183e60b7a133c6330761098e1968376814f1a14053422d819a0ab210ac51b042902761dd809c844b06c40f9c0cd04c608740f9822d044907ce0f9883084c7084c2368d6f045a0874011929f02a5091611680cc845f067407440e787ba039a10ec023036200c610e8031016d055e0118156845b02048ce42258046054a109c20b010217f2105c20b23220332105c20b09020332105c02302a6089401181f3042606c4105422581022cfc34786268427020444480cc837b06f40a9420b963e05020abc08102ad033601180cc81e744dc07941c3844a0a34141808683730bbc7cd41a585ea03840a940e3a53e1a8203ac22d0a0208ba021c0231a5100364d78a6100c6038a000c119000209149018119000614f463d800100864474006820b00ea35f46b881b9060101d63cf8075034a06e62f981b8834b397c2d481c280eb16a430f81dd034a48fc10940439cd6394c12b8ea0800314f463d811924060e7c000802f1b3a095c6db400180ea0e7c42780030232480c0598043000227a412b8f4080eb0e7c08c9203050e3d8412b8fe08087046405991410012098c006811924060bbc2e3826703ea0e741b68fdd098218ec0218bef07b201d2133c0890019098e415839f070a398212fc25f04c63e4c1268fa084c7095c128905e84bf3cdc7728561004903be20080ee848f081c0a9417da6c605f20e0c29b048e070205cc2710a8100c601883c30171097638482e901d1091e0ee81cf0c2908ee11f8f008453348c1904005800a0bc20a5c0050295033600280cc81a30014068401b80360b62030c00500c10896002866c82cb006c0b24221800a12a202ac00500a901ae002806a816b001405a421d800a109208ac0050229046e002811a811b00140464157800a055a0b1c00502c50866002823a842b006c1ab4211800a17e2105c00505790826002854a83fb001417c417d803605f20c3c005030d07ee00d881e83db001425541e7800a12920f2c01b053d078e002847a83c3001424441df800a1fd20eac00508390736002834e8273001409c41cb800a23220e4c01b0fd5071e00288ee8253006c09441a3800a079a0cfc005159903ee00d80fa833b00143d04197800a2ad20cac01b0a59062e00d85228313006c28f417f800a4a8a0b6c01b22b5057600d850482b7001466a4159803611020a9c0050441054600281a2827700144634133800a2332098c00511e504b600288ea824b0014486411f800a23a208bc00511fd04460028914821b001446740e7800a244a071c005125902ee00288c28173001449040af800a23c2055c005122d028e00289488143001448e409f800a23da049c0051195022e00288fa810f00144814079800a235203ac00511c5014600288ba80870014470403f800a255a016c005120100ae00288c08053001448c4021800a246a00cc005123d005647a8005800a00640cb8015005200b42bb4005802a00649a68d2705d647740148c91000a02040fa802100561f52016c019232e065c00a868f23ba2bac2468c7d005a0c8c0bf833306ed00762ee801c805700542bc91fb18d614249414021800a17cc00a8019032e02ec010821d0d42005420691fb0a120abc0654021800a17d42f680150032065c05d80a1269a349c17580810626200c27180210432082c0fa82a30511008600a802b0033001402880190be60054010821900fe010c040821d00ca0b9c01780e9024a040c1db4021800a008402880190be614f400a934d00ea00fc01683650622483c1634075800a14f400a821d033a0854172918f038d008602880210be60012010c0150041014603c805106220a1c00a802f00ea0bbc03f81dd061e03a203cc0151a4e00140288079052a09a403f8bac80f300140ce82150526135a028c019043200fc002829504c6010c03c805113f901e600a800501020874017828700f216a40f64079a18a401c295837e80a3006410c83d900f100fe021805100f20f7c4fe402186ce04c401640198d0a008410c8211000a020414a8087007e4cc43e6838d0c1a00640fa4087802a001410c82950bba08449a6804304f60c442138005002a17cc3978365005a01b498c4021802a349c00280810042471a021c0150a9a409c0218d590d120874043800323ba2bac01680e706ed021e03a8015111e027c8138043043e356203ac01500ea0d8401640438432010a016c005043a00b40434079843a0aac98a4043800a010c10e807923ba021a03cc04300a20aac021821d077e00141658af080870f540214051802a00bc1a8828680874774016c051008600b400282190596022a028c07900a200b4002821907861a3c62d8c7d089e0b2c002827d043a2694585920126c101e60218079011615ec028800504fa0f0c4d28b0f031a129c302839081170f0c58a4079805a001410c82ca80a30014016821907860b2c56e4043805a001410c82cb078600b410e84750eba001410c827d16162c3c0718adc805b05d41ec801518a2282c4d58b1b01b2001410c818904fa2b8c9aa86fb0d6e02e459186f70dc61bfc36386e90d02349c1088a890b1e00b452e8a8913560364002821915c6)) (q (ReplayFast.packedGroup 6 0x44e940b580022c2204dc00116c9025e0008b6c8107000455c40758002054a037c10306a6258202ec26900e9015e11f805680870004032813107ca29d2011cdcd0c4600265d380e50561000610d827901ae000414a85dd0d1a00242198043089e28e402d80a5016a1e8c5f3805d00b6132422787a30e6a037c4548101017a008a02ec043089e13ea011c53d158a16f4387800704290026021844f00020a543468a39004607d42b681f1001201748a080010086113c037405d80021a34021844f052a28e402d80a5016a008c919822700ba09c2021c0010d1a034405c85f30136010c06b835b020a025c13c81c70b2a020c8bd85b7064d035e05a80231d81026e04d80d1816a008c06884710bc5034605c807d04ee000405a80230be611b4760862f060a0c0c005850d238a034400380b5012e0d140da40d180fa098c0f640b9816a008c2f14001816a008c760813501ea00044d440b5808602d2041c023010502d68a5810a815b108c04240a7830a362204ec0b90419026e346810e813300bc0ee8286811b2fb40a94089819a4f12042c071010a01f41e593c720e5021603887a900e200ec3ef407180e2378c08c848480e30e646bb4053826e014a036c1dd2021017604e831a80834f9c03f870908e206c4020888906fa13f42fe81c302d6175c02d8091145213447268e450bca102423e8e4a8083010403f870908e20174268823500da01c4022817880e311c4037c0a506cd01b603885cd0032280c4d18b0301221154726405d88e2016c5ee40418d1e1ddc0bd805b08e20a5405287350f461f9a013ce691cda38ec6b880271cad00c6018808900b900c601881b100b601b43be82c9043602d43e6819505ba19240208781045501b6018805b03621f34082805b006206c43e687c50eaa0fc402e80890506016c0a9803103621f343e2875507e20a54238860b0d0a111409486250345017602d803103621d541f88471080900c6018805b02c61a14116403180b6055c3e686590062016c12a815709e100c602d83030a760c1400187cd0c924cc40048ab101fe0ed4018405b80da016c04680850416242c44892e308d2026c02e80f70d0a191c0ca893d027a01bc06e406d80b60234036860f048901b602d8085011a01b48d7824480db173c04c92330016100c02d85eb011a0214105890b11224b8c234809b022605040b2893d068201b204cc05b011a0214105890b11224b8c234809b0226173c2e880990bd6079449e806d1c220c7c0a0409981360214105805b011a242c44892e300ba22dc9ec835c810b016c04685cf0ba217a42f980e10aea1594053919d02d20214312815e810b026c07b805d022617cc02d919d01320344012828f0d41016e046808517b61744056808d010a026c089805d0b9e17cc238846d06060b7409580d702a61edc02d812881af183430786330c22199438a81f4815b044c2e785d1034a02140468bda810b0214066811301ae03dc05680c10d420ce41708cee815b044c0a94085819a02342e785d10d0a062409085e905ea059430880ad0c4a05f404281ff247902b6090818905ea044c2e785d102a602b441887af02bd0486066808d0d0a191c066808d0b9e174434286110c1e04840a8815904ce033408980d7011a017407b80c10aa237246e08221133105660ac8611063205f4060826682a300248a04121a35e17440ac860f0136044c06b808d00ba03dc342815102a60a543b181bd03820c3c18440d781ae17a40708575191e023421e40e1811a17442e7815d043a4d8a06bc213011a4d8c109808d0b9e174434280d710aa07ac0be40d781ee035c03f853700fa084c046805d032a0b74215839481af17442e785c3011a084c924408d8b9e174406b808d00ba03dc03f80e916ea01fc07483dd0339023609085d10b9e023426c80e102a62e1c8ce4121811a173c2e884d902ba068a06ec2f708a2117c4c8408d8c6a017407b8685048614dc17a85db011a467403f81210162009406e813c824318d429b808d233a1a1412185db0ce201742e880f7024204f415c812701be0a040b9412181ee01fc34286350ba2090c2ec82f50ce2173c1268237024104f63a5845108be259a090c1211e09026e07b807e811b174431a86850486176c17a85370ce2017407b808d05660afc09389ef13c609fc05884550521023631a86850486176c2ec82f50a6e19c402e85cf0ba203dc0938121086a01fc1be8709046e05ac78282b908aa262a02ec16700ba04f434285370ce203dc203808d07d2026a0b3c05d0d0a04f429b8671055a03dc153837c827b17442e7815d043a0174342813d092e191a09ec2ad0b9e174426c809502ba059c0c580f7027a01fc117413d83aa173c2e884d9012a1a040ae8091027a08220eac5cf0ba213640ae80f703a9062e2e785d109b202540ae80f703160f0c508418b855a173c2e884d9012a057415f816781560f4457441278ce2090c09381ef0315044e2e785d101af13641f4405d80ba1bc437b8611055a03dc082818704ba025414f920480bb17440ac860d0c1e184431a8603055a03dc34282ab00ba01fc12e829f01d2035c089829d0446041415e82af0be613dc0b381bd03f50af693f8986855f01fc09f42ad843602d2155c61101ee01fc12e829f01d206741f281050129097603f825c81af263c06b89ec80bb) (ReplayFast.packedGroup 6 0x7401d815b082100ee0ad801d0872013200ec10b033e017c01d81eb253a0124052804d04ae08fc00e8891263901260588251018500ee0ad801900be00ec05881db01a900ee00c819f023a1aa401d82570a9100ee11d80e8803301f40cf805f05f600641258257047e02c4052837305c6056c21c803b003a0b4404292ff03fa00fe085807d05460a84121818105fe080c0bf82a8803b0074550403b80fa06c40cf86a91c7e0e94784401985f601f40d88392802701d401d80130046005401f827d006217cc14980030032040c04a81ad07f6026c0df8082807f00ec0858015114600c427380528077004c2738075007600fc03a803101721a440098023002a006405888a301ba0b1444891af113a4e0200cc03101720384273829301be2494377873b006a006475c8094807f01d400984e707b6028c018803b01e2012401f403b8d22005413e81491122071401a93cc8027139c009846f0251004e01d802309ce0054009807d02ea02dc034846300ea11ac09a80f3036e371a009c4e702261d7c18b87670886004c1b24049a39e025201dc3db0055005600a83d900c90056032801507ba027a00ac00b021a00c4045803b0002063403280af00ea012490286f90e820054064811e802b022c5f6813125520052024c03100020b040454043841e008a01dc10d005500b6348804f02160a62011c02307ba01d400583db01ad008e03a800b022e0f6401640138096004418b803b0c2e05b4335801280433b9c77c81cf1b3500760e88eec8033064c0c7802a801f01d494f8112801b008c6e04003801a024400c8497001a303c227807f028a007407e8265087e01642ef800304fa17cc137826b01960004021811900ca45c400789788007006403f800d003a03f401880cd028a07d413280590bbe125c0018c0f089e02244cf80750002476c03c8020803b1e040668003001a007402a820103e9007606683af1d8100660018019019a10f200cc0910019000e001800d80fe006400e800d08e217d42f981b1009607d4060820303d20a2406580e2803b00340d8807503ea0664024801d007a103403080c50cc60dc2024c4710019007e45180748033006400ec00d00960d8200cc00d0362012c20681f5047a0b3c238807901c5003603f93d70019005e00e8294801b01f400c801f001a0204198864913e201f400b400d80fa07cc00f801904a6003445184e0803f006403e85f300b6228c112800100ee048427082c10741006603e8019009217cc03b4019892e01f400c85cb0be6016c45182250242138403a800103ea01e40f482171489006603e801901f207cc0fa88a309c201d40538079019d006600c8143028a007c0b180ab01fa080403a800b07520a4c0a740ab82422edc063827300fa05dc13583cf052a0ab423685cd0012131a00cc23d01021bca00bc12105820aec00b92430001005e092898d00322912006c64900e20ecc00b800c814f3a4c84783a520e9028601880be812311b42388d6f001601fc5db8c67043e125403a40878872019c1a880a680f307fc0e9406788722e12031c06700d200aa014c0b30119008614681d8800304ac000401980c608ca000c00101ca0f740104001800200a400c40418532074a014c3d501cd006600080b707ae0282000c001056a00c426893e680030004018813b0bb606c409684fd014a010403f8709026608e2000c13b006204b400c80a101a203d405a80bd00c6024425f809501b21154083800102090066018802907ba0062014c13d0d1e11c40d8812d0af601d41ee802900f2017c1e181110b4613cc009844d0906157405584551c5d01e609e813b0af619e423880790786044203cc07900ea1a3c0c3812d0b464a7c2798013089a0c3424180ab0aba19c422a81550916021c1428b62827b0f74015413b8336130c1fb412d825a04361ee80648203030403a403785ca00da05dc25101d1024e5f0843905ad01462aa8db48057040404980bb00a200c408682c5020219e409d800b005631e42bd86f90e8218c205dc13d02020f5415a80ba827b0404049c3d90125042e025807c816301c401c807c8017002c8ce40ad858a079a035d13105b606ba005c945036646442f9806b27ae0c14181800b0a1a08c4124406ba32217b401885f3062a01ac04081a10d2a02b413d8ec1054a15ba056c08100fe1344760847d0fa20e641cf81a6810b05dc13a4039810a02b40d8863d00720214056802504ae0a1a01cc0390b520252042ce5900be02140d8864e815b017c056814b03623e5c847825920c502b61cb80848073017c042804b016202b4210841b021600e4845410b80be012c0a580ac8097042c0a3804b06b605c2085c471021504e60fb8074801f036c1468455001d02366da85a91b6d0006000808c826f000412340e38002038a002c001000902de00080b680d7000403540958002025208ac001022901960008064826b000410c413380020fd2098c00103c504ae00081e0825300040e64121800204e208cc0010ec9044e00081a2821f0004968410b8002065a01ac0010069041600089f2820700045594101800204ca07fc001146103de0008ab68147000405140a18002028207ac001140103960008b0481c300044e540df8002262206ec00112d500fe000803e805b000401640d780022a52068c001134102f60008b008173))) (q (q (ReplayFast.packedGroup 5 0x3c0dc8019000200540268051021d003e018800701dd002600c81b90322019c1a980a8800f001c0398009001e004400d80330ef6084200dc00700e6003c172819f009606a2004c019001e0b94171800700e6012c00d81f50022067c00e8009055a15b414d8b4102f2084200ec19f05ca06a200dc019001e0b94171800700e6012c42a9191033e0b4c0b781a9007614f42238025127a16cc01a82ad0b52072c0978ee8801f02940034009833e021498e826d007e4bfa003c00900920024001804f000d00261b38007003e0b8c1528009006614f4012894b0421002617182a5001e00245db803d0996032c00a400f85c600dc124803d07460adc1b2400780323254003835508e2003a003c00706cd005e00c920f05de24f44a581aa800f007c0808365000e00f400b4007865a2d7c00383170225001e0a6801d228200ec29e801b000e016c264886d11520cac1d681c8803b4474013801d006a0f64010811503be00aa00fc01f008a01262f980030013002400a40278032009c732401d803200747324047812e0b1407f404580fe007c0188015008e00240228366801300646e08067030600240eb825b1dad011e00c8dc10b66048c1208046803f007c0248003009e046c09b8075052a081423881ff04de06ec0c080310bea1334243809c809301fc024801f026e4a54124801b06cd007e00f800300a6013e027803783f20814103803680a7007c001829504d2013e2f9824880930a4c930401f820201fc00c8293226e0d8c17782e505c6012401d804f0b7a007a027c019127a023c1564049975a196416d8503024e0172023cd8903ae3b5a014c5a9050d008600c8028803b006432181088033089400a804903ea007400c80470042480c027820f1576089a027c049008e008490180750182014c00c8dcd074a127a024c01d00920774550404d80c60052024c01d003200bc12b823f1b19008600e825900ad007e0fc82050d2d007600e85bd003d007600e840d0872011c00a401f803a016c514401d803a007c10780210029011e00c80988043020400f8019052a09a46e08257052e011c00c8020803b007c00e8003042617f4023c61d1acd007e00f807505ca011c001804e808f007c02480470032013412b80210029014e02981cf00d9014e00c86e4809f2244035402180420774130404d8032370400a4049855a01d2023c0d304d20bb40128093018e451c0038228804b00c4907401f803e012200ec019003a01c4012825720ae0a1c1a588ad049e123c32080db082e10a4050804720ba097c82d83ef20b1012603a919d0032005401880528077016c3d1401d849602ea00cc0150032) (ReplayFast.packedGroup 3 0x260038b3700620064008800d00120b94171800b052600540268db50aaa083c01180ed002636840db80f6802300c400c800d0012002c00a804d005e0144007c047041e004a006c0310012001c09080b7001a005417182e50526083c07685aa801b00c400780030012001c09085f3049200dc0068014801f00c403f8019000e048405b800f005202b4046400f803236dc7f08fd71f4a3ba4162806e8013002400d80030be6006404381b88013006400d800f000e03ac0b0816316be0044004853d002d006e00c8007001e058c09080b70af63e94160800080231e045db8307007a15e4300850901f60ca2007c0190062)) (q (ReplayFast.packedGroup 2 0xe00d807b0036000c00b86910362001c00a87590081006e00c801b0072005c016801501860934445401b803200540e9801700862c841b0801b003214f4012813e8037093c00cc1b1000d005e0d88009002e003401c40178362002400a813903a60304011401380323e32008c0191b690036000828b0029) (q (ReplayFast.packedGroup 1 0x44518031001622b4007800902420b140028a0a8013018c2aa80108003001c0018001001a00c400982c10241001e04080088007005c00180191145) (ReplayFast.packedGroup 0 0x54001807d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27910 : (runProg 6 (evenMask 217) (s27910,get4 s27910 0) p27910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27910 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4250 u84 84),(R Z7348 u94 94),(R u1 Z8 1)⟩,⟨(R u88 Z1158 88),Z5145,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),(R Z6098 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R Z3123 u116 116) 124),Z6839,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4588,Z7677,(R u1 Z200 1)⟩,⟨(R u26 Z1396 26),(R Z5309 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2328,Z6256,Z2328,Z2328⟩,⟨(R u63 Z3273 63),(R (R Z6968 u70 70) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z579,Z4810,Z7804,Z579⟩,⟨Z1754,Z5740,Z1754,Z1754⟩,⟨(R u49 Z2515 49),Z6555,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3619,Z7097,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),(R Z4979 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5947,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u86 Z2783 86),(R Z6727 u70 70),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z4008,(R Z7217 u82 82),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R Z7389 u116 116),(R u65 Z34 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5175 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2150,Z6140,Z2150,Z2150⟩,⟨Z3194,Z6861,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z334 79),(R Z4672 u106 106),(R Z7697 u94 94),(R u79 Z334 79)⟩,⟨Z1490,(R Z5610 u106 106),Z1490,Z1490⟩,⟨(R u38 Z2353 38),Z6414,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3351,(R (R Z6990 u70 70) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),Z4860,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1809,Z5774,Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R Z6591 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3716,(R Z7118 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z794 79),(R Z5009 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1941 38),Z5995,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),(R Z6748 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R Z4064 u76 76),(R (R Z7244 u82 82) u94 94),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z4482,(R Z7584 u94 94),Z88⟩,⟨(R u26 Z1294 26),(R Z5244 u84 84),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2229,(R Z6186 u82 82),Z2229,Z2229⟩,⟨Z3224,(R Z6889 u70 70),Z3224,Z3224⟩⟩,⟨⟨(R u1 Z426 1),(R Z4740 u76 76),(R (R Z7730 u94 94) u116 116),(R u1 Z426 1)⟩,⟨(R u26 Z1513 26),Z5659,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2377,Z6464,Z2377,Z2377⟩,⟨Z3452,(R Z7014 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z697,(R Z4886 u106 106),Z697,Z697⟩,⟨(R u40 Z1829 40),Z5831,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2594,Z6656,Z2594,Z2594⟩,⟨Z3765,Z7143,Z3765,Z3765⟩⟩,⟨⟨Z963,(R (R Z5038 u76 76) u106 106),Z963,Z963⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6030 u70 70),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2953 113),(R Z6768 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4140,(R Z7266 u82 82),Z4140,Z4140⟩⟩⟩,⟨⟨⟨Z146,Z4540,(R (R Z7640 u94 94) u116 116),Z146⟩,⟨(R u26 Z1311 26),(R Z5276 u84 84),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2257,(R Z6216 u82 82),Z2257,Z2257⟩,⟨(R u127 Z3252 127),(R (R Z6909 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4764,Z7757,(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1631 u24 24),Z5711,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6518 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3517,(R Z7047 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z737 15),(R Z4911 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5857,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2700,Z6699,Z2700,Z2700⟩,⟨Z3875,(R Z7170 u116 116),Z3875,Z3875⟩⟩,⟨⟨Z1023,(R Z5072 u84 84),Z1023,Z1023⟩,⟨(R u40 Z2048 40),(R Z6064 u70 70),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3057 127),(R Z6818 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4202 u84 84),(R (R Z7290 u82 82) u116 116),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R Z7352 u94 94),(R u65 Z20 65)⟩,⟨(R u88 Z1165 88),Z5151,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2138,(R Z6103 u82 82),Z2138,Z2138⟩,⟨(R u63 Z3140 63),Z6844,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4634,Z7683,(R u65 Z237 65)⟩,⟨Z1402,Z5469,Z1402,Z1402⟩,⟨Z2338,Z6276,Z2338,Z2338⟩,⟨(R u127 Z3293 127),(R Z6974 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z588,Z4835,Z7833,Z588⟩,⟨(R Z1762 u106 106),Z5751,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,Z7105,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),(R Z4988 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1929 38),Z5959,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2794 86),(R Z6731 u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨(R Z4024 u106 106),(R Z7225 u82 82),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4432,(R Z7395 u116 116),(R u1 Z38 1)⟩,⟨Z1274,Z5180,Z1274,Z1274⟩,⟨Z2154,Z6151,Z2154,Z2154⟩,⟨Z3198,Z6873,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z343 79),Z4690,(R Z7707 u94 94),(R u79 Z343 79)⟩,⟨(R Z1494 u94 94),Z5628,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u38 Z2357 38),Z6430,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3372,(R Z6995 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),Z4864,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,Z5779,Z1815,Z1815⟩,⟨(R u49 Z2542 49),Z6599,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3725,(R Z7124 u94 94),Z3725,Z3725⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R u40 Z2871 40),(R (R Z6753 u82 82) u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨(R Z4090 u76 76),(R Z7248 u82 82),(R Z4090 u76 76),(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4500,Z7604,(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),(R Z5255 u84 84),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2238,(R Z6194 u82 82),Z2238,Z2238⟩,⟨(R Z3228 u94 94),(R Z6893 u70 70),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4745 u76 76),Z7737,(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5665 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6492,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3458,(R (R Z7028 u70 70) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z719 u70 70),Z4891,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1833,(R Z5838 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2632 113),Z6668,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3794,Z7150,Z3794,Z3794⟩⟩,⟨⟨(R Z967 u84 84),(R Z5043 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2036 40),(R (R Z6035 u70 70) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2961,Z6775,Z2961,Z2961⟩,⟨Z4150,(R Z7271 u82 82),Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z161,Z4552,Z7644,Z161⟩,⟨Z1369,(R Z5289 u84 84),Z1369,Z1369⟩,⟨(R Z2266 u60 60),(R (R Z6222 u82 82) u116 116),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u127 Z3256 127),(R (R (R Z6914 u70 70) u82 82) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4772 u84 84),Z7761,(R (R Z510 u90 90) u106 106)⟩,⟨Z1659,(R Z5725 u106 106),Z1659,Z1659⟩,⟨(R u40 Z2465 40),(R Z6527 u94 94),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3566,(R Z7051 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z744 79),(R Z4917 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z6707 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3934,(R Z7176 u82 82),Z3934,Z3934⟩⟩,⟨⟨(R u86 Z1051 86),Z5127,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2084,(R Z6072 u70 70),Z2084,Z2084⟩,⟨(R u124 Z3100 124),Z6824,(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨(R Z4210 u84 84),(R Z7296 u94 94),(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4332,(R Z7359 u116 116),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5165 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2142,Z6120,Z2142,Z2142⟩,⟨(R u127 Z3154 127),Z6850,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4646,(R Z7688 u94 94),(R u38 Z262 38)⟩,⟨Z1411,(R Z5490 u106 106),Z1411,Z1411⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6980 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z618,Z4848,Z7842,Z618⟩,⟨Z1786,Z5764,Z1786,Z1786⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3644,Z7109,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),(R Z4996 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1933 38),Z5968,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),(R Z6737 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z4036,(R Z7233 u82 82),Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4454,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨(R Z1285 u90 90),Z5187,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,Z6163,Z2189,Z2189⟩,⟨Z3203,(R Z6878 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z353,Z4710,(R Z7722 u94 94),Z353⟩,⟨Z1499,Z5639,Z1499,Z1499⟩,⟨Z2361,Z6444,Z2361,Z2361⟩,⟨Z3420,(R Z6999 u70 70),Z3420,Z3420⟩⟩,⟨⟨Z688,Z4877,Z688,Z688⟩,⟨Z1821,Z5787,Z1821,Z1821⟩,⟨(R u49 Z2548 49),Z6612,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3739,Z7129,Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5029 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,Z6016,Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6759 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨(R Z4100 u76 76),(R Z7253 u82 82),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4516,Z7629,(R u65 Z118 65)⟩,⟨(R u26 Z1302 26),(R Z5264 u84 84),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2243,(R Z6199 u82 82),Z2243,Z2243⟩,⟨(R u63 Z3237 63),(R (R Z6898 u70 70) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4751 u84 84),Z7743,(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5683,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6498 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3465,(R (R Z7034 u70 70) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),Z4897,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1837 40),(R Z5843 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2636 113),Z6676,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3823,(R Z7160 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z974,(R Z5053 u76 76),Z974,Z974⟩,⟨(R u40 Z2040 40),(R Z6051 u70 70),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 Z3002 124),Z6781,(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨(R Z4164 u106 106),(R Z7282 u82 82),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨Z174,(R Z4564 u106 106),(R Z7649 u116 116),Z174⟩,⟨Z1376,(R (R Z5295 u84 84) u106 106),Z1376,Z1376⟩,⟨(R u124 Z2285 124),(R Z6228 u82 82),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u127 Z3260 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4777 u84 84) u106 106),Z7765,(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5729,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2496,Z6535,Z2496,Z2496⟩,⟨Z3589,(R Z7057 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4927 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z5883,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨(R Z3982 u84 84),(R Z7183 u82 82),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩,⟨⟨Z1075,Z5134,Z1075,Z1075⟩,⟨Z2107,(R Z6084 u70 70),Z2107,Z2107⟩,⟨(R u124 Z3110 124),(R Z6829 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩,⟨(R (R Z4228 u84 84) u106 106),Z7331,(R (R Z4228 u84 84) u106 106),(R (R Z4228 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4354,(R Z7374 u116 116),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5169,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2146,Z6130,Z2146,Z2146⟩,⟨(R u127 Z3165 127),Z6855,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4656 u106 106),(R Z7693 u94 94),(R u15 Z318 15)⟩,⟨Z1452,Z5592,Z1452,Z1452⟩,⟨Z2349,Z6404,Z2349,Z2349⟩,⟨Z3318,(R (R Z6984 u70 70) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),Z4853,(R Z7852 u116 116),(R u79 Z645 79)⟩,⟨Z1797,(R Z5769 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2533 113),Z6580,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3703,Z7114,Z3703,Z3703⟩⟩,⟨⟨(R u79 Z787 79),(R Z5004 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5988 u94 94),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 Z2841 127),Z6744,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨(R Z4052 u76 76),(R Z7237 u82 82),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4466,Z7576,(R u65 Z63 65)⟩,⟨(R u26 Z1290 26),(R Z5236 u84 84),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2217,(R Z6170 u82 82),Z2217,Z2217⟩,⟨Z3214,Z6883,Z3214,Z3214⟩⟩,⟨⟨(R u88 Z396 88),Z4726,(R Z7726 u94 94),(R u88 Z396 88)⟩,⟨(R u26 Z1506 26),Z5651,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u38 Z2365 38),Z6455,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3436,(R Z7008 u70 70),Z3436,Z3436⟩⟩,⟨⟨Z693,Z4882,Z693,Z693⟩,⟨(R u40 Z1825 40),(R Z5820 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2572 113),Z6623,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3760,(R Z7134 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z941,(R Z5033 u76 76),Z941,Z941⟩,⟨(R Z2027 u104 104),Z6023,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6763 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4122 u84 84),(R Z7257 u82 82),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4528 u106 106),(R Z7634 u94 94),(R u65 Z129 65)⟩,⟨(R u26 Z1306 26),(R (R Z5270 u84 84) u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2249,(R Z6210 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3248 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z472,Z4760,Z7747,Z472⟩,⟨(R Z1627 u24 24),Z5704,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,(R Z7040 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4904 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1853,(R Z5849 u106 106),Z1853,Z1853⟩,⟨(R Z2669 u60 60),Z6687,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3861,(R Z7164 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z984,(R Z5063 u84 84),Z984,Z984⟩,⟨(R u40 (R u38 Z2044 38) 40),(R (R Z6058 u70 70) u94 94),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6808,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨Z4180,(R Z7286 u82 82),Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4574,(R Z7657 u116 116),(R Z190 u84 84)⟩,⟨Z1392,(R Z5302 u84 84),Z1392,Z1392⟩,⟨Z2318,Z6244,Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R Z6931 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4781 u84 84),(R Z7784 u116 116),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2504 u104 104),Z6547,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3615,(R Z7065 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4933 u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),Z5907,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),(R (R Z6720 u70 70) u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3998,(R Z7187 u82 82),Z3998,Z3998⟩⟩,⟨⟨Z1141,(R Z5141 u106 106),Z1141,Z1141⟩,⟨Z2122,(R (R Z6091 u70 70) u116 116),Z2122,Z2122⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6835 u94 94),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩,⟨(R Z4238 u84 84),(R Z7340 u116 116),(R Z4238 u84 84),(R Z4238 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4252 u84 84),(R Z7349 u94 94),(R u1 Z9 1)⟩,⟨(R u88 Z1159 88),Z5147,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),(R Z6099 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,Z6840,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z213 1),(R Z4622 u106 106),(R Z7679 u116 116),(R u1 Z213 1)⟩,⟨(R u26 Z1397 26),(R Z5311 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2329,Z6260,Z2329,Z2329⟩,⟨(R u63 Z3274 63),(R Z6970 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z580,Z4827,Z7810,Z580⟩,⟨(R (R Z1759 u102 102) u106 106),Z5742,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2516 49),Z6556,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3620,Z7101,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z759 15),(R Z4980 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5954 u70 70),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u86 Z2788 86),(R (R Z6728 u70 70) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z4012,(R Z7222 u82 82),Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z35,Z4422,Z7390,Z35⟩,⟨Z1235,(R Z5177 u106 106),Z1235,Z1235⟩,⟨Z2151,Z6147,Z2151,Z2151⟩,⟨Z3195,Z6869,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z335 79),Z4678,(R Z7700 u94 94),(R u79 Z335 79)⟩,⟨Z1491,Z5611,Z1491,Z1491⟩,⟨Z2354,Z6416,Z2354,Z2354⟩,⟨Z3352,(R (R Z6991 u70 70) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R Z4861 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1812,Z5775,Z1812,Z1812⟩,⟨(R u113 Z2538 113),Z6594,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3719,(R Z7119 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R Z810 u76 76),(R Z5011 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1942 38),Z5996,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),(R Z6749 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨(R Z4072 u76 76),(R (R (R Z7245 u82 82) u94 94) u116 116),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4486 u106 106),(R (R Z7585 u94 94) u116 116),(R u1 Z90 1)⟩,⟨(R u26 Z1295 26),(R Z5247 u84 84),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2230,(R Z6188 u82 82),Z2230,Z2230⟩,⟨(R Z3225 u94 94),(R (R Z6890 u70 70) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4741 u76 76),(R (R Z7731 u94 94) u116 116),(R u65 Z434 65)⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨Z2378,Z6472,Z2378,Z2378⟩,⟨Z3454,(R Z7015 u70 70),Z3454,Z3454⟩⟩,⟨⟨Z704,(R Z4888 u106 106),Z704,Z704⟩,⟨(R u40 Z1830 40),Z5832,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2597 49),Z6659,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3767,Z7144,Z3767,Z3767⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5039 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6031 u70 70),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2955 113),Z6769,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4142,(R Z7267 u82 82),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z158,Z4542,(R Z7641 u94 94),Z158⟩,⟨Z1341,(R (R Z5285 u84 84) u106 106),Z1341,Z1341⟩,⟨Z2260,(R Z6218 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3253 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4765,Z7758,(R (R Z507 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),Z5713,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6520 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R Z7048 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z741 15),(R Z4913 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1868 u116 116),Z5859,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2707 49),Z6700,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3878,(R Z7171 u116 116),Z3878,Z3878⟩⟩,⟨⟨(R Z1044 u22 22),Z5115,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z2049 40),(R Z6067 u70 70),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3061 127),Z6819,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4204 u84 84),(R (R Z7291 u82 82) u116 116),(R Z4204 u84 84),(R Z4204 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4324,Z7354,(R u65 Z21 65)⟩,⟨Z1168,Z5153,Z1168,Z1168⟩,⟨Z2139,(R Z6104 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3151 127),(R Z6845 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4636,Z7684,(R u65 Z238 65)⟩,⟨(R u26 Z1405 26),Z5470,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2340,Z6280,Z2340,Z2340⟩,⟨(R u127 Z3294 127),(R Z6977 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z589,Z4838,Z7836,Z589⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5761 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3639,Z7106,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),(R Z4991 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1930 38),(R Z5962 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u86 Z2797 86),Z6732,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z4028,(R Z7226 u82 82),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4444 u106 106),(R Z7396 u116 116),(R u1 Z39 1)⟩,⟨Z1280,Z5183,Z1280,Z1280⟩,⟨Z2155,Z6155,Z2155,Z2155⟩,⟨Z3199,Z6874,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z344 79),Z4694,(R Z7708 u94 94),(R u79 Z344 79)⟩,⟨(R Z1495 u94 94),(R Z5634 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2358,Z6436,Z2358,Z2358⟩,⟨Z3378,(R Z6996 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z669,Z4865,Z669,Z669⟩,⟨Z1817,Z5780,Z1817,Z1817⟩,⟨(R u49 Z2543 49),Z6600,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3729,(R (R Z7125 u94 94) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1978 40),Z6008,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6754 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨(R Z4092 u76 76),(R Z7249 u82 82),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4502,Z7618,(R u65 Z115 65)⟩,⟨(R u26 Z1299 26),(R Z5258 u84 84),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2240,(R Z6195 u82 82),Z2240,Z2240⟩,⟨(R Z3229 u94 94),(R Z6895 u70 70),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4747 u76 76),(R Z7738 u116 116),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5669,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6494 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3460,(R Z7029 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4893,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1834,(R Z5839 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2633 113),Z6671,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3799,Z7151,Z3799,Z3799⟩⟩,⟨⟨Z969,(R Z5044 u76 76),Z969,Z969⟩,⟨(R u40 Z2037 40),(R (R Z6036 u70 70) u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2965,(R Z6776 u116 116),Z2965,Z2965⟩,⟨Z4152,(R Z7278 u82 82),Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z164,Z4560,Z7646,Z164⟩,⟨Z1370,(R (R Z5292 u84 84) u106 106),Z1370,Z1370⟩,⟨Z2273,(R (R Z6223 u82 82) u116 116),Z2273,Z2273⟩,⟨(R u127 Z3257 127),(R (R Z6915 u70 70) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4773 u84 84),Z7762,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5726,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2477,(R Z6528 u94 94),Z2477,Z2477⟩,⟨Z3572,(R Z7052 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),(R Z4918 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1873 38),Z5867,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),Z6711,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨(R Z3976 u76 76),(R (R Z7177 u82 82) u94 94),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u86 Z1053 86),Z5128,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2096,(R Z6079 u70 70),Z2096,Z2096⟩,⟨(R u124 Z3101 124),Z6825,(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨(R Z4216 u84 84),(R Z7321 u94 94),(R Z4216 u84 84),(R Z4216 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4342 u106 106),Z7360,(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5166,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2143,Z6123,Z2143,Z2143⟩,⟨(R u127 Z3162 127),Z6851,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4648,(R Z7689 u94 94),(R Z268 u22 22)⟩,⟨(R u124 Z1427 124),(R Z5491 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z6981 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4849,Z7844,(R u15 Z621 15)⟩,⟨Z1788,Z5765,Z1788,Z1788⟩,⟨(R u113 Z2530 113),Z6571,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3651,Z7110,Z3651,Z3651⟩⟩,⟨⟨(R u15 Z767 15),(R Z4998 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1934 38),Z5970,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2834 127),Z6738,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z4038,(R Z7234 u82 82),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R Z7567 u94 94),(R u1 Z43 1)⟩,⟨(R Z1286 u90 90),Z5189,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2191,Z6164,Z2191,Z2191⟩,⟨Z3208,Z6879,Z3208,Z3208⟩⟩,⟨⟨(R u40 Z366 40),Z4712,(R Z7723 u94 94),(R u40 Z366 40)⟩,⟨(R u26 Z1501 26),Z5640,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u38 Z2362 38),Z6448,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3432,(R Z7000 u70 70),Z3432,Z3432⟩⟩,⟨⟨Z689,Z4878,Z689,Z689⟩,⟨Z1822,(R Z5817 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2549 49),Z6616,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3756,Z7131,Z3756,Z3756⟩⟩,⟨⟨(R Z887 u22 22),(R Z5030 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,(R Z6018 u116 116),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R Z6760 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4106 u76 76),(R (R Z7254 u82 82) u116 116),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4522,(R Z7631 u116 116),(R u65 Z126 65)⟩,⟨(R u26 Z1303 26),(R Z5265 u84 84),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2244,(R Z6200 u82 82),Z2244,Z2244⟩,⟨(R u63 Z3238 63),(R Z6899 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4756,Z7744,(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5689 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6500 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3488,(R (R Z7035 u70 70) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z4898,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1838,(R Z5844 u106 106),Z1838,Z1838⟩,⟨(R Z2645 u116 116),(R Z6679 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3830,Z7161,Z3830,Z3830⟩⟩,⟨⟨Z978,(R Z5055 u76 76),Z978,Z978⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z6052 u70 70),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6782 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z4174,(R Z7283 u82 82),Z4174,Z4174⟩⟩⟩,⟨⟨⟨Z180,Z4568,Z7650,Z180⟩,⟨Z1388,(R (R Z5297 u84 84) u106 106),Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6231 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3261 127),(R Z6922 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4778 u84 84),(R Z7766 u116 116),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2501 u104 104),Z6536,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3593,Z7058,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z5890,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6715 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨(R Z3984 u84 84),(R Z7184 u82 82),(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z5135,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2108,(R Z6087 u70 70),Z2108,Z2108⟩,⟨(R u124 Z3113 124),(R Z6830 u94 94),(R u124 Z3113 124),(R u124 Z3113 124)⟩,⟨(R Z4232 u84 84),(R Z7332 u94 94),(R Z4232 u84 84),(R Z4232 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4356,(R Z7385 u116 116),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5172 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2147,Z6131,Z2147,Z2147⟩,⟨(R u127 Z3166 127),Z6858,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4658 u106 106),(R (R Z7694 u94 94) u116 116),(R u15 Z320 15)⟩,⟨Z1469,Z5594,Z1469,Z1469⟩,⟨(R u38 Z2350 38),(R Z6408 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3320,(R (R Z6987 u70 70) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),Z4855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1798,(R Z5770 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2534 113),Z6583,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3706,(R Z7115 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5005 u76 76) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5990,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2846 127),(R Z6745 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R (R Z4054 u76 76) u84 84),(R (R Z7238 u82 82) u94 94),(R (R Z4054 u76 76) u84 84),(R (R Z4054 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4468,Z7577,(R u65 Z65 65)⟩,⟨(R u26 Z1291 26),(R Z5237 u84 84),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2219,(R Z6172 u82 82),Z2219,Z2219⟩,⟨Z3215,(R (R Z6884 u70 70) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4733 u76 76),(R (R Z7727 u94 94) u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1507 26),Z5653,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u38 Z2366 38),Z6456,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3437,(R Z7011 u70 70),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z4883 u106 106),Z694,Z694⟩,⟨Z1826,Z5824,Z1826,Z1826⟩,⟨(R u113 Z2573 113),Z6624,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3762,Z7135,Z3762,Z3762⟩⟩,⟨⟨Z960,(R Z5035 u76 76),Z960,Z960⟩,⟨(R Z2028 u104 104),Z6024,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),Z6764,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4124 u84 84),(R Z7260 u82 82),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R Z7635 u94 94),(R u65 Z130 65)⟩,⟨(R u26 Z1307 26),(R Z5271 u84 84),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2251,(R Z6211 u82 82),Z2251,Z2251⟩,⟨(R u127 Z3249 127),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4761 u106 106),Z7754,(R u26 Z475 26)⟩,⟨(R Z1628 u24 24),Z5706,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6514 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,(R Z7041 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R Z4908 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1859,(R Z5851 u106 106),Z1859,Z1859⟩,⟨Z2670,Z6688,Z2670,Z2670⟩,⟨Z3866,Z7166,Z3866,Z3866⟩⟩,⟨⟨Z985,(R (R Z5066 u84 84) u106 106),Z985,Z985⟩,⟨(R u40 (R u38 Z2045 38) 40),(R (R Z6059 u70 70) u94 94),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6813,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨Z4186,(R (R Z7287 u82 82) u116 116),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4576,Z7665,(R (R Z191 u76 76) u84 84)⟩,⟨Z1393,(R Z5303 u84 84),Z1393,Z1393⟩,⟨Z2319,Z6246,Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R (R Z6935 u70 70) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4783 u84 84),(R Z7788 u116 116),(R u79 Z556 79)⟩,⟨Z1712,(R Z5737 u106 106),Z1712,Z1712⟩,⟨(R Z2505 u104 104),Z6548,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3616,Z7067,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4934 u76 76) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),(R Z5911 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6721 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z4000,(R (R Z7191 u82 82) u94 94),Z4000,Z4000⟩⟩,⟨⟨(R Z1150 u24 24),Z5142,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2128,(R (R Z6092 u70 70) u116 116),Z2128,Z2128⟩,⟨(R u124 Z3120 124),(R (R Z6836 u94 94) u116 116),(R u124 Z3120 124),(R u124 Z3120 124)⟩,⟨(R Z4240 u84 84),Z7341,(R Z4240 u84 84),(R Z4240 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R (R Z7350 u94 94) u116 116),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),Z5149,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z6100 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3127 63),Z6842,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4624 u106 106),Z7680,(R u65 Z232 65)⟩,⟨Z1399,(R Z5457 u106 106),Z1399,Z1399⟩,⟨Z2330,Z6264,Z2330,Z2330⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6972 u70 70),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z586,(R Z4831 u106 106),Z7813,Z586⟩,⟨(R (R Z1760 u102 102) u106 106),Z5747,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2517 49),(R Z6558 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3632,Z7102,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z760 15),(R Z4981 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5955 u70 70),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2790,(R Z6729 u70 70),Z2790,Z2790⟩,⟨Z4018,(R Z7223 u82 82),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,Z7391,(R u1 Z36 1)⟩,⟨(R u26 Z1236 26),Z5178,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2152,Z6148,Z2152,Z2152⟩,⟨Z3196,Z6870,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z340 79),Z4680,(R (R Z7702 u94 94) u116 116),(R u79 Z340 79)⟩,⟨Z1492,Z5614,Z1492,Z1492⟩,⟨Z2355,Z6420,Z2355,Z2355⟩,⟨Z3357,(R Z6992 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),Z4862,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1813,Z5776,Z1813,Z1813⟩,⟨(R u113 Z2540 113),Z6596,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3722,(R Z7120 u94 94),Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5013 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),Z5998,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,(R Z6751 u82 82),Z2855,Z2855⟩,⟨(R Z4080 u76 76),(R (R Z7246 u82 82) u94 94),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4488 u106 106),(R Z7587 u94 94),(R u1 Z91 1)⟩,⟨(R u26 Z1296 26),(R Z5248 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2236,(R (R Z6190 u82 82) u94 94),Z2236,Z2236⟩,⟨(R Z3226 u94 94),(R Z6891 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R Z7732 u94 94),(R u65 Z437 65)⟩,⟨(R u26 Z1519 26),Z5662,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2384,Z6480,Z2384,Z2384⟩,⟨Z3455,(R Z7026 u70 70),Z3455,Z3455⟩⟩,⟨⟨Z710,Z4889,Z710,Z710⟩,⟨(R u40 Z1831 40),Z5834,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2598 49),Z6660,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3774,Z7146,Z3774,Z3774⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5041 u76 76) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z6032 u70 70),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2956 113),Z6770,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4146,(R (R Z7269 u82 82) u116 116),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z159,Z4544,(R Z7642 u94 94),Z159⟩,⟨Z1364,(R Z5286 u84 84),Z1364,Z1364⟩,⟨(R Z2263 u60 60),(R Z6219 u82 82),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u127 Z3254 127),(R (R Z6912 u70 70) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4767,Z7759,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u88 Z1650 88),Z5714,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6522 u94 94) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3539,(R Z7049 u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4914 u76 76) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5861,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6702 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3879,Z7172,Z3879,Z3879⟩⟩,⟨⟨(R Z1045 u22 22),Z5116,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2050 40),(R Z6068 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3062 127),Z6820,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4206 u84 84),(R Z7292 u82 82),(R Z4206 u84 84),(R Z4206 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,Z7356,(R u65 Z22 65)⟩,⟨Z1181,Z5154,Z1181,Z1181⟩,⟨Z2140,Z6106,Z2140,Z2140⟩,⟨(R u127 Z3152 127),Z6846,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4638,(R Z7685 u116 116),(R u65 Z239 65)⟩,⟨(R u26 Z1406 26),(R Z5481 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2342,Z6288,Z2342,Z2342⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6978 u70 70),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z590,Z4839,Z7839,Z590⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3641,(R Z7107 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),(R Z4992 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1931 38),(R Z5963 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2800 u102 102),Z6735,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z4030,(R (R Z7227 u82 82) u94 94),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4448,Z7422,(R u1 Z40 1)⟩,⟨(R Z1282 u90 90),Z5184,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨Z3200,(R Z6875 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z346 79),Z4696,(R (R Z7709 u94 94) u116 116),(R u79 Z346 79)⟩,⟨(R Z1496 u94 94),(R Z5635 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u38 Z2359 38),(R Z6438 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3395,(R Z6997 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4867,Z671,Z671⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨(R u49 Z2544 49),Z6608,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3733,(R Z7126 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5018 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6011,Z2015,Z2015⟩,⟨(R u88 Z2889 88),(R Z6755 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨(R (R Z4096 u76 76) u106 106),(R Z7251 u82 82),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4510,Z7622,(R u65 Z116 65)⟩,⟨(R u26 Z1300 26),(R (R Z5261 u84 84) u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3233 63),(R Z6896 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4748 u76 76),Z7739,(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5671,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2397 u106 106),(R Z6495 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3463,(R (R Z7031 u70 70) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4894,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 Z1835 40),(R Z5840 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2634 113),Z6672,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3800,Z7158,Z3800,Z3800⟩⟩,⟨⟨Z972,(R Z5047 u76 76),Z972,Z972⟩,⟨(R u40 Z2038 40),(R Z6040 u70 70),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u26 Z2984 26),Z6777,(R u26 Z2984 26),(R u26 Z2984 26)⟩,⟨Z4158,(R Z7279 u82 82),Z4158,Z4158⟩⟩⟩,⟨⟨⟨Z165,(R Z4561 u106 106),Z7647,Z165⟩,⟨Z1371,(R (R Z5293 u84 84) u106 106),Z1371,Z1371⟩,⟨(R u124 Z2274 124),(R Z6226 u82 82),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3258 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z512,(R Z4774 u84 84),(R Z7763 u116 116),Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5727,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2492,(R Z6532 u94 94),Z2492,Z2492⟩,⟨Z3575,Z7055,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4924 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1874 38),Z5870,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),Z6712,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3978,(R Z7178 u82 82),Z3978,Z3978⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5131 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2104,(R Z6080 u70 70),Z2104,Z2104⟩,⟨(R u124 Z3107 124),(R Z6826 u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩,⟨(R Z4224 u84 84),Z7322,(R Z4224 u84 84),(R Z4224 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4346,Z7361,(R u65 Z26 65)⟩,⟨(R u88 Z1216 88),Z5167,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2144,Z6124,Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R Z6853 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4650 u106 106),(R Z7691 u94 94),(R u15 Z308 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5503,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2347,Z6344,Z2347,Z2347⟩,⟨(R u127 Z3300 127),(R (R Z6982 u70 70) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4851,Z7845,(R u15 Z622 15)⟩,⟨Z1789,Z5767,Z1789,Z1789⟩,⟨(R u113 Z2531 113),Z6572,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3697,Z7112,Z3697,Z3697⟩⟩,⟨⟨(R u15 Z768 15),(R Z5001 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5978,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z4040,(R (R Z7235 u82 82) u116 116),Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4458,Z7568,(R u1 Z44 1)⟩,⟨Z1287,Z5191,Z1287,Z1287⟩,⟨Z2212,Z6167,Z2212,Z2212⟩,⟨Z3209,(R Z6881 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R Z374 u24 24),Z4718,(R (R Z7724 u94 94) u116 116),(R Z374 u24 24)⟩,⟨Z1503,Z5643,Z1503,Z1503⟩,⟨(R u38 Z2363 38),(R Z6450 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3433,(R Z7005 u70 70),Z3433,Z3433⟩⟩,⟨⟨Z690,Z4879,Z690,Z690⟩,⟨(R u40 Z1823 40),(R Z5818 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2550 49),(R Z6619 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3758,Z7132,Z3758,Z3758⟩⟩,⟨⟨Z917,(R Z5031 u76 76),Z917,Z917⟩,⟨(R Z2024 u104 104),(R Z6019 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6761 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4108 u76 76),(R Z7255 u82 82),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4524,Z7632,(R u65 Z127 65)⟩,⟨(R u26 Z1304 26),(R Z5267 u84 84),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2246,(R Z6203 u82 82),Z2246,Z2246⟩,⟨(R u63 Z3239 63),(R Z6900 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,Z4757,(R Z7745 u116 116),Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2401,(R Z6504 u94 94),Z2401,Z2401⟩,⟨Z3489,(R Z7036 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z728 15),Z4900,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1846,(R Z5846 u106 106),Z1846,Z1846⟩,⟨Z2666,Z6683,Z2666,Z2666⟩,⟨Z3832,Z7162,Z3832,Z3832⟩⟩,⟨⟨Z979,(R Z5061 u84 84),Z979,Z979⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6054 u70 70),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u63 Z3037 63),Z6783,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4176,(R (R Z7284 u82 82) u116 116),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4570,Z7651,(R (R Z188 u76 76) u84 84)⟩,⟨Z1389,(R Z5299 u84 84),Z1389,Z1389⟩,⟨Z2295,(R Z6232 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4779 u84 84),(R Z7767 u116 116),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2502 u104 104),Z6539,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3613,Z7062,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4931 u76 76) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,Z5895,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6718 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3990,(R (R Z7185 u82 82) u116 116),Z3990,Z3990⟩⟩,⟨⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),Z5137,(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨Z2109,(R Z6088 u70 70),Z2109,Z2109⟩,⟨(R u124 Z3116 124),(R Z6831 u94 94),(R u124 Z3116 124),(R u124 Z3116 124)⟩,⟨(R Z4234 u84 84),Z7333,(R Z4234 u84 84),(R Z4234 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4358,Z7387,(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5173 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2148,Z6135,Z2148,Z2148⟩,⟨Z3175,Z6859,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z328 79),(R Z4660 u106 106),(R Z7695 u94 94),(R u79 Z328 79)⟩,⟨Z1470,Z5598,Z1470,Z1470⟩,⟨Z2351,Z6410,Z2351,Z2351⟩,⟨Z3324,(R (R Z6988 u70 70) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z4856,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1799,(R Z5771 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2535 113),Z6584,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3708,Z7116,Z3708,Z3708⟩⟩,⟨⟨(R u79 Z792 79),(R Z5006 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5991,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2847 127),Z6746,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R (R Z4056 u76 76) u84 84),(R (R Z7240 u82 82) u94 94),(R (R Z4056 u76 76) u84 84),(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R Z7578 u94 94),(R u65 Z70 65)⟩,⟨(R u26 Z1292 26),(R (R Z5240 u84 84) u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2223,(R Z6182 u82 82),Z2223,Z2223⟩,⟨Z3217,(R Z6885 u70 70),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4734 u76 76) u84 84),(R Z7728 u94 94),(R u1 Z414 1)⟩,⟨Z1510,(R Z5656 u106 106),Z1510,Z1510⟩,⟨Z2367,Z6459,Z2367,Z2367⟩,⟨Z3439,(R Z7012 u70 70),Z3439,Z3439⟩⟩,⟨⟨Z695,(R Z4884 u106 106),Z695,Z695⟩,⟨Z1827,Z5827,Z1827,Z1827⟩,⟨(R u113 Z2575 113),Z6627,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3763,Z7136,Z3763,Z3763⟩⟩,⟨⟨Z961,(R (R Z5036 u76 76) u106 106),Z961,Z961⟩,⟨Z2029,Z6027,Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6766,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4130,(R (R Z7262 u82 82) u116 116),Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z139,Z4536,(R Z7637 u94 94),Z139⟩,⟨(R u26 Z1308 26),(R Z5273 u84 84),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2253,(R Z6212 u82 82),Z2253,Z2253⟩,⟨(R u127 Z3250 127),(R (R Z6907 u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4762,Z7755,(R u26 Z478 26)⟩,⟨Z1629,Z5709,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6515 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R (R Z7042 u82 82) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z734 15),(R Z4909 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5853,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2671 u60 60),Z6695,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3868,Z7168,Z3868,Z3868⟩⟩,⟨⟨Z986,(R Z5069 u84 84),Z986,Z986⟩,⟨(R u40 (R u38 Z2046 38) 40),(R (R Z6060 u70 70) u94 94),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6815 u116 116),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨(R Z4194 u84 84),(R Z7288 u82 82),(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4580,Z7673,(R (R Z192 u76 76) u84 84)⟩,⟨Z1394,(R Z5304 u84 84),Z1394,Z1394⟩,⟨Z2326,Z6248,Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R Z6959 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4806 u106 106),(R Z7794 u116 116),(R u79 Z557 79)⟩,⟨(R u38 Z1723 38),Z5738,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2509 49),Z6551,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3617,Z7081,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4936 u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),Z5915,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2775 u22 22),(R Z6722 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z4002,(R Z7215 u82 82),Z4002,Z4002⟩⟩,⟨⟨(R Z1154 u24 24),Z5143,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6095 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z6837 u94 94),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩,⟨(R Z4242 u84 84),(R Z7343 u94 94),(R Z4242 u84 84),(R Z4242 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4320,(R Z7351 u94 94),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),(R Z5150 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2137,(R Z6102 u82 82),Z2137,Z2137⟩,⟨(R u63 Z3128 63),Z6843,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4628,(R Z7682 u116 116),(R u65 Z233 65)⟩,⟨Z1400,(R Z5466 u106 106),Z1400,Z1400⟩,⟨Z2331,Z6272,Z2331,Z2331⟩,⟨(R u127 Z3292 127),(R Z6973 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z587,Z4834,(R Z7815 u116 116),Z587⟩,⟨(R Z1761 u102 102),Z5749,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6559 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,(R Z7104 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4984 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5956 u70 70),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u86 Z2792 86),(R Z6730 u70 70),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨(R Z4022 u106 106),(R (R Z7224 u82 82) u116 116),(R Z4022 u106 106),(R Z4022 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4426,(R Z7392 u116 116),(R u1 Z37 1)⟩,⟨Z1273,Z5179,Z1273,Z1273⟩,⟨Z2153,Z6150,Z2153,Z2153⟩,⟨Z3197,(R Z6871 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z341 79),Z4684,(R Z7703 u94 94),(R u79 Z341 79)⟩,⟨Z1493,(R Z5625 u106 106),Z1493,Z1493⟩,⟨(R u38 Z2356 38),Z6428,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3359,(R Z6993 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),Z4863,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,Z5778,Z1814,Z1814⟩,⟨Z2541,Z6598,Z2541,Z2541⟩,⟨Z3724,(R Z7123 u94 94),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5014 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),Z6000,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,(R Z6752 u82 82),Z2859,Z2859⟩,⟨(R Z4084 u76 76),(R (R Z7247 u82 82) u94 94),(R Z4084 u76 76),(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4498,Z7596,(R u1 Z92 1)⟩,⟨(R u26 Z1297 26),(R Z5254 u84 84),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2237,(R (R Z6192 u82 82) u94 94),Z2237,Z2237⟩,⟨(R Z3227 u94 94),(R Z6892 u70 70),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4744 u76 76) u106 106),Z7736,(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5664,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2390,(R Z6483 u116 116),Z2390,Z2390⟩,⟨Z3456,(R Z7027 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4890,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1832,Z5836,Z1832,Z1832⟩,⟨(R u49 Z2610 49),Z6667,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3793,Z7148,Z3793,Z3793⟩⟩,⟨⟨(R Z966 u84 84),(R Z5042 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2035 40),(R (R Z6034 u70 70) u82 82),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2958 113),Z6774,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4148,(R Z7270 u82 82),Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z160,Z4550,Z7643,Z160⟩,⟨Z1366,(R Z5288 u84 84),Z1366,Z1366⟩,⟨Z2264,(R Z6220 u82 82),Z2264,Z2264⟩,⟨(R u127 Z3255 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4771 u84 84),(R Z7760 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1655 u94 94),Z5716,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R (R Z6523 u94 94) u116 116),Z2454,Z2454⟩,⟨Z3540,(R (R Z7050 u82 82) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z743 79),(R Z4915 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5863,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z6704 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3881,(R Z7175 u82 82),Z3881,Z3881⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5120 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z6071 u70 70),Z2083,Z2083⟩,⟨(R u127 Z3063 127),Z6821,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4208 u84 84),Z7294,(R Z4208 u84 84),(R Z4208 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,Z7358,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5156,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2141,Z6112,Z2141,Z2141⟩,⟨(R u127 Z3153 127),Z6847,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4640,Z7687,(R Z244 u70 70)⟩,⟨(R u26 Z1408 26),(R Z5488 u106 106),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2343,Z6290,Z2343,Z2343⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6979 u70 70) u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z591,(R Z4842 u106 106),(R Z7841 u116 116),Z591⟩,⟨Z1770,Z5763,Z1770,Z1770⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3642,Z7108,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4995 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1932 38),(R Z5964 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z4034,(R Z7228 u82 82),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R (R Z7441 u94 94) u116 116),(R u1 Z41 1)⟩,⟨(R Z1283 u90 90),Z5186,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2162,(R Z6159 u116 116),Z2162,Z2162⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩,⟨⟨Z349,Z4700,(R Z7710 u94 94),Z349⟩,⟨(R Z1497 u94 94),(R Z5637 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2360,Z6442,Z2360,Z2360⟩,⟨Z3397,(R (R Z6998 u70 70) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z679,(R Z4876 u106 106),Z679,Z679⟩,⟨(R u40 Z1819 40),Z5785,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2545 49),Z6611,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3735,(R Z7127 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z6014,Z2016,Z2016⟩,⟨(R u88 Z2900 88),(R Z6756 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨(R Z4098 u76 76),(R Z7252 u82 82),(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4514,Z7626,(R u65 Z117 65)⟩,⟨(R u26 Z1301 26),(R Z5262 u84 84),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2242,(R Z6198 u82 82),Z2242,Z2242⟩,⟨(R u63 Z3235 63),(R Z6897 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4750 u76 76),Z7740,(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5680 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2398 u102 102),(R Z6496 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3464,(R Z7032 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4895,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1836 40),(R Z5842 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2635 113),Z6675,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3813,Z7159,Z3813,Z3813⟩⟩,⟨⟨Z973,(R Z5051 u76 76),Z973,Z973⟩,⟨(R u40 Z2039 40),(R Z6050 u70 70),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u124 Z2992 124),Z6778,(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z4160,(R Z7281 u82 82),Z4160,Z4160⟩⟩⟩,⟨⟨⟨Z167,(R Z4562 u106 106),Z7648,Z167⟩,⟨Z1375,(R (R Z5294 u84 84) u106 106),Z1375,Z1375⟩,⟨(R u124 Z2276 124),(R Z6227 u82 82),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3259 127),(R Z6920 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4776 u84 84),Z7764,(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5728,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2493,Z6534,Z2493,Z2493⟩,⟨Z3578,Z7056,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4926 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R Z5879 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6713 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3980,(R Z7180 u82 82),Z3980,Z3980⟩⟩,⟨⟨(R u86 Z1058 86),Z5132,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2105,(R Z6083 u70 70),Z2105,Z2105⟩,⟨(R u124 Z3109 124),Z6827,(R u124 Z3109 124),(R u124 Z3109 124)⟩,⟨(R (R Z4226 u84 84) u106 106),(R Z7329 u116 116),(R (R Z4226 u84 84) u106 106),(R (R Z4226 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R Z7367 u116 116),(R u65 Z27 65)⟩,⟨(R u88 Z1218 88),Z5168,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,(R Z6128 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3164 127),Z6854,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4652 u106 106),(R Z7692 u94 94),(R u15 Z315 15)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨Z2348,Z6402,Z2348,Z2348⟩,⟨Z3317,(R (R Z6983 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R Z4852 u106 106),(R Z7847 u116 116),(R u15 Z634 15)⟩,⟨Z1796,(R Z5768 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2532 113),Z6579,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3699,Z7113,Z3699,Z3699⟩⟩,⟨⟨(R u79 Z786 79),(R Z5002 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5986 u94 94),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2840 127),Z6743,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z4046,(R Z7236 u82 82),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4460,Z7573,(R u1 Z45 1)⟩,⟨(R u26 Z1289 26),(R (R Z5215 u84 84) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2214,Z6168,Z2214,Z2214⟩,⟨Z3211,(R Z6882 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z385 88),Z4720,(R Z7725 u94 94),(R u88 Z385 88)⟩,⟨Z1504,Z5647,Z1504,Z1504⟩,⟨Z2364,(R Z6452 u94 94),Z2364,Z2364⟩,⟨Z3434,(R (R Z7006 u70 70) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z691,Z4880,Z691,Z691⟩,⟨(R u40 Z1824 40),(R Z5819 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2551 49),(R Z6620 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3759,Z7133,Z3759,Z3759⟩⟩,⟨⟨Z922,(R Z5032 u76 76),Z922,Z922⟩,⟨(R Z2025 u104 104),Z6022,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6762 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z4112 u76 76),(R Z7256 u82 82),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4526 u106 106),(R Z7633 u94 94),(R u65 Z128 65)⟩,⟨(R u26 Z1305 26),(R Z5269 u84 84),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2247,(R Z6204 u82 82),Z2247,Z2247⟩,⟨(R u63 Z3241 63),(R (R Z6901 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4758,Z7746,(R u26 Z471 26)⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6510 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,(R Z7037 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),Z4902,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1848,(R Z5847 u106 106),Z1848,Z1848⟩,⟨(R Z2668 u60 60),Z6684,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3854,Z7163,Z3854,Z3854⟩⟩,⟨⟨Z980,(R Z5062 u84 84),Z980,Z980⟩,⟨(R u40 (R u38 Z2043 38) 40),(R Z6056 u70 70),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6790 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z4178,(R Z7285 u82 82),Z4178,Z4178⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4572,Z7655,(R Z189 u76 76)⟩,⟨Z1390,(R Z5300 u84 84),Z1390,Z1390⟩,⟨Z2300,Z6242,Z2300,Z2300⟩,⟨Z3264,(R Z6930 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),(R Z4780 u84 84),Z7768,(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2503,Z6540,Z2503,Z2503⟩,⟨Z3614,Z7063,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4932 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),Z5903,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R Z6719 u70 70),Z2753,Z2753⟩,⟨Z3992,(R Z7186 u82 82),Z3992,Z3992⟩⟩,⟨⟨Z1129,Z5138,Z1129,Z1129⟩,⟨Z2121,(R (R Z6090 u70 70) u116 116),Z2121,Z2121⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z6834 u94 94),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩,⟨(R Z4236 u84 84),Z7338,(R Z4236 u84 84),(R Z4236 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4360,Z7388,(R u65 Z32 65)⟩,⟨(R u88 Z1228 88),(R Z5174 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2149,Z6139,Z2149,Z2149⟩,⟨Z3177,(R Z6860 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z331 79),(R Z4664 u106 106),(R Z7696 u94 94),(R u79 Z331 79)⟩,⟨Z1471,(R Z5601 u106 106),Z1471,Z1471⟩,⟨Z2352,Z6412,Z2352,Z2352⟩,⟨Z3328,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),Z4858,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1808,(R Z5773 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2536 113),Z6587,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3715,Z7117,Z3715,Z3715⟩⟩,⟨⟨(R u79 Z793 79),(R Z5008 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5994,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u127 Z2849 127),Z6747,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R Z4062 u76 76),(R (R Z7243 u82 82) u94 94),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4476,(R Z7583 u94 94),(R (R Z87 u70 70) u82 82)⟩,⟨(R u26 Z1293 26),(R Z5243 u84 84),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2224,(R Z6184 u82 82),Z2224,Z2224⟩,⟨Z3220,(R Z6888 u70 70),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z415 1),(R Z4738 u76 76),(R Z7729 u94 94),(R u1 Z415 1)⟩,⟨(R u26 Z1512 26),Z5657,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u38 Z2368 38),Z6460,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3451,(R (R Z7013 u70 70) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4885 u106 106),Z696,Z696⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R (R Z2593 u82 82) u116 116),Z6628,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3764,Z7139,Z3764,Z3764⟩⟩,⟨⟨Z962,(R (R Z5037 u76 76) u106 106),Z962,Z962⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6028,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2952 113),Z6767,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4138,(R Z7263 u82 82),Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z141,Z4538,(R Z7639 u94 94),Z141⟩,⟨(R u26 Z1309 26),(R Z5274 u84 84),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2255,(R Z6214 u82 82),Z2255,Z2255⟩,⟨(R u127 Z3251 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z481,Z4763,(R Z7756 u116 116),Z481⟩,⟨(R Z1630 u24 24),(R Z5710 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6516 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3506,(R Z7043 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z735 15),(R Z4910 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1866 u104 104),Z5854,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2673 u60 60),Z6696,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3874,Z7169,Z3874,Z3874⟩⟩,⟨⟨Z990,(R Z5070 u84 84),Z990,Z990⟩,⟨(R u40 Z2047 40),(R Z6063 u70 70),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z4196 u84 84),(R Z7289 u82 82),(R Z4196 u84 84),(R Z4196 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4586,Z7674,(R (R Z193 u76 76) u84 84)⟩,⟨(R u26 Z1395 26),(R Z5307 u84 84),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2327,(R Z6252 u94 94),Z2327,Z2327⟩,⟨(R u63 Z3272 63),(R (R Z6960 u70 70) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4809,(R Z7795 u116 116),(R Z562 u76 76)⟩,⟨Z1736,Z5739,Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z6552,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3618,(R Z7096 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4959 u76 76) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z5918,Z1923,Z1923⟩,⟨Z2781,(R Z6723 u70 70),Z2781,Z2781⟩,⟨Z4006,(R (R Z7216 u82 82) u94 94),Z4006,Z4006⟩⟩,⟨⟨(R u88 Z1156 88),Z5144,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),(R Z6096 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6838 u94 94),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩,⟨(R Z4244 u84 84),(R Z7345 u94 94),(R Z4244 u84 84),(R Z4244 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27910 ok27910)
