import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 6567806593440074252326) (lf 57349)) (node (lf 127005875298439) (lf 13691486236) (lf 127005875298439) (lf 127005875298439)) (node (lf 14497161414) (lf 105012756545548) (lf 14497161414) (lf 14497161414)) (node (lf 139104127590605) (lf 972868784883023880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624500363) (lf 105564055535640) (lf 972875381953134642) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 138550545711156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 122610311200804) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986798647) (lf 990910671452045320) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 7379508356586416799760) (lf 990899677141106756) (lf 12013756563)) (node (lf 1515577) (lf 9298239982621621616704) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 105015709335608) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 909808493555646484) (lf 2105595) (lf 2105595))) (node (node (lf 6241361941) (lf 1135007169977434136) (lf 6241361941) (lf 6241361941)) (node (lf 11953940565910847266882) (lf 76972189384712) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8929278100447367282850) (lf 1099000918718709842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 990883183660941348) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3244381) (lf 828753596270444582) (lf 1204363)) (node (lf 1333096278577676296) (lf 100067235512366) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 129206375243915) (lf 1004410478975811604) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943791) (lf 891810587452260360) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787525) (lf 112162401181750) (lf 9002893914660080746552) (lf 112709673787525)) (node (lf 1482805) (lf 12214501430) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 1004418176765280294) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443449529) (lf 747674506507878412) (lf 16443449529) (lf 16443449529))) (node (node (lf 810733704834072708) (lf 8043681215233716191248) (lf 111057654382666) (lf 810733704834072708)) (node (lf 3959840811) (lf 138551887888456) (lf 3959840811) (lf 3959840811)) (node (lf 9224371956933029675162) (lf 107764958167108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067521) (lf 6567806583544469602324) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 1671192) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 107764957872136) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 134153237332072) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 97863514603556) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 972868785957175334) (lf 10000375941)) (node (lf 1400973) (lf 9297978767246163886132) (lf 1400973) (lf 1400973)) (node (lf 130306960629957) (lf 1062972117538930708) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 1098979471933243400) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 13423370312) (lf 945857083797553208) (lf 9731956875)) (node (lf 64325255864341) (lf 9298059835337991585850) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1004423674591936554) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315739) (lf 8117315066942334484492) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 9298122862643030704144) (lf 129749620686928) (lf 14429905047)) (node (lf 8389091357) (lf 1135039061183922288) (lf 8389091357) (lf 8389091357)) (node (lf 138553297944780) (lf 1062958370959122502) (lf 138553297944780) (lf 138553297944780)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 7084360458003596869660) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093634) (lf 122610042732552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 747678904554258440) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 107759119400996) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1677860873) (lf 3219847) (lf 909820590197129258) (lf 1677860873)) (node (lf 131403384971431) (lf 900818887158333492) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 122608834625572) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798484) (lf 111056043720712) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389081661512728584) (lf 810727101253746704) (lf 909834882237677636) (lf 10035389081661512728584)) (node (lf 93694038668630720082395158) (lf 109964048269376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1004421476105519154) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 972854491232206860) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107127819) (lf 1134992876326060056) (lf 6107127819) (lf 6107127819)) (node (lf 1564847) (lf 1135026961187029076) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 122610042732624) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 9002956945263654748180) (lf 3375385) (lf 3375385))) (node (node (lf 303139) (lf 837755298235498524) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 122604942032908) (lf 48933703852101) (lf 48933703852101)) (node (lf 1639371844329750628) (lf 107756703219720) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359055) (lf 6979977252) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 548869) (lf 3473751) (lf 8117333095634495160358) (lf 548869)) (node (lf 1035927981061849222) (lf 8855364982673246896156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033081278475) (lf 1099000914021089292) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368016167116) (lf 1098969576328445960) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887580933094851559428) (lf 810743601377476654) (lf 1098976173398556722) (lf 9887580933094851559428)) (node (lf 133602945179827) (lf 102266795671606) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222141603906) (lf 129755190755364) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023639) (lf 120953259130888) (lf 2023639) (lf 2023639))) (node (node (lf 1220629) (lf 100065222246416) (lf 9003074065242245660740) (lf 1220629)) (node (lf 35737953558553) (lf 1135019269706186824) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1099000916973879352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 990873288056274964) (lf 2105535) (lf 2105535))) (node (node (lf 121506572230805) (lf 1135009369000722456) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 122605478772744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 118754235899992) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 882798990016725028) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7748515307749944885286) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 109962840309806) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314768011) (lf 1004413777510744084) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 990889780730806280) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 112163072270400) (lf 7748542339243313807416) (lf 10537246853)) (node (lf 64325255864371) (lf 138550679928886) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 91266445205542) (lf 48933972369429) (lf 48933972369429)) (node (lf 135256306548920) (lf 909804095509135372) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 810733704834072708) (lf 112159850397712) (lf 1062960569982451786) (lf 810733704834072708)) (node (lf 138001260109979) (lf 117661435084884) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605909) (lf 1062957271447494724) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 801722102901522452) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 131948912214040) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 108858027065352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 666609712007053320) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 101160438923300) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1062940778773151782) (lf 1105927)) (node (lf 15839084684) (lf 837768492375031860) (lf 15839084684) (lf 15839084684)) (node (lf 1062970472097464516) (lf 122606686879780) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16846332147) (lf 945863679390810120) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 13825761358) (lf 8707836081472738623544) (lf 11745222795)) (node (lf 64324987297813) (lf 1135019268766662714) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1062942977796333610) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846119099) (lf 8707664920497642422284) (lf 16846119099) (lf 16846119099))) (node (node (lf 48929945329673) (lf 138548129792016) (lf 9002984000946279481426) (lf 48929945329673)) (node (lf 8389042205) (lf 1080977167783460942) (lf 8389042205) (lf 8389042205)) (node (lf 1135028616763637916) (lf 1004418179181199434) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260685) (lf 9002902902068126203924) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627507527822) (lf 8043591149838238384156) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 6980100104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 882786895388639240) (lf 15906726059) (lf 15906726059)) (node (lf 3162439) (lf 972886377069330468) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3359103) (lf 93465468338218) (lf 1138699)) (node (lf 1974447) (lf 9298059832039456702516) (lf 1974447) (lf 1974447)) (node (lf 999912930287337614) (lf 5369225252) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676543674628493180980) (lf 1098989367538040840) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 87970662170764) (lf 9663873040) (lf 945863679390908484) (lf 87970662170764)) (node (lf 101717107957927) (lf 1080976073640771648) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 122607492726834) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 9002956940865608237068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 819754091852234776) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 119861129461846) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 14966128720) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 990873288862040084) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 7379562406379015110684) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 1004403881369075724) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091627) (lf 115454224138248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 990907372917112868) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7231925408891845099558) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 117658213859356) (lf 7046750245) (lf 7046750245)) (node (lf 12175328513094792527882) (lf 1004393986301149204) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 909820588183601160) (lf 7449960527) (lf 7449960527))) (node (node (lf 1206980094371930116) (lf 112161864310830) (lf 9003001997752602951730) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 864791189650931766) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 134148203995172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 1099008059235991560) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074117) (lf 918836588229115920) (lf 972886378143219782) (lf 46730922074117)) (node (lf 3825639449) (lf 963880277192114248) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139083) (lf 1004413780731969604) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 6567788569145960087572) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682637) (lf 12885426200) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 105014500835336) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 120953259155548) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 972870983906312228) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 8707745999584586399782) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 117659421818926) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634058123378647646346) (lf 972858889748545556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577312605488510992464) (lf 891813885987192840) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7526974222789667537028) (lf 12886237248) (lf 945857082321141816) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 7896071256936496496698) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158341) (lf 1099000915765919782) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 76972793561100) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 927820693713305616) (lf 1098993765584617552) (lf 5838675991)) (node (lf 1126004372998078618) (lf 138552156323924) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567320846287716436) (lf 1004418178912763974) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3162371) (lf 9002812830075578630164) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1135026961187029016) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 122609103093768) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 882782497342062600) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1062950674377408548) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 828755795293700138) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 918839889179967540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854107422429315212) (lf 122607492284452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1062957271447273480) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 1597524) (lf 1062950674377801784) (lf 13892968591)) (node (lf 134702591025301) (lf 1135009369000935482) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254355) (lf 882810542271004722) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329366109) (lf 7969822179145682452492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054144109948558278664) (lf 837755296490422296) (lf 1098993765584797778) (lf 84628054144109948558278664)) (node (lf 1423205655862738972) (lf 8855419053356566134862) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 778327) (lf 1004423676739420234) (lf 778327) (lf 778327)) (node (lf 3440913) (lf 972858889278717972) (lf 3440913) (lf 3440913))) (node (node (lf 2214797329) (lf 6863008536317934354460) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 129757338238984) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 990873288056143880) (lf 16846250155) (lf 16846250155)) (node (lf 3293511) (lf 945866977925742628) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 8117540263416377835562) (lf 9597722763)) (node (lf 131954281660560) (lf 1135019268364009524) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843434569) (lf 115461539381284) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664576181) (lf 6979977224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570207763) (lf 7379400270195359711248) (lf 1098986069003206724) (lf 5570207763)) (node (lf 135802102669479) (lf 981890277923520576) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 882806688410271800) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703836) (lf 1062926485121990668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12550627467) (lf 112162266054680) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 990907373118521426) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 765703198936973348) (lf 3522847) (lf 3522847))) (node (node (lf 6778429477) (lf 8855301932278463594524) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874249) (lf 1004413776973873164) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484331) (lf 129749620129800) (lf 16980484331) (lf 16980484331)) (node (lf 3293521) (lf 990910671452045348) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 801732000116785190) (lf 1335429)) (node (lf 3825508361) (lf 9298239962830412316700) (lf 3825508361) (lf 3825508361)) (node (lf 129206509478091) (lf 1004400583371014164) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 93465468026888) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246859) (lf 12080930868) (lf 7748515317645549535288) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 109963377180726) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970954113218) (lf 1004403883113906214) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896633) (lf 666609716033650700) (lf 16577896633) (lf 16577896633))) (node (node (lf 83418980840614172431630340) (lf 105562780467216) (lf 1098987168515031110) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 117661166649416) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 972885278027612228) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 7969741118750436147220) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489084564) (lf 13422362648) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 105015306240008) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 1099000919389798492) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 882803388063301668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 91266445082662) (lf 4630618117)) (node (lf 12550758539) (lf 7084369478396991160372) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 81370840555540) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 972878680487821320) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154239499) (lf 963880282359513160) (lf 1062950674377605176) (lf 3154239499)) (node (lf 3825639445) (lf 918844287629197370) (lf 3825639445) (lf 3825639445)) (node (lf 64327672078421) (lf 1004410480452206634) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599027) (lf 6567788564747913576460) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 8855364976076177129488) (lf 1098997064119550032) (lf 12282159251)) (node (lf 4362559517) (lf 14631403610) (lf 4362559517) (lf 4362559517)) (node (lf 139103053766861) (lf 108864469794886) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 9002839851673342902292) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 783712102706954268) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 115455096930312) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040712) (lf 990868890009567240) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522881) (lf 107757508788260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 882798990822244394) (lf 13356032135)) (node (lf 16040452267) (lf 8855301945472603127860) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465358) (lf 107758515421220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 990900775847247880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 14631329882) (lf 8117459212916736180292) (lf 18143082815497)) (node (lf 134152566751380) (lf 138550948364346) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 122607492530226) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658419804) (lf 882782499758440460) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107194376) (lf 927827290380009496) (lf 9003074078436385194076) (lf 84628054252200188107194376)) (node (lf 516143) (lf 981902372551442516) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 1062960569982378058) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 1098959680724140052) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 9297978754052024352796) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 666609717040283660) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930667) (lf 91262015537160) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195211) (lf 1098989367538040868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11476787339) (lf 864780748316999696) (lf 9002839868166017318962) (lf 11476787339)) (node (lf 63225878454323) (lf 1135006070466052148) (lf 63225878454323) (lf 63225878454323)) (node (lf 1513271052884099144) (lf 118753631862820) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 139104664461493) (lf 990907372917112840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 85771570872336) (lf 9002956971651933814852) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 117660629778496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937160) (lf 122607895183416) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1007735) (lf 801722100888141844) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 864791188308672536) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 107764958093380) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 122609640210514) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 909818389160312868) (lf 3309861) (lf 3309861))) (node (node (lf 6912598055) (lf 900805693018800156) (lf 6912598055) (lf 6912598055)) (node (lf 118760746303684) (lf 972854491702034444) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177957) (lf 828753594659684360) (lf 16175177957) (lf 16175177957)) (node (lf 3277139) (lf 1098999263142838308) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 7231889380094826070054) (lf 90117)) (node (lf 819750800901554310) (lf 1080976071224852508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14497161412) (lf 76972794044428) (lf 14497161412) (lf 14497161412)) (node (lf 16980484325) (lf 990883183660941320) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 990889780731052082) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 7084387493895012302902) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 50033483997203) (lf 12818645028) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986667575) (lf 118754235842568) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 810727103401459728) (lf 9003002007648207601732) (lf 14161240211)) (node (lf 3825655861) (lf 112163608494152) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 101162049855544) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 81369229459476) (lf 2105591) (lf 2105591))) (node (node (lf 6241361933) (lf 864793387331960856) (lf 6241361933) (lf 6241361933)) (node (lf 11953868501719538221060) (lf 122604941836296) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1876069) (lf 990910671653404760) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 91266444738596) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3277149) (lf 8117396146029278461990) (lf 1335435)) (node (lf 1333122668064718856) (lf 102266258800686) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 129207314800843) (lf 891794096455729172) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 909824986230177800) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279629) (lf 1080963977066709046) (lf 891813886658396216) (lf 10537279629)) (node (lf 3825639475) (lf 117659958689846) (lf 3825639475) (lf 3825639475)) (node (lf 51133264076883) (lf 1004421475300212774) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248755897) (lf 801717702841630732) (lf 17248755897) (lf 17248755897))) (node (node (lf 85771907383428) (lf 109960827043856) (lf 1062960569982255178) (lf 85771907383428)) (node (lf 3959775259) (lf 113263388557390) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956933029609626) (lf 107759119622212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 765693307493105684) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 138552156323864) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 107758515421192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 134148204068959) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 1062947375842476068) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 990883184466690086) (lf 13221601413)) (node (lf 1941675) (lf 7084387492795500675124) (lf 1941675) (lf 1941675)) (node (lf 121509793800333) (lf 1098983322371915796) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 891820483057057800) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 13690896419) (lf 9002956965054864048184) (lf 9731956871)) (node (lf 3557072917) (lf 112162668970042) (lf 3557072917) (lf 3557072917)) (node (lf 64327672045637) (lf 105014769811498) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315707) (lf 747674510937079820) (lf 16846315707) (lf 16846315707))) (node (node (lf 963870385950048390) (lf 119856431841296) (lf 134148204068944) (lf 963870385950048390)) (node (lf 4362510365) (lf 963883575726997582) (lf 4362510365) (lf 4362510365)) (node (lf 121510666272924) (lf 1099000917913403462) (lf 121510666272924) (lf 121510666272924)) (node (lf 3326211) (lf 882786897804951572) (lf 3326211) (lf 3326211))) (node (node (lf 1826967) (lf 7379508363183486566428) (lf 1826967) (lf 1826967)) (node (lf 7896134315035445444742) (lf 120952655151112) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 765693303332175880) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 1062957271447273508) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 945849385739747370) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 7896107282434980642868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717199) (lf 111063492804644) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798452) (lf 945866977925742600) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389081661512712200) (lf 112159849906192) (lf 7969903274725300846660) (lf 10035389081661512712200)) (node (lf 93696104730989123407855654) (lf 9298059838636526469184) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1004423675128807474) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719069) (lf 990868890010124300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107389979) (lf 810743593928343576) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 16107044948) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 122610311200848) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 8117540251321749930004) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 102265050841116) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1004393985764278284) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639378441600868458) (lf 108856349065224) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457359) (lf 129749620490276) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 90119) (lf 3490135) (lf 765703203097755686) (lf 90119)) (node (lf 8486322024707295297670) (lf 10469670940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607051) (lf 105013292859412) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 828755793682972680) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 819750800632234030) (lf 9002956961756329164850) (lf 1206973497100812292)) (node (lf 102816485367955) (lf 9297996782744185028662) (lf 102816485367955) (lf 102816485367955)) (node (lf 102157552558725185994768402) (lf 129749620613156) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023607) (lf 1098999263142838280) (lf 2023607) (lf 2023607))) (node (node (lf 46730922074131) (lf 9297978747454954586128) (lf 909835983359918150) (lf 46730922074131)) (node (lf 3825655833) (lf 927851480038883400) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 891820484734795844) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 81370840072212) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 900825483422728216) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 12818087944) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 122610042863704) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 909820588183601188) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1089541) (lf 3162467) (lf 7969876236634862157862) (lf 1089541)) (node (lf 10994520702000933650442) (lf 13691633710) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634058124478226456770) (lf 122605479264276) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 97863514603528) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 963875884313002048) (lf 7969903268128231079992) (lf 112710479093893)) (node (lf 3557187621) (lf 7379562422871689527354) (lf 3557187621) (lf 3557187621)) (node (lf 51132995625029) (lf 122606687420454) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753998905528) (lf 76971182948364) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 98966516703364) (lf 963882480107700240) (lf 972892974139195472) (lf 98966516703364)) (node (lf 138001260044443) (lf 119860458373204) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 1099000917779185732) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105585) (lf 7748434233061047418900) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614215221262) (lf 138546787287064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 122608834625544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 76968229961736) (lf 16040911015) (lf 16040911015)) (node (lf 3309885) (lf 972878680487821348) (lf 3309885) (lf 3309885)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1098969576328986662) (lf 2617319431)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 105014769303588) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 972885277557686280) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 13826023502) (lf 9002983986652628320312) (lf 13892706443)) (node (lf 101716973740181) (lf 113262180548666) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 1098983323848310826) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298289549712696230074) (lf 7231952416195958210572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 48932092846101) (lf 783712100156669976) (lf 990907373722501202) (lf 48932092846101)) (node (lf 1423172670513905692) (lf 117661569302606) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 138553297830044) (lf 972888576562495562) (lf 138553297830044) (lf 138553297830044)) (node (lf 3293453) (lf 909808493958610964) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 98966515908636) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 14966128648) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 81369229328392) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 108858631045156) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 3383707) (lf 1062942977796210730) (lf 2885787659)) (node (lf 1581201) (lf 112162266316852) (lf 1581201) (lf 1581201)) (node (lf 1071978770998050958) (lf 12818448420) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101521842143284) (lf 115454224498696) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1204243) (lf 6641530507245635469328) (lf 972885277557784644) (lf 1204243)) (node (lf 101717107957911) (lf 1135019269169315904) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1098983324385181746) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 8117540246923703418892) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698127515) (lf 837768490630152216) (lf 14698127515) (lf 14698127515)) (node (lf 17248559265) (lf 131955757547606) (lf 17248559265) (lf 17248559265)) (node (lf 1990885) (lf 134155384815696) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 9003001981259928535060) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 918839887569354780) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 882782499154460684) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873101) (lf 118753161674760) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211601) (lf 115455700910116) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3293529) (lf 7453286337776762372134) (lf 1106053)) (node (lf 3825524745) (lf 119857237147676) (lf 3825524745) (lf 3825524745)) (node (lf 12175328519691862294538) (lf 860280997248581652) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449960495) (lf 93463857414152) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720907) (lf 1135002774548742190) (lf 1098976173398753330) (lf 86321394720907)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361377491) (lf 134155384815652) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 666609713080860684) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 102264245534736) (lf 990900776652734534) (lf 46732801155093)) (node (lf 4362543129) (lf 13422461000) (lf 4362543129) (lf 4362543129)) (node (lf 121510733373595) (lf 122608700489796) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 7231871355800711905300) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 1135012667535654936) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 122606686879752) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 122610311299164) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 93465468026916) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 12550791339) (lf 131953073193006) (lf 12550791339) (lf 12550791339)) (node (lf 8634058124478159274122) (lf 990873288258060308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 909828284765110280) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973579) (lf 1080969474624847936) (lf 972878680488017976) (lf 1140973579)) (node (lf 64324987412517) (lf 105565599039546) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 860288695306485802) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1062926485121433612) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175955) (lf 7896134284241535614992) (lf 990910671452045392) (lf 3691175955)) (node (lf 1126004372998013082) (lf 981902380201885782) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1567303803656110108) (lf 972886377539240006) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3187075) (lf 828743700665794580) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 16107044888) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 12818448392) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720617126) (lf 76971182751752) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440961) (lf 1098979471933243428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 7969822195638356869162) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 864790090139303988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097415308) (lf 105015708942372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846315731) (lf 1098986069003108360) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 14362632278) (lf 1098979471933636664) (lf 7600842263877932630150)) (node (lf 101167217918100) (lf 117660227125306) (lf 101167217918100) (lf 101167217918100)) (node (lf 103366625961301253300994070) (lf 882803389875388466) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566573) (lf 828739304229896204) (lf 8389566573) (lf 8389566573))) (node (node (lf 84628054252200188107210772) (lf 864776894657298456) (lf 9003002018643323879512) (lf 84628054252200188107210772)) (node (lf 1423205656265392156) (lf 9298140911126400680014) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 778319) (lf 111063493050442) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 990873288056635412) (lf 3457297) (lf 3457297))) (node (node (lf 4362346521) (lf 7084369465202851627036) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 134153237331976) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 81370839941128) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 972888576092618788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403029131) (lf 783715955024183312) (lf 1098971775352242218) (lf 10403029131)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 115455096930340) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549861) (lf 129749620490248) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 702640712344371216) (lf 7969939303522319876164) (lf 5570453523)) (node (lf 100617327796375) (lf 12885590080) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 891813887665029176) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153060609204256988) (lf 1098955282677825548) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698111115) (lf 12080021528) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 138554572243056) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 801731996492808228) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 9298023790048298139676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745161) (lf 122604942393356) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 134148203511816) (lf 15906726093) (lf 15906726093)) (node (lf 3162451) (lf 118754235842596) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 8707664934791293583398) (lf 1138823)) (node (lf 7046897701) (lf 6862999539014284247086) (lf 7046897701) (lf 7046897701)) (node (lf 113813212455051) (lf 828743701672427540) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 1098971775351734280) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093899) (lf 12080144436) (lf 7969876246530466807864) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 13691699254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 981902380672499858) (lf 1004410480183771174) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577667257) (lf 7748299120674179547148) (lf 16577667257) (lf 16577667257))) (node (node (lf 83418980840616371454885892) (lf 9298023783451228373008) (lf 945866977925791818) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 119860189937736) (lf 12953526453) (lf 12953526453)) (node (lf 138003407855771) (lf 1004421477313478724) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958079) (lf 747678908983590932) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084556) (lf 1135017065582231576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026932878448541828) (lf 122607492284424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 129755190755432) (lf 15906676933) (lf 15906676933)) (node (lf 3326259) (lf 97861903990820) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 945847188192903206) (lf 2483200005)) (node (lf 15772115115) (lf 7379517383576880857140) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629963) (lf 122605479460884) (lf 130306960629963) (lf 130306960629963)) (node (lf 17248952557) (lf 990893079265738760) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301723147) (lf 963880284506996808) (lf 1098979471933440056) (lf 5301723147)) (node (lf 7852204085) (lf 900822185693216826) (lf 7852204085) (lf 7852204085)) (node (lf 51133264076821) (lf 891817740988891178) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599019) (lf 7231871351402665394188) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 9664364560) (lf 120953259130960) (lf 14429642899)) (node (lf 8389140539) (lf 1080983771027472474) (lf 8389140539) (lf 8389140539)) (node (lf 121510733389981) (lf 108858631249990) (lf 121510733389981) (lf 121510733389981)) (node (lf 3252619) (lf 882786896194338836) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 122609640030216) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 76972793364488) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 945863679390810148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 7969876238833885413418) (lf 891803995751956615)) (node (lf 11745419407) (lf 9298023803242437673012) (lf 11745419407) (lf 11745419407)) (node (lf 100949364644900102929432590) (lf 122608700391460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 108858631045128) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 16107462768) (lf 891820485338775620) (lf 44531361882121)) (node (lf 134152768102548) (lf 9298239979323086733370) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311441748119) (lf 1004418177570586674) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245805) (lf 9002893890470824935436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 85767544340504) (lf 1099008059235991656) (lf 1269787)) (node (lf 1581247) (lf 14362001492) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1062972121162809418) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 7969939277134040809492) (lf 3277077) (lf 3277077))) (node (node (lf 12953329809) (lf 7084387479601361141788) (lf 12953329809) (lf 12953329809)) (node (lf 57730333745223) (lf 1004384090159480844) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930661) (lf 93461307228168) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244363) (lf 115454224498724) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 882803388868755506) (lf 13624270987)) (node (lf 63225610002451) (lf 117659824472116) (lf 63225610002451) (lf 63225610002451)) (node (lf 1513254010252492816) (lf 122610042732580) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1135041812513980596) (lf 115455700910088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 9297861653864642740240) (lf 8117540277710028996676) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 119859653066816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549287205720621080) (lf 945860937456959544) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1007711) (lf 828743699055018004) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 900819985864507416) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 14966128703) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1062964968028889170) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 91264834125860) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 1004421473555382284) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091597) (lf 882796790993436680) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293523) (lf 129749620686884) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 7453250308979743342630) (lf 155653)) (node (lf 1035927981531652258) (lf 1135019266753396764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 122604942589964) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 91266444738568) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 819744752848519196) (lf 97863514849330) (lf 1155085)) (node (lf 102816619602099) (lf 7379535399074901999670) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026216531) (lf 6980100132) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023667) (lf 1062968266563715080) (lf 2023667) (lf 2023667))) (node (node (lf 14161436819) (lf 98965710602256) (lf 1062957271447568452) (lf 14161436819)) (node (lf 31339772813337) (lf 13691846728) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961290) (lf 122607895380024) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105583) (lf 945837291111481364) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 900822184887795736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 105013292728328) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 1004423677678944344) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 1062940778772611108) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3293533) (lf 828753597881057318) (lf 1597579)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 120410416439435) (lf 1004411578487455764) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 97861903990792) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 112162669617210) (lf 891813888269008952) (lf 112710479126669)) (node (lf 31339638579237) (lf 119858981978166) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 1004423674323501094) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753999134936) (lf 828739301008506892) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 98966516703378) (lf 9298059812248247402512) (lf 8707854105766852788298) (lf 98966516703378)) (node (lf 102816351084699) (lf 13826097230) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 122608700686404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 9002776801278559600660) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 13825064984) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 122608700391432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 134155384815720) (lf 7047274535) (lf 7047274535)) (node (lf 3178813) (lf 1098976173398310948) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8707854085975643488294) (lf 13221666949)) (node (lf 15906201741) (lf 7379535397975390371892) (lf 15906201741) (lf 15906201741)) (node (lf 130305886822541) (lf 1099000914557960212) (lf 130305886822541) (lf 130305886822541)) (node (lf 7718199347) (lf 909834881834975240) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 1671331) (lf 8117540271112959230008) (lf 11745239183)) (node (lf 7852171301) (lf 13691732026) (lf 7852171301) (lf 7852171301)) (node (lf 51132995510293) (lf 93465468461098) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 48930482233365) (lf 9298140877041540218896) (lf 1099008059235991632) (lf 48930482233365)) (node (lf 8389140533) (lf 981897974504915022) (lf 8389140533) (lf 8389140533)) (node (lf 138553297944732) (lf 122609103142986) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178765) (lf 9002893894868871446548) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 918833290499489820) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 122610311200776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 801722100888010760) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 1098986069003108388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899086345) (lf 3416479) (lf 972870983906623530) (lf 4899086345)) (node (lf 1581231) (lf 109963242962996) (lf 1581231) (lf 1581231)) (node (lf 131405532684431) (lf 111057050353700) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781667380) (lf 990902974870536200) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9731956877) (lf 79170474541072) (lf 909834883848290372) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 112163071623232) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 105015306682418) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653533) (lf 76972793921548) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361555) (lf 11677319192) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 16912449620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 12818645072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 972858890352525332) (lf 3473689) (lf 3473689))) (node (node (lf 352291) (lf 8855274910680699322396) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 765688908842614796) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399517284) (lf 111055640756232) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3490127) (lf 134148203872292) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3178841) (lf 8707628905994274553894) (lf 155655)) (node (lf 3825524773) (lf 1080949679992766492) (lf 3825524773) (lf 3825524773)) (node (lf 12175328519692063694914) (lf 81370236092436) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211023) (lf 882798990016725000) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206980094371930122) (lf 837765199141748782) (lf 8117540267814424346674) (lf 1206980094371930122)) (node (lf 133603213615283) (lf 7379562420672666271798) (lf 133603213615283) (lf 133603213615283)) (node (lf 102158438002440724053245970) (lf 129757338239012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 129749620686856) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 7084387473004291375120) (lf 972886377069412422) (lf 29139004497941)) (node (lf 4362543157) (lf 7896134315027861192776) (lf 4362543157) (lf 4362543157)) (node (lf 138003542139091) (lf 1004411581708681284) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 1062930883167944724) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 112163071459352) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342661) (lf 6375637000) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1062968266563772504) (lf 7852630117) (lf 7852630117)) (node (lf 3440943) (lf 93463857414180) (lf 3440943) (lf 3440943)))) (node (node (node (lf 872488965) (lf 3195235) (lf 8117450189224807006246) (lf 872488965)) (node (lf 10994736881380318601250) (lf 113261375242286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8043708269824413548682) (lf 945837291984273428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722695761) (lf 1098976173398310920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 963877535526600768) (lf 8117477220718175928376) (lf 13758472325)) (node (lf 3557187605) (lf 918839889582620730) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045651) (lf 1062940778773078054) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753864687800) (lf 945832893064970252) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1237015) (lf 981896878617214992) (lf 990907372917112912) (lf 1237015)) (node (lf 855786745484361882) (lf 1671252) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718605853) (lf 909835982755938374) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105537) (lf 7969795161945964691476) (lf 2105537) (lf 2105537))) (node (node (lf 1319067) (lf 14362001432) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 111063492804616) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 747674506507681800) (lf 16577781959) (lf 16577781959)) (node (lf 3326269) (lf 990893079265738788) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 7231952432688632627242) (lf 4764803079)) (node (lf 11142112669538808283150) (lf 9297996781644673400884) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1062962225558880396) (lf 122606955348004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 990899676335603720) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 688163) (lf 990893080071340088) (lf 11745222791)) (node (lf 134702591025331) (lf 8855364999165921312826) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 860288695843356722) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7453313345080875483148) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846089) (lf 810733698323546136) (lf 9003002015344788996178) (lf 48932092846089)) (node (lf 1423205656265441332) (lf 8855401038958056620110) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 1826911) (lf 1004421477716131914) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 9002920916466635718676) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 8855247889082935050268) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 129755190755336) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 945837291111350280) (lf 16040943787) (lf 16040943787)) (node (lf 3227975) (lf 1062958370958917668) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 1098971775352045610) (lf 5033271307)) (node (lf 1974465) (lf 13691682868) (lf 1974465) (lf 1974465)) (node (lf 1071978770998018190) (lf 6375997476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549875) (lf 118753162035208) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 6862891436130552741904) (lf 990899676335702084) (lf 1543675923)) (node (lf 135802102669491) (lf 113262583201856) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1099000916571226162) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 972854492306014220) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 864790088797028376) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119008) (lf 138552827412566) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876131) (lf 972892974609006674) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1062930883168501780) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 864776895999770652) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 891789698409218060) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177963) (lf 120952453365768) (lf 16175177963) (lf 16175177963)) (node (lf 3244369) (lf 1062964968028782628) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7748434242956652068902) (lf 1138821)) (node (lf 7046897703) (lf 131951865233436) (lf 7046897703) (lf 7046897703)) (node (lf 99740291233317385788735498) (lf 1004396185324437524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 945849385739436040) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 819754099167117364) (lf 7305793459875714990136) (lf 9731940491)) (node (lf 133603213598867) (lf 9298023804341949300790) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 801731999512805414) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 6124985642184786214924) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 9297996761853464100880) (lf 8707854103567829532742) (lf 46732801187861)) (node (lf 106115288719541) (lf 1080973869248577608) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003542139035) (lf 945863680263340100) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023647) (lf 747678907372978196) (lf 2023647) (lf 2023647))) (node (node (lf 720662262378037388) (lf 112163608395800) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 918844288368394372) (lf 105014769303560) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 1062970465587028060) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 1098971775351734308) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 7748542329347709157414) (lf 1409392645)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 121509793849541) (lf 1004423673115541524) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323209296) (lf 101160438923272) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3154255887) (lf 112163608395811) (lf 990893079265935416) (lf 3154255887)) (node (lf 64324987412501) (lf 8855301948771138011194) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 882810541734133802) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332443) (lf 1098955282677268492) (lf 8255332443) (lf 8255332443))) (node (node (lf 3691175943) (lf 8043708236831480463376) (lf 118754235842640) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 14362968150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846287716380) (lf 990900776048754758) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195139) (lf 8117396136133673811988) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 16912449560) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 6375997448) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161895) (lf 945832893064773640) (lf 7584161895) (lf 7584161895)) (node (lf 3473729) (lf 891820483057057828) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 828755796904312874) (lf 11208417415)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 122607894986788) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 108857020432392) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 14362894422) (lf 891820483728162884) (lf 1187857)) (node (lf 134152768102578) (lf 119859250413626) (lf 134152768102578) (lf 134152768102578)) (node (lf 103367511432038939215151126) (lf 1004410480989077554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566557) (lf 7748515293456293724172) (lf 8389566557) (lf 8389566557))) (node (node (lf 84628054252196339615170568) (lf 900805692213133336) (lf 1062970465587101788) (lf 84628054252196339615170568)) (node (lf 532543) (lf 131955220676686) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 111057654505546) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 81370840432660) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 819740899725983772) (lf 4362346513) (lf 4362346513)) (node (lf 48933703852103) (lf 134148203995144) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 1062930883167813640) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539273) (lf 111057654333476) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11476770955) (lf 810737552788455440) (lf 828760193340211250) (lf 11476770955)) (node (lf 32439284441139) (lf 12080283700) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843434513) (lf 122609640030244) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549813) (lf 134148203872264) (lf 16980549813) (lf 16980549813))) (node (node (lf 10134659219) (lf 7895909104260166680592) (lf 8117513256112264724548) (lf 10134659219)) (node (lf 135801968418983) (lf 1080969471202066496) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 1004411580903374904) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056879) (lf 747678904554389524) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 1080962874132037656) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 105013293342740) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 115461539561554) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 828753594659684388) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 918844285615931420) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 945832893937762316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091621) (lf 765703198936973320) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195219) (lf 1098997064119549988) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 9002812839971183280166) (lf 1204359)) (node (lf 7046733833) (lf 7379508373079091216430) (lf 7046733833) (lf 7046733833)) (node (lf 129207314784459) (lf 882810540257738772) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 828760191729549320) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472331) (lf 1080962877555081268) (lf 8117450199120411656248) (lf 13758472331)) (node (lf 8929061900174174208146) (lf 927841584434233398) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089988771729391762) (lf 1004413778718703654) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985305) (lf 666609717644263436) (lf 17248985305) (lf 17248985305))) (node (node (lf 99516339626131) (lf 918844284810625040) (lf 972888576092667978) (lf 99516339626131)) (node (lf 105565532897460) (lf 8855419050058031251528) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675210) (lf 990899676537126980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 8707610881700160389140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990878240020267148) (lf 13690896408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 105015708942344) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 129749620686943) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 972875381952888868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 9002956955159259398182) (lf 4630683653)) (node (lf 129204361715851) (lf 918834391621746740) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849485) (lf 1062954525352886292) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541484) (lf 101162049536008) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723143) (lf 981894680869027912) (lf 7969939296925250109496) (lf 5301723143)) (node (lf 31339638464533) (lf 7896107285733515526202) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 972882534281707562) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599003) (lf 7453232280287582666764) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 1134986279256752144) (lf 1062970465587003472) (lf 12282159239)) (node (lf 3959857181) (lf 16107798640) (lf 3959857181) (lf 3959857181)) (node (lf 139103053766813) (lf 122608834904134) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391))) (node (node (lf 1826971) (lf 6715425576528734748700) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 118760074313736) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742795) (lf 1098955282677071880) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 972885277557686308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1140924423) (lf 3449251) (lf 882798992432857130) (lf 1140924423)) (node (lf 16040452263) (lf 918844287226544180) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644899552838074382) (lf 108864469516324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329300565) (lf 1062958370958917640) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10035389073414974177288) (lf 16912769148) (lf 8707755023276515573828) (lf 10035389073414974177288)) (node (lf 1499191) (lf 918844288031850560) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 972882534818578482) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 891789697402585100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 10469212184) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 1080981565829988436) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1099000918181838922) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 8117513229723985657876) (lf 3293461) (lf 3293461))) (node (node (lf 105563922071696) (lf 7379535384781250838556) (lf 105563922071696) (lf 105563922071696)) (node (lf 48933166964745) (lf 105012755988492) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314408036) (lf 97859890610184) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260747) (lf 118753162035236) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11476885643) (lf 95668450738200) (lf 7969876243231931924530) (lf 11476885643)) (node (lf 63225878437907) (lf 119858847760436) (lf 63225878437907) (lf 63225878437907)) (node (lf 1513271052884049936) (lf 120959097602084) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023543) (lf 1062964968028782600) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 95667175669776) (lf 972885278631592004) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 131954281152576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1004418177973239864) (lf 14564384969) (lf 14564384969)) (node (lf 974959) (lf 882786895388770324) (lf 974959) (lf 974959))) (node (node (lf 1946329101) (lf 112162400288792) (lf 1946329101) (lf 1946329101)) (node (lf 1728707) (lf 12818645087) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1062972121699680338) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 945847186716147748) (lf 3424553) (lf 3424553))) (node (node (lf 127005875364007) (lf 8855337961075482624028) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490503876) (lf 990868890211549196) (lf 13490503876) (lf 13490503876)) (node (lf 16980517101) (lf 91264834125832) (lf 16980517101) (lf 16980517101)) (node (lf 3342675) (lf 134148204068900) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 7748398214159633039398) (lf 286725)) (node (lf 1035923583015338118) (lf 113260167282716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1062926485121916940) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484301) (lf 1062940778772611080) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887580933094851559428) (lf 10940022812) (lf 1062947375842721842) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 918836590779252790) (lf 100617462112403) (lf 100617462112403)) (node (lf 50033618214931) (lf 14966128676) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023655) (lf 1098997064119549960) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 918834389205827600) (lf 1098986069003403332) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 1080976074177642568) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 1098983324787834936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 972858889278357524) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 12482723864) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 81370235961352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 118760074444888) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 1098969576328445988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3318163) (lf 882796791798988838) (lf 1335443)) (node (lf 32438747488267) (lf 918844286823890990) (lf 32438747488267) (lf 32438747488267)) (node (lf 129206509461643) (lf 909808494965243924) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 972875381952888840) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758505101) (lf 12483584058) (lf 909828285167910968) (lf 13758505101)) (node (lf 31339638579221) (lf 131953610063926) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 105014501376038) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753999134904) (lf 882782497342259212) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 98966046916740) (lf 927853683088670736) (lf 9003002010946742485066) (lf 98966046916740)) (node (lf 138001260109995) (lf 1135020369486250062) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1062957277017636932) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 7231925398996240449556) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 688152) (lf 778267) (lf 778267)) (node (lf 98531217785703672605851654) (lf 108864469516296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 1099008066416705644) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 882806686598234148) (lf 3244349) (lf 3244349)))) (node (node (node (lf 107762072780933) (lf 3408241) (lf 9003001991155533185062) (lf 107762072780933)) (node (lf 1941645) (lf 918836590645035060) (lf 1941645) (lf 1941645)) (node (lf 130306960629901) (lf 105014500835364) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577896691) (lf 107757508788232) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 113255335444515) (lf 972878681561825336) (lf 13892722831)) (node (lf 7852171285) (lf 1080976073238118458) (lf 7852171285) (lf 7852171285)) (node (lf 64327672045589) (lf 122606955855914) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 801717706465624076) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 8117540285406610391122) (lf 31337759285257)) (node (lf 8389140509) (lf 13825114190) (lf 8389140509) (lf 8389140509)) (node (lf 1135028616763637916) (lf 945866978798223434) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3244301) (lf 891794097059708948) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 810733700471226396) (lf 1826959) (lf 1826959)) (node (lf 8486466154191170060422) (lf 12818645000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 828743699054886920) (lf 15906726091) (lf 15906726091)) (node (lf 3342661) (lf 108857020432420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899151881) (lf 3506557) (lf 990885382684540970) (lf 4899151881)) (node (lf 1433745) (lf 8855337974269622157364) (lf 1433745) (lf 1433745)) (node (lf 1071978770998051014) (lf 122609103093796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724904574675183108148) (lf 111057654333448) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10805715085) (lf 981863889643962384) (lf 9002920942854914785348) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 13691781184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 97863514972210) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 945832894541742092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361547) (lf 1080959575597105176) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 1135039055815114836) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 6980100176) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 9002983966861419020308) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 1004400582834143244) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639378441600868452) (lf 5369004040) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3539279) (lf 972892974139195428) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 9002776811174164250662) (lf 155659)) (node (lf 2617548809) (lf 1134992876326518812) (lf 2617548809) (lf 2617548809)) (node (lf 12175256455500754599946) (lf 122605478903828) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584210991) (lf 891806189405683720) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094170578948) (lf 864786796906020910) (lf 9002983983354093436978) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 918839889314185270) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 134153237332004) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 134148204068872) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 7379535378184181071888) (lf 108858631127110) (lf 46731190542357)) (node (lf 35737953542169) (lf 113263120072776) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439131) (lf 909834883244310596) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 1098959680723779604) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 105558753935384) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571875973) (lf 14965571592) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1062972122102333528) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 945849385739436068) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 882796793409601574) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 11677630510) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 1004418175557320724) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242088) (lf 882806686598234120) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13758603405) (lf 981890282822516800) (lf 909828286778523704) (lf 13758603405)) (node (lf 7852171315) (lf 864793388674187322) (lf 7852171315) (lf 7852171315)) (node (lf 51132995624981) (lf 1062972118746890278) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 990868890009763852) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 13691387920) (lf 115455700910160) (lf 3691192343)) (node (lf 1126004372998078634) (lf 131955086458964) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718556701) (lf 945864779774967878) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952513) (lf 801722104512135188) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 14630469656) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 111057050353672) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 828739301008310280) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 101162049536036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 7453313361573549899818) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 7379562419573154644020) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464460) (lf 105015306240036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 107759119400968) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 1335380) (lf 9003002001051137835064) (lf 13892706439)) (node (lf 134702322573461) (lf 12482936890) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 1004403883919212594) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067549) (lf 828739302619283468) (lf 8658067549) (lf 8658067549))) (node (node (lf 84626873552489231146975240) (lf 819740897712504856) (lf 1062964968028962898) (lf 84626873552489231146975240)) (node (lf 1423205656265441308) (lf 119860592590926) (lf 1423205656265441308) (lf 1423205656265441308)) (node (lf 778331) (lf 990902975072010314) (lf 778331) (lf 778331)) (node (lf 3375377) (lf 945837291111841812) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 9297969746852769595420) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 129749620613128) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 972858889278226440) (lf 16846250187) (lf 16846250187)) (node (lf 3260743) (lf 111056043720740) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033517067) (lf 3473791) (lf 945849387216158762) (lf 5033517067)) (node (lf 1974417) (lf 1080976072835465268) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 14965932068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 120952453726216) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 7084252365015470014480) (lf 107759119499332) (lf 3422724115)) (node (lf 101717107859607) (lf 8855365002464456196160) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 882810542673657912) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910172) (lf 990868890815528972) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111123) (lf 900818886352863256) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 131956025983066) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004421478253002834) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1098959680724336660) (lf 3490079) (lf 3490079))) (node (node (lf 3557072901) (lf 105563585773596) (lf 3557072901) (lf 3557072901)) (node (lf 48933703852041) (lf 909804096918732812) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639757) (lf 6979616776) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260753) (lf 1098993765584617508) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8117369124431514189862) (lf 1204357)) (node (lf 7046750217) (lf 138548935098396) (lf 7046750217) (lf 7046750217)) (node (lf 120410416455883) (lf 860285395295158292) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 990885382684229640) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 12080021539) (lf 882806687403638840) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 918844287360761910) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 133605361344659) (lf 1004400584578973734) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896665) (lf 7231790286609372577804) (lf 16577896665) (lf 16577896665))) (node (node (lf 83417800140907063963435012) (lf 7379562399781945344016) (lf 1062958370959196230) (lf 83417800140907063963435012)) (node (lf 12416639157) (lf 1135017065582329928) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 1004418178778546244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 7748380189865518874644) (lf 2023615) (lf 2023615))) (node (node (lf 8117288054694580748428) (lf 109956800512024) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412634141899923931268) (lf 122606955347976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1062972122370768988) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 828760191729549348) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 8707773021182350671910) (lf 2483134469)) (node (lf 15772016811) (lf 6863008549512073887796) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 105013293416468) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132188991568) (lf 945857082320945160) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301739535) (lf 112163609141320) (lf 101162049732664) (lf 5301739535)) (node (lf 3825639461) (lf 9298023806540972556346) (lf 3825639461) (lf 3825639461)) (node (lf 51133264076869) (lf 882798991828877354) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255135803) (lf 6272640659568023879692) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 113259361976336) (lf 1062968266563715152) (lf 5838921751)) (node (lf 4362559541) (lf 1080981572004216918) (lf 4362559541) (lf 4362559541)) (node (lf 1567320846287667228) (lf 1004423676470984774) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3219847) (lf 828743702276407316) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 6641611578635998052380) (lf 1269911) (lf 1269911)) (node (lf 127007083520135) (lf 14965932040) (lf 127007083520135) (lf 127007083520135)) (node (lf 7584161865) (lf 972854491231649800) (lf 7584161865) (lf 7584161865)) (node (lf 3506497) (lf 909834881834975268) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 7305793452179133595690) (lf 13355901063)) (node (lf 11745452175) (lf 105565196386356) (lf 11745452175) (lf 11745452175)) (node (lf 44535523139655) (lf 107764957872164) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 972886377069330440) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 14631067738) (lf 7969885260326791331908) (lf 9346855575561)) (node (lf 1098979476296319124) (lf 131953878499386) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215052822) (lf 1004413779524010034) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389501021) (lf 7969876222341210996748) (lf 8389501021) (lf 8389501021))) (node (node (lf 84628054252200188107210760) (lf 112160655245336) (lf 1098999263142936668) (lf 84628054252200188107210760)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 122609103339594) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 1062930883168305172) (lf 3522833) (lf 3522833))) (node (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 134155384815624) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 1098959680723648520) (lf 1941613) (lf 1941613)) (node (lf 3162443) (lf 1062960569982205988) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624254603) (lf 819744752043212816) (lf 828760194950823986) (lf 13624254603)) (node (lf 63225610018867) (lf 1080962874132299828) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843385361) (lf 118760074313764) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443547829) (lf 972892974139195400) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 8043483056850111528976) (lf 945863680867319876) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1135012667535818816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 1004413779926663224) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056863) (lf 765693303332306964) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 837769590141796376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 105015709261880) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 115455701016658) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 882796790993436708) (lf 3260709) (lf 3260709))) (node (node (lf 3691372583) (lf 7600959364060951412764) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 1004418175020449804) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823949) (lf 801731996492808200) (lf 132507057823949) (lf 132507057823949)) (node (lf 3227987) (lf 120953259130916) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 7231952430489609371686) (lf 1335431)) (node (lf 7046897673) (lf 98967723868206) (lf 7046897673) (lf 7046897673)) (node (lf 120410282221707) (lf 882786897200971796) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 882803388063301640) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940485) (lf 864791194952532022) (lf 882806689014251576) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 113261912113206) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970752647314) (lf 122606687223846) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248985273) (lf 9002677717688710758412) (lf 17248985273) (lf 17248985273))) (node (node (lf 99516339626117) (lf 900799095949033488) (lf 990902974870585418) (lf 99516339626117)) (node (lf 1531963) (lf 131954818023496) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 1004423676336767044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 9002758786880050085908) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489035404) (lf 119860458373144) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687948871) (lf 122607894986760) (lf 56630687948871) (lf 56630687948871)) (node (lf 134156258156740) (lf 129757338239080) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424567) (lf 990889780730806308) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3260781) (lf 8117540261217354580006) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 100067638165556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 1062930883168428052) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 1062950674377408520) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 13423108168) (lf 8117513249515194957880) (lf 5301985295)) (node (lf 64325255864357) (lf 109963645616186) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 972870984376451114) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980598971) (lf 7969741114352389636108) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 117657408552976) (lf 1098999263142838352) (lf 14429642887)) (node (lf 8389091381) (lf 16913105020) (lf 8389091381) (lf 8389091381)) (node (lf 139103053652125) (lf 1062958376529264710) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443))) (node (node (lf 1237135) (lf 6862999529118679597084) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 118753631862792) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315742763) (lf 81366276538376) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 990899676335603748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1677795335) (lf 3187075) (lf 891806191687614506) (lf 1677795335)) (node (lf 96218744414351) (lf 7600959377255090946100) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 108858027065380) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 1098987168514752520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389081661512728588) (lf 702640708586242064) (lf 9002902928456405270596) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 900825484228100160) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 972875382422962226) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180253) (lf 945832893065330700) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107127827) (lf 1080949679992307736) (lf 6107127827) (lf 6107127827)) (node (lf 1564855) (lf 14630469716) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 122609640030288) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 945837292588253204) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 918836589034422300) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 76972189581324) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 101158828146696) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293515) (lf 120952453726244) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 98966985670680) (lf 891810589734125618) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 120952655151140) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1098993765584617480) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 8855220860888101011472) (lf 9002983993249698086980) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 1004423675531460664) (lf 14564376776) (lf 14564376776)) (node (lf 115457138689183988937637950) (lf 891794094777729044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 12214255640) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 105012755791880) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 972868784883023908) (lf 3162411) (lf 3162411))) (node (node (lf 127005338427527) (lf 9298059818845317169180) (lf 127005338427527) (lf 127005338427527)) (node (lf 118760746303684) (lf 1004423672578670604) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177933) (lf 945847186716147720) (lf 16175177933) (lf 16175177933)) (node (lf 3391829) (lf 1099008059235991588) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p37629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x460c1ff42078b62081a3bec85d0ef94a5e3d1880b9052202a3cfc85d0f3d4a56119832ca52705a40ca52918cce0e1c81ec7c510ad40a6814903ca51f06540b58540a51b1d7442b48358b3620d2945c5e90bea1602944c0590b620f22943c0cd019200a21c3c36f070d45b60b8916ca50b49f431e4a8d951a129c26084bd1e792a3654684b509623cfa546cf5b099243ca4bdca8d062625ea941c6bd0a7a1bb2546c98b06162a3224ec37d093940a69418f17099240a2941c4b509623c4a940c4b521e91db626484b521ed1ade3dd876c82c7058c35b84810a0d49fe35f832ea4ab49547dd8efd095e3efa75fcf1902fa3afa93ec6190c2e160293dc0a3033949e66dd817d1ba549de93b8181030636a293bcdd102fa36e293acf4521fe12a487c52739ed6440c259914ca4e31c0c38586e8a4df0dbc01e8119246e0e1a24ec657093949b60b38099032949ae39385fd0dd549a62ab8691076613aa81ecf1f207a12cc8195267988a36042598d2a893b041424e526586f6174c2c051bf808646fa198c35d06611e1e3d78786873710d41cd526381f6127a930c5550aae126292fc5af0b561c7292ec233065d0a060f38280a4b712a42598e4aa4b30df407d849ca4af1afc1985255a4aa3c142558f08a4ab13142598fe8a3df1c9c8f7436d8e520db2929c37d093925ee4bd83071315494605a825286670d74199524f86ba1afc199524d82d2066a921d2432491492e0f2806b0455188631286210b010e0e1b78382a49307940358230a48f491c87e83df21ad491e1f583d3222149161f58589070d490e8d18744a4831c2c38086aaa3230dcc2e09191247548fe01c9238a47b0d74324864d065d48ee0f2806f046148e62c783888f8b209c3e2475b81e200ec16484b523721d6c08c475d904e1d7291bc7c70ebf1ebc3af4e8b9cf23a2c2588e4ca46b48d426384af1cfd48d673c84b51d1548ce2b785710d95460e2d89182a4631c44386870b03fa0bfc0df8262a45f1c4438681ff04c548b639486ee90c7183c1ac80b504a1211e4318865108d1bce05780a301321bcc0288028a4570dbc2c78384a453163401891dca44f01ac41e52258b1a1b4c2f252238b2216fc0f2806b03e608bc910d1a30ee5487e32184c101de046414087930eb1487690087250e39486e1bc85590aae0f2290cc1490982046290bc06f045d1e4e42f8792a42b031c07452138b0219b43045211820a1282172c35705c9483e0198384a41b0de402980d10791081e0f4805904ba081a905c2e92305482603b842ca40f05ac0b3842ca40b155c8c4802902ca07223c4c86b0f11480e0d981c501d1480635d86b90b0147fe0f48206a3fb01dc217518383d2460a8fdc35b06d947e635e853d0ddd14260ae8508a3ef183c0fb825288d71564068846aa3eb01dc21851f38a7a1bc28f8c35d0d8e47be30b871ca3db15541ae86c90e3947ae0228396833f195c082829a833b06740d6819ea3cb15948f285e4951f0c4c1858a8ea1973eac16290ca8d5b1afc38e46a98d5a1c0c35451e98e4e1ba28f3d1d10ee920f601680db01151cee3e0862d0e7620f42f051e59072217c41551e38da2131c33441f383c200dc0f951e18c5a477e2de85e0a3bb07848edc2c503e547662df85e0a3af1b4c2f151d5870a17948e9c7c123a3216c41e51cf858a1dfe369866887330e643bf51cd9072178239ec73d10aa19a28e5c69502820bea8e4c5b70bc1471e0f081f28faf1f5c1ccc85f0f7900960128015073147160c98122a387164c01e84c9071147062be856b237f110c1cd51bd8caa1b2414e51bb896a03c408d51b98b2a0b240f951b78d2a0504274475b8eee21143ad51b58fae217c3a251af80860e5a095c6bd0a41049609580170249179e1bd91ae8bc7179c2ae85e2a367466409051b18b7a17928d7c5d3010210ba8d6c6c7065d466607b80f5039111ae313846aa2cb1564313846e872b0ddc1ca46f3830e063404c81c901ea4592378c6f10e021bca8b2c1e9016200a40c3818d22c945f60f682cf22f900260048003233146ae2ac846a8fa3209c3e851a990be1f5a3e4c37707351cce39987c8a34f03e4093518d86ee46328d2c5bf0b7a3e2a8d1c85f0efd46861508128a33f1f2c3ec51938b7e464a003c007000616fc11747f98e7a1fe28cec0090002466e2d183a6906b11041cd47378e6e20d23cbc73d0f2d1f2e39b87caa33316f420851978fb6216c3fb519586ee0e628c9c8390bc9464620887418e821e128c7c5e50fae217c41c518d8b3a0e6a3efc0f902511d063a087dea3171e543c0c85b0f011d4e4258752a31304ec09f8028a30f04f409c8028a30b1af40b58520a3070164104518180f2095c11f517f859603e414d50bda17a128c25b9098a17b426c25590bca2fb03e4326829aa2f706bc0db819aa2f3059c0b58430a2ef45dc83a82af217545de15d82a3211145d60d881b9033545ce86782c51f59430e26184ab218545c61e883eb07ce395a8b7c1e90ae20a441055169a2d20a8c15b8f9aa2db1c243808239066541e683c82bb05460adc7d25079a0f20abc1628f96a0f33ecc1559078a2d711c45925169a0ea0aac7d4516780a2459602a81c8a2bb010c8ae5163808204a28b0c4a5096e3d728afd15f22c200b40188e92a2c3457c6df80371b51457e0178035007636aa8aec4390735) (ReplayFast.packedGroup 6 0x4cde99b816f052d4cfe1228332a67b018c0ab5337833e4cdc14c533b8ece1e8a99cc29d237a195c29053378caa148299ac70b237a0bea999c0af03294cc607c8296a65f0504275532d82d20662172c68305c94cae20f81730a454ca620b9326a4bb497407053278e021c14992c523264706e48d553218372148a98fc08b263b1d343e3531ba2ea03a298cc0af24994c5e39092c306c94c560218834a6271b1c11d8332a5c70d7497153118ec61ecc1b2530f8bfa18f2954c6bd25514c368c18400a617466409352fd84724bf2984c3ad07f14c1e1128332a60b39c46f382111bf94c0e2408504a603074403080e0a5ff4b1c1c352fd851e00a297dc233249d4be60b2816700514bde3259258a5eb07241798262a43316dc0329218a5e705a492752f18e061c2c37752ef8e9a210a976c0af0c0e49340cd86ef02ce4bae35d823f04914ba635f86eea5cf1a3438e52e58c2a1162971c6c306621946328871c84a3185412852e183b2493296fc039011d4b762e8823ea5b71b1c19952d98ee6471a96bc71304c54b562ce9194a5a704240a752d180c60382967c16b25514b362028458a597010c1ca52c98ec61d42963c77b0f8d4b163c4874ea5874a540ab52c1a30e0bf295fc6c90a494af62fc8580a577027c04a802889af1a0c09b84d68c6b02dc22d83df0c694ae602080b0a56f187431e52b58b360e4a959c13102ad4ac60b58522a55f16c41e352ad837203a2955c21d1ce54aa620b8522a54f164494e91e70bc94a9620d8082a547105c23546f5875a11a231bc71309d518c631b86f50c614a863aa87b6a53f212431a484f8f72213a94ac7670f6d49d62408506a4bb1f843a752518c2a094a90cc0e1243218d2922c7f90f851e1e3e2876e8ee31e1c3b8523988a6113420b8544a43f1cfc3b752198eae213a90bc61b08d9484e2c99290a41f186c31e51ef875a13aa284c6b10a11478e05b80e0a3bb36fc25a8df2a3ab041432b829ca39f004c00e81288de7010437951b98b32484a8cdc36f23a946460f3921e90e32a3493a486f805e4862436c58d23c521ae2ca91ce90d30d7494a41638a9e058a432c0332489218635d91ee90bf01bc8c8439b86f60e6a42ec35924a1216e1b0925c8eb707843ad485586de48e2425c36f241d20a62e092168a13153c284482786e2466a40ec03b23711eee2ca91dc84ff079c13f436586aa0d92128c35904a108b60f2822c84630794118422f83ca08ba20ac37308290e8e1b883a287530dc41d442e786ae0b9a129c35904a509361ac824c88230dcc20842e386ae0b8a170c35705c1093e1ac824e84570794115428383ce0a0a1c2c36f07090e061b7838087130dbc1c4448d86ea12321d2c37107490e9e1b883a687570dc41d5448986ea1222248c3750921122e1ba848a88b3154c22c45058a9e14123a1c7bb0e851ee63dd87b88ed31eec3b447578f761d5a0d5c82903551dae414876a8fcb20a43f247af905220723aac8290ea91d9e414876680231ebc00847ad8f5e1eb23bdc7af0ef51d363d7874c8f371ebc3cd473f904e1cfa412c8271049204e41388128fe3209c3f8474b904e1d2a3fdc8270ff5212642588488fc7212c3f1478f90961e3a400c85d1001201e42e8806902f219440b47ff90ca1ffa417c86b105d20564358814900721ac40147e190d61f823cec86b0f3921164228854904721144114811908a20423d4c8450f51208642d88208fdb216c3f647db90b61f6a3d3c85b0f4d1d1e42d87468fd721843f5482b90be20aa398c85f0e611fce42f87f28dff21bc37f483390e21bfa418c86d0dfd20be43486fe8acb20bc2b2482d905a1592415c82b0ac91dc641985648edf20c42b241ab8ede06aa3a1c771035500463a180108e7f1cfc00847398e72004239ac73500211cc63988010a3b707842c691daa4ff01143e445078a9e141a26ac55109a9134e2a884d289af154426b445d8aa6117222dc55308b5103e1b9840e88270dcc209440d86e61032247c375091d458625f9160906b0ddc41a526586ba49fa095c55502550db61ad836ca37f0ddc8df526383d6499292bc35d24ad48ee1be9262a41716c4905522f8b8248ea066c0cd245d481e1bd9206a4130dec90452118cae48428fac37b23e9470e1b791c2a53b16440f951bd83da46f28fec37b23f9470602191c0a3d70ddc8f551af86ee46ba8d6c35d2359461629e918484c70d84131446f8ab211ba8aec37b22b90e5e1bb83968a3b155428e439386ee0e4a219c37b086510b61bd842c88570dec215517f83da45fa234c55908d1119e2ac846688db156423642f986be0be217ec35f05f90bfe1af82fe89330df424c433586ba0cd2197c35d065d0cb61ae832c841307a4104420583d20812105c1e9041546060f59180852f07b414b429b83da0a6a250c37d0941126e1be849a840707a410143c786f20f1a276c55709d913ae2ab84ea89d3155c27442f786be0bda17dc35f05f50a7e0f6829e853307b414c429d83da0a7211fc1eb047d0f261bc83c8878b0de41e243c186f20f021e1c379078510be1bd842e88630dec218449f86fa127a272c55709c9139e2ab84e68a4b155429245218aaa148228fc5550a3d148e2aa8522a2f30dec8bc528986f24a22930c37d24c146de2ab91b6833f07b40cf51cb86be472a94dc04523191d8e42e8762a533)) (q (ReplayFast.packedGroup 6 0x6c2b7823f0ede08745e98ba717322e5435082d107a22ef41ff8b85097e0c8455d476fa7921dba8e4d1c90edd4f2e1f5884aa70f168410251c9807e0dbc0f0835d06be0d8410e8203040a4ffc9f0801b0ade2e6411f8643172a471c3b98733105617048e4537786ba0d7c9b9c0f9053d34fe62b93c718ba320c1af83611716080c10293ff003600742b78571189e0d741b0823f1896079c02683d10b460dbc42587bd0e660e9c1d48455099a10bc9298c6318e217049e54a638a16126213dc27904f64f7462b9373278e317464183d114c634fc3508b8b181631dc1ff814912dd298e13c827b27ba4f1c62e8c5719060f4462983fd270d09ee13d937284fb03ec009812684f74f9c531827927ba4f1c13d8d39043a4f1c5d3427b84f60f4413e427b84f64fa45e3821b26ee2e729f4c0ef043a086468093f524de12fc9f453f582924fa63508d8694c709e49ee93c727ce09ec9f493f707a6087461b8a630d4234049fa82431985298e0e0871709d60ffc6c38a63099e4bdc6ba53f7a78e087469c53f586ba0d7c1ad8321148628dc184896aa7d34f1c5e38ba727ce09ec9e3835d06be0d841e8821b040608145ce801b0ade1a8411f83ff172a0c8452253e78ede34829eec2a127ea4f7462b82ab19a14f76150937327ba0a849fa8c4f0546314c69f82ad181534fe2cc93c718ba2e2c026803319060f442d181c10e2e1a842758c771a7e1b9c63e84b7070e1ef439983a9099e4bdc63853e380720e1498e9394a7bb0a84155827a9a7f0d7c1b093fd0cf532ee009801d024d09ee9fa93f719c909e613c827b0542196c9b9427b84f62a1e6908c570edf08745d0427b84f24f1c9fc864327ba09ec62e821d278e34fc54393e3175a16fc9ed8cba84f74f7413d8c89043a2f3213dd3dd07a2168c32181e706de0d741af836127d22e2c02680330406081400d856f047e312c2df827b0ede318c3e893e7085d4fa6321835d06be0d8410e8203040a4f8c00d856f0b7e08fc5ca53dda78e34e46418d9b178e0f4c9f48c0127ba4a729fcd3f927fe33929fcd3f927ff0d741af836127fe080a9fdc77927db1f141c24279a78e0d741af836104f24fb49fc93fb27ff007414f93fd8ae208129fdc35f06c2080a9fccc4f27ef08745cc53f586ba0d7c1b093f385320a5c2b893f1803a082a9f7c3d107d62e9a9f6c35d06be348469c8c831b42339401f93ab0c9a0a641678d75054230dc25991c70ef21f141c3827d879a359213cd3c706ba0d7c1b081e704fa348469c8c831b360dbc5e383d327d2300442587bd0f8e1dec94e82790406081400d856f0b4208fc41585bf19854fa69e38d3907a6013401f835f06c24fa46a9820506ba0d842b785a104f6330c9f5c075047d4fa69e3871b038a0d7c1b082050ade11b48fe53e788aa0e9a9efc06b011509f613e93df17422f34543803f278e47245d3873307a24f963de8384a7c72a1c1b793e103ce20b43e591c9a78e0d7c1b08203040a012400d856f174e2eb421783d108aa209a543c03f06de4f840f385bd150e09e43b785650f8a47448e48384a7c34f1c2d18ba6950f00fc9e391c70ef21f141c283d1174d09e61ae835f04f209dc54353df971609f69e3835d06be0d8410e8203040a315c62e8c890092006c2b785a100660fac11f8c4b04f6318c2178455104e1ccc3de884a84f716fc1b781e706ba0d7c03783850f7a20ac398827d04f62a1a9eec7790f8a212a9edc35d06c24f662e98081047d4f265c8835f06c24f242b38204a7af16fc415439780260e5a9eac75d02354f4e2e08410a7a3005c3e453c9a7922e42437d28d10dd4ece2c382b527654f3e3e58734a767190c9d953cd8ff61de29e5c64510554f261af83610f92004c10153c786be0d849e2c5b100b2082a9e1c5c723e94f062c891c723ce46c29dfc01b01614dee1c4937b0f8d4ef63b987790eea46a43a591d10822022c23a85e0a7770cec4c243a38b460e8a653c62d0bc1311e28591f49723329c623821d17214ee603785c108254ede036808ea76b0ce41a38ad0a767130433353b18b3a46fa9d7c7090e2e1a9a9d6c4450f914eae1ae835f2753041432b829ea74f171c30453a580861f229d1c777108a198a9d0c445072d4e7e00180050462462c141539d8ef21d2c045539b8c9a0a629ccc33914994e5e977808ea72b01ac04753938d9a19ea3a3c7470ee94e460c99162a52f4a5c9ac49bf938226fc19d89cea71f166c2208392a71b0f7c2d1804d07514e2e26c9258a71303ec093538786be0d6c51d896f0612293a9c2c667108a1dda9c1c2810f264e064288666a6ff199c9bec85926f71dec8e353798c9648ea9bbc35f26eb0d6c18e53738e120d7c38b835b063a1a9a999c1b103724cca9b8d371149e0cec5225371867e0d14555536f8f3a1ec29b6cb1f161e11d4491536b938629a41a08a448ca3195432853699e6642ec1648fa8a6cf16748d75365836e1492972c0bf25c94d8e05281d703354d860ba86c90a414d7e06080c300514d769508364a6b7181c37753598d0604dc1735357a30e00a414382faa6ab14b42958b64a6a70504276535182ca06529a7c10301fe07229a6c35d02d207229a5c169066510760b5841d0a454d2631380d108d94d1e0b392a581964a92172c13705c94d160228126a68705a492b52fb82d24bea9a0c2330665) (q (ReplayFast.packedGroup 6 0x3bc545412983c6315c5ee89d10f02314c627835f06b61e6c1578c8f0d4231dc094871104ea0cdc548471198ae0abc64786a118ee04a4388835d0e120d6c5578343068a27845688193048e1bba094c041094a12dc6388c7d01f6064c094479b86ba078c6278c5717ba27443c0824118960c841af8a3700120d840fb8a1a8f03314c62782a10f36302c1688c8f0b26190c5d687811896209c5cc8c890b76214a3cac845107d1e0662982d1191e2eb42c9804105421c441ae870906421e0407587950246064c3768ad08f2b0d741ad86d518fa064c4f08347155d1e06190864305061e643ca87930ff61e044288b90975b010425884c318e231f407d91c4972319a436986d5191231f49178c6316fe1404285848f18e11e6e62781090f360b623e8c43d188d1e9614187930f491eae3e887aa8f37314c3cd84bf149b1a8463b479b81de0a843cd85630abe30dc5d6479b854203bc5458c4b064200f4141879b14992a2e4138b99191216ec2c78c36949b1f1c42a8bac93a32f745268c4f00120b7c180835d06be2e44169824118960c8454589d1032631f412386d7191129366278301149a2e46151800905be0d741af8a37064209046254a4d8cea0b524e8c35d06be0d6c5418a8b068e27424bbc35d06be0d6c51b8a39067226f213dc4d9078d078e9d581e304f6315c5ee8c71149a0a845c88c8f059e302c4bb84b3048e302c1208c4b191216fc61bc03d06ba0d6c1c487c70f821d7c8e8811b0bca0d1c5d0c341155d2e460f18bdd175a078c9d58c7104f62f7452682a118ae2e849bb8b9118152e865d685771732312c2df93ab18e212c432082a110a71b4c334885323a24892526d3ab06ba0d7c14b9331053203ac3268c8f18e2315c6058ba1149a2eb61238c8897431c443848b95848e1baa526c4c9007a0d741ad82c70da61dfc5268a5b10ae0ce49ea4b918efe330c42b427b83c6315c2c48c8283c709ec5ca8b91275600240f18c371aea2e840048da1175a08346804cc38f8a470a65ac017004202c2635c38923a6178262ed24509192f36106800892ef03ac4bb4bb38c82199a5d0c2c9174220725d6c35d06be2e9e32682cd05312e8632084b527092e761208cb48eff12d4320877e972b00241ae835f26620b2c5ca820d19dd2e561af835d26620a8401f937d17292e661ae836127d52e56004820d06be0d7499882cb05424ddc31f8273173a199c1af835d26620b2c9d58273173a12c467d4b91842200225bfc43f2785209e1ae83610b924faa2adc36106b609c2004c0090ab6209c5c8821d27fe2e62504d1e70bc109e60268aee801309e40048a09088a1c6c384863d06c20d6c6614a09a7ce09e4901836106b617fc138400980122e842ad821d104d002600488270ab6162c50482ab238d2826413855b0b162e449e387790f8a4fbc1c24009904e00fc01b803116fe2e8413c8445104e00c401b803f0ab609e45c893c717422dfc5d38bcd141210e45d9800917592bbe22b83a68ab72e444138279178e00c42ad8b9515de366c2228ce495df2f1c2ad8b9518d6348462e87c123a22bbc13c836106b617843158cc3814e09c2635caef0ab62e449e38d39178e013413c84391aca354c1ec84571a7e330c0378c6b082134fe120855a98d72e441af83610fb21f2c9c383a6972b209c13c827b0b2211146cd455b978e30045ca8d9b18d615742ad4c6b972a366c4138bc7006209e45c88c6b0486330c2e08d53086e33969ee8d21238e4b1c62e455b97224f1c69c804d04f2156c13d84371aca354c1ec845700da4fa41d34c6b972a366c6008827178e00c45c88c6b238e4ffc1558ce498d72e449e38d3904f21dcc3bc91a90f8a317469084371aca354c22b806d0821317641380311a7e0e125cac5d727cd2bbe2df85bd19864f6c6a94827904e4fd2566c321273d28261ef83d71765002622b8009233e4672413cd7f0bae209c13c8b91278e0d7438d81c50e120d6c6418c5d172a315c21c846d18d618f4631862d08ae02bc5668aef067228226bfc82704f24fd45ca8d7ea7eb209c5ee802d171535fe62b84451911209e6bf827917224f1c1ae835f06c2080c1028049003615bc11f8c8318ba2e2c6258c5707be4fd45ee806b27ee10dc6358c6308ae170441353f786ba0d845c8835f040a15bc101801b047e35fc62582790092320c9e38c5d18ae2e2c1ef93e727eb10e42228c6b18c632242de845700de209e41393e9a33e10429f3c71b0e1218f49f0c36106b64f826bfcd7f19054f869018270a79316241c287bf23931cdc2dc4d7f86ba0d845c8835f040a15bc101801b047e16842c48279278e4fbc1c287bf0e6e1f1c3a68c4b1afe18ac2dc4d7f86c20d6c13880d5014e4f7c5ee4d3f97224f1c1f583d31a71341e325925297a71b448cd4bbd8dae4f025cec35f1a0e45f46664b95807e00cc5c54abb8c9616024bbc0f106ba0d7c9d5829f0c9a35fa1ccc39907091dbe4c1830712ed09e69e4827904f709ec2c5858918ad09ee6908597190509e69e48b9104f24f7469f827b278e34e46908bc707a6013401f835f06c2080c10293ff003615bc2d08ce506ba0d8411f8cc3238e1dcc19091a30e6648bc1d38d5308aa10ba13dcb91279234fc13d827927ba1dbc55d4b858ade182255dc21b043a2e723b7cb91279247249e3835d06be0d84101820527fe) (ReplayFast.packedGroup 6 0x3494264899c92af30ec0da81bd180a06540be895692b7370c22084471a4a30144da853f1aca05f44ad4dc3a252364c2aa8dc3135d44a689489b4a2df155c2aa8cdca2533d1c0da81bd12e644a48b7819b0082321c15591a719d145be8948f47024944a638787070dde364c0da81bd187606640c0860712ad3db600a84329e8f1c3c38386750dd93c8e08c8ea3a51a19a26eac95d135e14b44da4dc38a52269a6d4c64d0cf536862678d3c84a302fc1284d9b8bfe18f26bfc557135935d601f8c869acb13242598da519f635e26a9c365253e1ed269fc475169534e638387150d49349e174831c99cb33946024d218aae15546754cfb8c964982677c1950a8533ae07d849a99cb2e0c10e8be099bb0df49084cd18aaa1564665c5c70855330e3648175066532f61a38341130531ae2c78c6a996701649574c8f8e561aaa356c7270d5932260d692ac98fb0ba48b7829a98e331c415982b51b7d31c66e282c91bb9318e03685bd2779315e41f85e2980316346004c4b85d20a5a623c72b0d4a310e389863c891b123400683a8987b11fc293851d0a062caa61bc5710411305e2e3842e97671a242724b9983c22072548c56f23fd1d7e2e98430899b1cac31e44838086011401580150026159c2c185690b3a166c1c8838f0ebe120c25a8bb315223a448ee8dbd05864a743ba91d1099a158c6538e74899b4a743ba91d10ee61fcc0788e7523c239a4218842f0a02124426683c7269208448ff8e089523004c00a802b090612d45d98b99096a2a425ccc013002a00ac24184af095212d45d98c171ffe3fe47fa8c8f192615a42c18567186e3f642188511043e085c7d98b991f0d30de61b874d108647847f24c3780da20f47f24c17802600540158483096a08745d94c1381b602425d9c56722b63ff47798e8f05862eca5eec06d01152ece009820f209647fc1258255244641ca241c56709063db47b78f0b1ba63a74162820f1e3647fc125825524463c8a3fdc7fd0e561c72241c567090637546df8dd71b520b141088dc123fe092c12a92231b85120e2c185670ff6120c5d98bcd843a3c3a5d9c5690ace129c256821d1e023c1c78484310a22303c605821f042e3bec77a8b99841247fc12e82f10d461c72545c54102d6152a45ac16b0a491ff634484fe8907120c10e8f0c8907087424191a91072478478144838b7a01b41ba8b91082611542408483078a3bfc2d183df009a0ea445a93ce8ff70874749475f8ebe1fec3fe8a8b043a3c0a5c8c06d182d1ff66ea8dbf1bae36a432082c5253a1ddc422886a8ff7160c01580130ffa1fec5cc8df1180236aa3fdc5830ace2e44609821d0c8203c42c18567151630dc15a8bb30ff62f345ee4c3795163e6a60ec5a307be01341d34c178b7a10425d9c857176509e62d183df04f1304e2b3821d043e085c6098fb1175a3e12609c58318030b1c3bf817d10ae1d748dd4bdd891a13341e38fc6979b0f7c5814b919722087410f82171d4a3a845d6c2e904112e7635f86ea97232e4415a82c91d452e4632080f1042e08747508ea304120b749c147fd8ffa36f4548c21d1d691ff63fe8fff043a3a423fec02b152237cc16180f10ffa37ca548ca8b043a3f92545c3f1160521b6174829a8ebf159c0098a910ebe456c7fe8ef3058603c401587fda53a1de43ae817d02351d7e2b485830ace00ac009875f1ff63a3477881e115161904078802b002a004c246848f099a14041e38431222e44a4026806d0ff91d7e2c185670ebd1ff616481e10c8203c41ba873127011d7e1638b991bde19040788b91091a1ff43f9875f10a246ec334886d02f21b342a58ff697232e6426683c71f962e447f04b998c820784164938510392a467b68f6f1e16374c74e82c5152213341e38f471eaa2e461ec8b029523190494e87730ef21fcc3a5848d001e20f47aa475b82921d6a545d3cd103919e633c86ea949b1a549a94a3d88060f0251bc06d0b7a463c20847a7a38e0d443d38774943700dc0188db08f3708e40b8832c8f2f03cc15582830f36471a3c1c03b064203bc118878323461e5c3b982830abe471a4bbc50b2475214e1a08668904f165c01f91c68f371e4c3b942df81e61914247427f8dce078e2cc867a825304a400481e3042230020f1c12903c60b7c60e803b19a20aac1238d270b22471c3b991a30f262e740778009064216fc429827e85bf00fc2cb82df05420b4c16c91c70ef21f143cd8c17071212fc3508cdc8f3700fc2cb82a1238e1dcc3c991a3104e1e6c4bb8241182525de1908977045a08ac2b189d1801e0a0a4bbc321048e30f42df89770462003c13f497783ee00223cdc03f0b2e0a848e387730f26468c00480ef0f360c8413f82830ac6214e0fb822c8f37090425f879a904f0a843c0c597007e4dea16fc35d05be209c60b82ab14920c843c0482786ba0d6c1618a4914a60ce44e380af14d50b7e16f8c17099212fc6758cdd179a1a8466647118b7e179216fc00906be0aac3888781099212fc41382df12ee02bc51e48278482332c659879b8d4232f23c0c597007e304c4138b99187a16ec2b48577238e1dd48e892250bca4e4c6214711855600241ae835f06c21e6a094c1e3189e315c5ee89d118a61e040948c0b0e22132425f8a4d191d1c461568c5700120d741af83610e22312c3cdc321143607dc51b4711855a)))) (q (q (ReplayFast.packedGroup 6 0x21405d81c7036a1ce46af8b2701d224d45dd4b279abe02142ab8559164e115c69892891942085c5dd4b27836a06f42aa8559169e14ac0cd8a068e73140c4d884a31ac21ce406d8bc08e7302140e381b501d21ce24d8c5032389267604281c7036a35246a68d511a8a128c498c0e9126a2ec2466c0852536113c67d81c7036a03a44988d491aa235145d888cd01b624ec2ab8957890224fa498c085038e06d4074859d008a46541fb8cfb0ab224c46b98d630b4f2f142d38d36926302140e381b501d21674022919507ee33ec2ac88cd0a0623de6af8bbb1a62036c22b8936919b02140da929b037a23dc0cd88cc91ef15545af85550a5e181c5b848f599f602140da81bd186a30a40cb8c2f0a06060c466c55514251f9e2c581f285bf140c16f47e38b42486c69b46ff8c9a03e4167829c88bb0aac64e8cf719ae0446174917c817b10ec66840bb9ad211746c580bb1a4a044467d8d790e0e06d40de87150aaa1bfc6c980bd094630ec5af929b0d56140c1688d57024a10e40cd46ff88ba362c08880bb1a4a33ec6bc85570ab225646ab85371a7a4a245934537899e115c29b4611a76206d40de8555253633ba29bc5570ab22d2a22ec111017634942ce8cfb1af2071c2ab81b50ab213fc1fb845d179635a469e8c3b008a14dc6c993b1073630140748d570b4f036c22b8933126114de05d8d250222155c27f83f71a7a35a42ce8cfb1af21c3c38385270a6e33a48ae8d9f0dde355c36b845712ad14de2938d6902222f2c67d8d79038e155c0da81bd0aaa30140cd80e901b6060c47a88f7090223ca05ec0bd08ba362c0a48bca89a3133c22b8b4288bb044405e8bcb0d42051c68240bb990e165c01f811119f635e405d84a51b161a84682899d056e05169fd91c6817705146ba80ba828b165c64340bb817626741c381450f79102621e9208873f013c2d383a6828b04442ab86a11a0a33ec6bc83750aaa15645af8b5b168e23342438485028a34f49448cab04262f2a0a2c5550ab20e841cf8731105601a420485bb0866355a05dc99d070e1f1c3a687bd06fe044467d8d7906ea02f45bd85570a9a15542ac8d8b16be2d6c5a388cd0262121c24284cf0176134461d8145136215bc2d0882b080e18446ab845d08661f9c03480770e8630140ae808e89a31c5438385571b161aac2ac8b47022233ec6bc8375119a1ef42aa8b5f16b6121c05d84d1099e1f0c41187c70e9a0b4409281790dfe1b3429b8d930a7e2cb237fc11105a204942ac85571a7a4a245a3855516be33ec6bc8b7b0e32071c2a68b650d622d4c6c985031aae26ac1318a2f0c2a11743f186cf0dfd2d4e0bc85550a82064c663929e964f32ac8ce8bca933b155c1e5899d09fe362a4cfc6411d4646ea4abc5550ab22d4c59385030872355a088c9571a4a267c51e8d9302223694387870719d2367c37486d116c933a6021859b275928f60218835233d267e5e58c0512ae349408881c7036a35a4074893581b624ea39cc555128504461bb8da5017a155c2aa89351876044425a84c1098e042c6bc8d8b1b264844930849b09fe3594674856b2382005c1fb8d9f03ce0e6c6028d691a7a2f2c6ab8371009a01b422b87390fb62e4249acda5038e155c0da8d211af212b42538d931b16368427f919f07ee30146b480e91a7a2f2c06d893308ae25646ab49338aae15542ac8933090224d24abcda5133e35d46d2859307121f0c4228a3d0c82255c333c2c70ccd331e4d5843d198e4e5460249579b4a28f432091c50b260e243e188450f8e1d343308667251a255c3698d9e92af30ec3668d9312ae0a84956817902494ab6223843b253f30149db8d56a51b15542ac85030a5a1b446ab8d9f19a210fc2e38433180a01a40474a3d9b4a164c1c487c3108a155c2aa8d7906fa48446748a3d0c86164c15a8666a3bb1c1c38a83010d4d47162aa8b5e933f1324258899f1875467e38787070aaa110c375854096c3140c3688b60a33b083c64351298aaa1b9c2238540a07b111494d4dc381b6115c49a4da1888235fe2cd927e9acb155c2aa84c9096a34946bc8835002e126a51ecd21187526c62ab85591b1628f46d049ab8aaa15644d1c0810ba610ca4adc64d0539256621a895891cf036c47947598d9a151205ecd7f038e06d42aa87591af202f46028d6901d22f2c06d88e70902239205ec7591af215546e180bd0d9a15144ad84430326269c69284b318751d664ad8dc31a4230ec3ac8c050886269c6b28d248eb3155493085770ab2155c24d80210866355c1b98571003a486c69e8d211876192c6d2849d19d20ad40f380eb1b8602f4366854502f200d403681170eb21cc40268bca933f34846bc499d87d22f2a4adc0bd0d9a370c4abc5550a8102f605e89571b8635fc38787070aaa15044cf899d090235e4930864b0dd525662aa8559085a10ac00a85690f9102f64ab8dc30e321c1c2ac895b187626d429f8d690c7a269c6b28d250886301405e817d12b102f60e381b5136611d407488e8817702ec05e873092b7255c6bf85551a4235e44ad89b1090226aa4adcdc30a7e049433a870f0e0e1baa4abcdc312ae256c2208447136a3494602853f0dce00e469081251b4a35e415085930c8212c4334903d0711256e2aa899f12ae35fc690899d090235e24abcc3b12b6268c61d895b1b861b9c6d28957262a) (ReplayFast.packedGroup 6 0x32e459b87c70e9a214a608cb8f19a210dc05e80850176071c0da81bd01d230443a687c7166e347c68980db0336060c47c4c118aaa15642e3843300d202f49ef80db10a6358a5e5ccfb185d2cee59d8121011202ec4d58c4d0b7e16146378ca710821d2c9138b8e96a714b45af4b3b82423232597c2e90405048604489ab0242021412448c385420492090c0370176162c09087c7165e230a090c555011215642e38433004201a400a80bd006e02ec3a6877b011e1f9c15081790242060c61a48c38aaa02242ac85c708660084034801519a210dc05e80bb1842347c461874b0ef21f9c1508126918700dc429c183011d20f622b839e8fc70cf4429475987120e8698e808e8113230c04487e316762f2c2de806d16a602ec2c28759107a0e82243c5851ad6121c602d1e108ae20e48d48b90907b08748ed8bd687430e843f18bcb1676348405d87190e0e31bc31e883d16f5230e04483a10fc62cec5e585bd00da2d4c05d85851a421c6438387591186301436685e510821d2c5ee8c6f0c7a036c5bd4c0581120e843f18b3b017616145a98bcb00da16f43ac88c30aaa15140bc808f0e9a210c8f08c6e8eb315543bc87750e961d62461c0bb16762f2c2de88c3010a301422648c38b0a15542a1854102f21b3446188430bc9301659d929d054202ec2c28b5303c22f2c2de806d06e618442ce812502f214fc04788c30cf61d14421863f0bc216d44154bcb98ce02ec10e8bb0978318b42dc4759a3a2023c2f281790eb120f6036858523c24bbc41e4b7b8b0a155c5d88bbb176e01b42de862d23c220e48d4841316c612045b54b53806e00b45c74b3b97a202ec10e8c8c966f162459749338e0e1c5435347e381120e846d080bb0fc62674499858918b5267601c8c5a926702241d087e3133a1f1c05d874d166e3684690824312652cde2aa86e70a8a05e4047806d18cd26763f18da101762cbc62d47e3933a368469080bb0aaa162c01b87e30dce15140bc88c30f8e2cbc6888cd500da0aac04787470fcd2cbe1c28b2387d60f8c5db48c3806e1d343bd808f0fce01b422ec21b042211723f1c0bb118600dc05d858b0fc62c8c3e38b278ef6255a3f1c0bb0b1607844ce8da11a22345c3f18cd506e6191415987e70ee620ac2e08243197126766d080bb0e1e06f48b780f911ee090c199893303c2162c01b899d0ee61de43e28b231a2234ac68b87e319720dcc32085c110552c8e38385570e2a0e1435283cb09fd26763f38957043608441508d09189632c24abc2c50fcd24ce2ab855918b6324c63a8c67189a0dbc2c480390c8212c41c481e50b821ef441589278b4a168c490cc492512318247bc64d059e09fa398d31d07090e8604480bb185201b41d087311842162401c83d1070a1ef48d48c2b08ae2e442088c410b82090c60a48cd836a06f42aa8cee8e6302ec39a8c2b08ae0f5c3988441188216143168b9123921f62398cc2b171202140e381b50ab2036c074892689a30fac5c443a1817615642ab8738811302ec2ab85590e62022461a8c290742134439ccc252512304410b8b8889a3311461a8c210986161c01c83890f7a46a403684d1081e115c61544d18986161c01c83890f8621142ab85550a0630bc1be921109a2306239ac5570ab216942d18c1125123092268c64309a10e8605d87070e2a1a941d08c2f0a0602140e381b50aaa30ac39a8b8901d20fc44664735985602140e381b50aaa15641fb8c25171203a46e143a186ee01b41b985570aaa484460c92610936079c2b880eb003a486c5c48c25185600b422b804d0e6a1f2c60e40898e6202140e381b50ab20e840448d210e7234e449a83f701d223dc39883a101121ce469c8935124212b449949358aae13fa499cd6b010a071c0da83f71a8603a45eb893188ae036c49949218e620e844d88738919b036c49047399a4235246ae84ad1a8a02140e381b5126102261d087310e7202ec69088cd1a9236040368bbb1a42022406d8d5e8113130c01c858907121f1c3a68183011123361d0873909560214466448d8ac6158424648f59926230e10e8bd68fc7155c2ac85a50b46326c9448d0c8e7302ec330cc5b0b4f08745d244d18daa1982243c5570ab232c49448d42880f03e414e43a18e620e840168bc4874336646908d730c8202ec2c38d5100da13442d387391afe347c25885570aaa15645948b2b16460e24243840707421ef22d3cd211ae602ec38c87070aae15546cb8d630c7a18b459d8b3709022cba268cd99017602142278d211ae6354404281c7036a15643f18d1f008a166c8ca8d6309a236141fb80e90b4d134625384d08fc702141bf844a8e7307846404731810a02ec47a8739126a255c68f844b0e610e868d4837307421042398c0390176162467d8d7300da0dcc2ab85550ab226745948b2b1646230c1c48485090e101c3de83a18e6220ac02483a10fc5267667d8d730aaa26742408b38933b155c59a4957926a01b467d870f12ae26742c48039164e2cb46af83e3070a1f1c3a6808f0aaa14ac59c4b27895630f24ceccfb0aaa345c2818b3892af0214225493599f602146a48d511a2212ac466c44b16591ce667d80bb119a267439c8d851ae613446b18085038e155c0da855501d22f1406d8957128513466b185570ab224d42688d36926b155c2ac9289194a085c5e2473999f6)) (q (ReplayFast.packedGroup 6 0x12146908ca10b162eac2058cb10c82169464d83d118424a422d2ccb11a42328438787070aaa306451e8ce9193a329465786e916c11236350821b1931121624282c5196112160e187150d42326417e82a50b490ea61d48cb1081701d465186a11932086c62443a985022eac2058c9b07a230842c483870f8621141d48ca10c82199a205c3a9194230a41408109175615542ac8b93193e00bc2428c9d08ae102c5a285850a0632bc6528ce91199121664f8b930212071c0da81bd12b23064652819717c603a40bf88e6881701341b8845d0aae15542ac8457118e2d0c5a28c1d090a1f4c3e58011081620b21d4c28100ea2eac0e185570e2a15542ac837d08fe484417f8c9f19f6498424d89330aee00841808433193a115c5a18a9d0d0604dc94b84d480eb2eac1ed85a700ea326c1d4828117b62e4a1d4c5570ab202242088be31a4230646508c9d099e24c458640758b4e2eac1ed845d0b12308460a808908222f8c62481e1124e0dc42ab84cf094a22e445d83870f7a1ccc3f9848d075220ac02486410c8a32c403a8c96982b30842c485a717560f6c2ab8281070e1f0c4228c151942133c5884c158aae155460a4c298aae155407880ef1942337464b4c21807e312260ac37d242233ec64b93b31961169e2d38bab073a13bc1fc481da76228f22d3c5a717c6207464e8bab0ab233a46578b7f193e3016316845716a9169e40e8c9d1756022414085a6919b1104466493188ae327a40ecbab09de0e7440e895907f120765d5839d09de24c45f1881d011124c660c83f8903b2eac277839d05020fe40848ca5036a06f460c8be3032e1e660bf8a0a8b4f156464f8457168d121e0f0881d244220a2140c931180a121c2d38c050076162c24381091756155c2aa84c907a2499c658837d2422126c9308ced01d600742b8863f05621e6414082dd04111e669f68798980b121c4988c5b0992324a5bdc01d186d24c6498848719f6345c5bd8cfd043e2eea5bdccfb097e1a846b74931890e2eac25984a91a360e742ab88f587fa13fa243c8f50ad616749308487192612d463a4487975623d42b592610b3a30842cd919f12b224c425a84869263162c5fb8d491abe30146be44879aba30242438da691eb2eac0e38557036a15542ac88f5237e25644988cfb0936005c41a8b7f01d22dec10e8be118ce32346088c6e96f704248af8b8f17062ec45eb8bd1176e07842c58c63103924c64ac87190e0e24c45dd8b83096a2f5c30884410c7a2dec5e8493192b2071c0da821d17c2319c63a80e9126231ba47ac8f5182a12bc63a821d177530866108d99096a35ca610c4c7095e360247accfb182a131c47a4c1599022f1610e8bc49823036c22b862d12712eae5d5892097830b1c5e04be9804210ca5f3c33902352f6e0a489969243155c2ac8920926b0fdc49a4bd385d20a6c00e8bac8b4b45f464b445d8b4616944d5821d08b92f060c086d5133d2eae10e89aa96ff1c64383863c94bf064c09249b18e2a1c1c35549ab8aae15645d592891725249e6908ca08e770b2c8d34739842208745c945dd81f21596020812688bb155c2ac892685bf104404480bb0aaa348422e8c7517c22dfc81e912918ce316c640858909560e043de87f305be314420886ff01122f8438781bd267d1176208856508ba1774894870f037a0aac39c8ce28bbb0224672445d8aca02ec20880890aaa33945bf873b0bba117239dcd210e1e06f41558cdb0e734cfc37f45dd8a0617742aa873908062c6a03ac0410e1e06f407c86ff005201d419947398aca10440448ce500820a84350812701f20adc1558cce8bbb15942088d210112011494d8437207a2fc45fb85dd05421a845f48127054a03e45f345658822022405d856519ca34842aa8b7f207a44a46888d171a3e140c39c855516fe34442ab85591a26115c68692890422326a39cc5550ab22d3a2b2c4111a42022405d85570aaa15641bf8ce516fe086c108821d22521ce439d92890aca33d467e8cf719f2115c255850316891cee69085551942326464e82d10a0629f239cc55516fe32942b28cfe8bbb2fec25189b08acb0b445db85590aae4a245d583fd1762115c52f4411811202ec5ed8c0f0aca104462044d185d20a62208c58b09a233a4610803f070a1ef48d4855516fe30a42ab85590bba158c1228c1500de30ac20884570e7113461e584d118421cd62cd8043274117762aa8b7f18520dcc2c581e10e6a1ef441585c1048a30522b2c0bb181e162c0448bdb0aaa15644d5873b188a15946149209183210f46158c21186a0f8c01f8bd28acb1cec6228c11135602ec607858b03c21cd40448bdb06e615948e88bc109a2308451e8c3518561b4431685dc9783303c0f0873b0176162c61589ab0e6a31146088373105a1cdc5e0473b81122f6c05d873b09a230bc2ce8c208e7726ac39d4c3b8aaa156403b8432935716f42df8c2913563052617c3cb09a230845e5c04323291cee5e585d7181e02245ed80bb0e321c1c2aa873b18424ec461a8c191852140c31e8c2b184b18b45b74c198aaa156421c92088e77162c01f8c2b0e760e12608c5570aaa19043218c2f19ba306259dc5a323c92cde1ed83d11a3526761fb9194824307942c293d6817b356c2818d7c811302ec2aa8559011226ac0908b3b017a33442e38437086601a44ce8c111982) (q (ReplayFast.packedGroup 6 0x19626bcccc30a8535d62b885770c51133e29f85fb099d35ce17d82f9027a47fa6b7c70d0e260a446b782fe8af315e43144d6f836e0cd26b5c5a907f935a60b48d65850a0cc26b1c1e903da0be26b0c71b0e32062408f935f0391169e31185a69abb0a341984d5b8082048a6abc4e909ca04fc1e24d5186fa0de42724d4d83da0df432b85809a930a2417d44d58d0604dc3868713100e1e7c26a4d43858e3fd269ecfcb07a63f0269cc1491de934de8c484ea89ab1354172847f04e61962698c0d3039133e62758cf909c934ae92985249a4b14940db84ec936f044c08789b69a4342dc85183d1212d347e0b5853b0a45346e29e92b09a2f008400e80d29a270a148e54d0da0d20fac82c4d0982820bfa67fcca507f929de09b84d4939b29dc67f89cc94ef04340878a7699ff044c5064cef8e0a1c4c18d86a699470c6435348e791ce33bc67f8ffc8cf319e46514d059ede0f8c7a24cff856a0b247d04cfd8902135267cc13b093d33de0db82fe99eb04bc0a94cef91ce3c2a672c79f05cd338e1fe84fd251132869238ca099c30fac1ef8fb499bb379c7dc83eb1fc1336e8cc814299af11c45764cd582020722668c17502da127a667c14105f9331e258906299833a3488283d3222d31c61ee910e8cf331c46eb82b11c59056638687050cf105560ac81a102a932e602a82089963110c1ca4cafa3aa0bfa655ccab195e0fbc1f08de0995f3ee41f48de6995737ac7ee83e51f79329e0ba8334994b01648ff4c9780aa325a651cc711be5328674191711c95327e72f8e8f07a2394a64ec05709be0f1a64dc6a10b3d326677a82b51ee5325e1778208990f00bc6f04c7b9de63a7415a8ec698bb03e414d409187be0fac86e408d8122000c0464c4d82d20cc2625c2610c5131260eb81949883046c007808e987b15ac2b382e9175a30ee00e829e8de707a4379461188ee18424cfc4b5133d1e5e32287968f070ab43c148c78b1e466a2bec68d0af922ee46388ba986f16448f04bc1895e2f0261ac06b10a51dfe163877e982700b46094c2f8b0a329a615c2b5232122e646388b88d5b0d74356438980720e22614c58f236130962c291e098430d648fb4bff8b2e2ffa50dc03f1435107629d841c983b14e49544c198a764b3a60ac36f247d20a60f28828980b15548c24bff807e0e125fdc589279502f625a80bc97ef01ac5f9c5bf045d2fc628584308afb15fc2be918900520ed42754be383ae4c6a5edc41b019611a25c9c695265d2dfe1198cc2928f251c9b64b6182d614825aec2bd058237ca5a8c6c116a12d6602b83c296a305ac249853b0a41251e4a3847308ee2d524a3c93708e2251a5a6c5cb08652d2629d849e968b16a41e24b3780a60722586c92f08e62c9254ec92f08ee2cf251ecaed08e62b824e0cb2116ca13dc4da49b193623cb41558f0693630b0c1568f9c931f075c06181c8926724cc4c788c707be22ea4c7c9331172391c1eb8e4e9267263c46389331175263e45c8e429267231c1f890d492630c5c10249279fc20f647e548bb917643ba463c3e5118d239e473909305923cba473c2b305623dba463c3eb07a6443a45dc3f107b2436a45cc8b91ce20f4472a48b987c60f3472d48658ca20a72416c1d302a520ae0f483790b6248023ccc8210fed1cde39b879914a604344c74799822a043c4b6473792a6270408989ec8dd337ac1558e268ccf0cdc19c89ca8c6b174c040853f0a7a10c2308c60d016e1edc3da87550fca212431a80e08b4f187c2c0445b816e11d4306845a8a6f01fc2898430899f1c1438686e8890b1c9435243a983ae029490a42df83b247ea140c49b0ad64f4205ec03b0592267a03acbab036a06f41d48075017a0b7c5fd808902120a04242819701121e646c244858e321c1c2ac89590c2211046a68d8f0c7a133c6b042df817a01d467d8bab0e321c1c2ac82df090a2fdc6b9808912b2184422082811a9235f431e8d5f099f115c3168b48890b0b7c5d580bd00ea1214084808917fe25645f8853717e512165d583a907b6133c1ce855708220a042008b1085bf2eac16f84a3099e155c5ad42df8a4e02f467d81b5037a2fdc044817f02120a040cb8a0a817b01d42ce8cfb05be2eac9d880bd2749102e2ce93a4817b306438c87070aae1564222863d017a358c6b98d511b2e18b422b84cf169902f638c87070c7a156420580bd090a35246028d5e890b155c26784a30a062d743168d448817102c38c87070c7a15546be8c251abd102e2ab8555099e128c5ac42df80ea4ec460c8cfb07522eac2aa85591a9a36146b7850319d22dfc6c78d610c5a115c5a8407587522eac1b8845d166e19842c4840b0112104416f8d2100ea12145fd8c7b1b1e35bc67081e1007e19142d3882b27c9169e2dd85bd18763532242c0750816104469083a917562cdc16f866117562cdc1b8848518a231d42d384cf0c8a03cc2528c5c890b162401f83850f7e1cdc24245a7971e31d42528864890b162422e85b9090a18b45db85a5843a31ba03ac3a90816104403a917d05d226c2246c2cd0535102e14083a917562cdc1ce83ff16250ea620583a8890b323410e8bd087531a841d4440b8436087c5c743a998aa08745cf407580ea328c1d4808908222f8c6248d211942102c2468cb1096212b464d8a3d1949102e03a8ca3075210440448be31892) (ReplayFast.packedGroup 6 0x3002827c239209d312e2e68c4aa6a7165c9f3533b83264f326a4c68f1a9136063618d809a371af468d4ccf8d2a333a652c5b119491076362841ca43311dc90c52f586c24bd2976c53f25d94ab62d48580a52f474c1c0422384461df43d952618b9610aa8b8c3ad172545ae4388a8d097e12947b049d5a2d62cf228cc07f0a3205da4dcc9d503ee26e2779d02d02fa3bca76ac4b51da9418e8a884b31edd413e0b88332a08f411c9e88f0ea08f12c42648f049e27441c10890329de73bf478982111e853b167628eb504223bca813cfb9204e0844877502d9d763a9c1088ed89f2b455c7fc8211208d380e8168fbf042244020a9c26f02a536661078f1a972b0ce456245739c064fec10e820f2085054e3868705209e1c4c9c2870d0e0a054c33a86ed0c0e180c2e18b95253e3224133857320c61c34389839309fe150c7ca91710b4e36642499260a2e318a458285a91265054e0a99170982f02fc61049d78b5608120a9c71302a613bc9c2415382a60c0495644d595260c2c4c841538e264e14956831709fa099c83182430e1a1c1433a86ed0c0e180c1358b95191215cc1998e9d1f2a305c2d384d515e62a4c4c889ef144a04bc08781f702a64cec71344d593ae4d4c9ad87b30ec61e7c94b810905b209cc26a8a31135a4cfe0fb910e93af275c19c8a88a52f4a5c0a98d6b825e04c45514c178e1a35ac6ba87c92742005460b47718b821dc4414484f909e4d6a8b8c7050e1a413e33a86eaa09316a42004c4b8b56312a703c5bd0b7e413a700ce831c0208446f544d38262134a6b0cd6120923fec1078e8c9ac335846f882111c0d358610e93ee8ae7075c94f8c8901d24854624819b018a15cc8b88d60a2330fac1e99118909f213c99f53d380de4f4a9d6c4a9097645327aec4c10972129c7ae4f9580324eb27c7c3210f2d3e267ca8f8909623e3a73fc4c3095639fa701ce031bda08447444ec39d62083c7614dad9b5a08446dd53fd9d62085c75053fb9fee085c7c053f99fd23c2425a8ff8a77b40a410793bca5ff209c2cb803f25fd4fde2c98ffca7eb3f5410b8f78a7df3e1410b8ffa972b19d45ca52c7904e4b1c5ff4b958e1a1c145ca53ed85b64c7416a53eb85b60ba416c53d78dd64ec43774f758b16456a109c2131c0a37bc6ec82151bbd38167ba821b041a38127bad3d71c79084e7ba821f042608647c14f75a04a3dd410b8faea04b08741079024a7cf163c2c48ffaa7cb162c2c8859722094f762d591fea7b716ac12e91fea7af08446fc52138066484a6b5c5c31ad618a2271c4e30a494f569ea8dc91b9a12c46eb53d5a7aa13242598e7ea7ab394c25a8e48a7a312cc7f753cd808244429d0d3a11a56150a9e5cfc11eee085c6f053c39c3208446fa53bf8c8219a29ded029042e3ff43b68f0aa7673eec77e84b51f894eb601381ed2757048c16c53a18dce150c29280fb020a0b629cfcb1909e6266281cce6d043a3f72810d021043e084c81c5021a16e085c8105393a16e408410b8e34a60b4b3c9825387a12e38d41f590b6a70b19d4242500b9e860f946e94f939f26085c10e8f709f273e4c107900aa59f4b3c10b821d1ef54b3e7f0820f207134366868e0d1c320f8c7094d0d9a1a0fc496741479e0e051c7d5467183da19c26abcb451aae007424f5383807a132490946638c82198a904c65724114e0601d8dc89b3313fc6cc85429d3b4a4474e537d8e1a1c143774d61823a358284acd2107c60f5c84a537ba69e126a6abc7130b52355c72f53779eba12c47a0536d95c2335e66b8afca6b71c8c1b25353942a0ce456b533f8e4618ca997caa7061226ca98ec0f902454b3e1f2905ca55f201c26952ad8e0a1c4c954c6750d4d4a7e0d781bf01d14a5e4c3833912b94a460e981cf12b94a36946833b068e278a946cad90672285a935c0a70899499e119934a923723bc48d51918e361c642e6823f232201e40e4526188be1492923d1d51499243638687050a7e4d6a477c8ed11de0d04486523fa4d216024f9c33d067e27ca913c0b7016a28b23d0c78f0f4123b619d834711d948861618f58a437170c30452118c061602338ccd50051056638686710bfa056493e5209820a127a6c7c2851b1e0cc28fbc3bb00b5479638687050dd528f651e8918a3c30ec402d51c980264efa8e2c33f13b93a8e7368ea3216546ee08e81949a4b1c343898d24a33f266423889a4a33b0cf45554cd58e361c6407e8cd4a33708e4041519180fa3cb28c2c275153545c62ba857b0c51418e1bc9062a25327bc559834115fd445e88b8a050676277a88bc34706722b22889d08905563f92888c0fb0245443e09782e0a21b0cec4ee50dd8b520f2286dc64d0535418e1bd8573207b031c2344fb58e1a0cc47964e579f6a40f41f883d71cad40f674183d922213ed6736910d07be44d2796c5cd047d3b1e73690eb07d644d2751c1471ea1397e2d483c09603030c09e805a956b159c72f49f1960227c41a08ab48ce319c49354d379aa234da4f3c33706860d144f34e9d9322072c4f74e5f8ad218a2713caf926b22a4a2bcc52d167115ce2b985789b87172c2174db7a2260f4c8804da780e601c40e44da5802600540694d9f80a60f126ccc49309d9365e1e484009b27257408a89729b1f06dc17d4d8b87d636da6c2c021024536061468c4c803f007c1e24d7d8926))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec58d47d1887e166c6ce858317aa1f4422184391b2235543688810907f20e48d847d1887e166c6ce858317aa1f440bc8cc5107e3642662d46d0da62cfa41fc54f0da214d4411883f048217942df8cc48fa310fc0218c850b3636742b38bd50aa6153c3e8806900ee35542de84151a6b46a441c92248fa336742a985510162099c5e49229041e1dcc654873323fe32940249462887f10fc5ea8d350fa23164691945f0aa6255c3bc87f108f6463e06d8ba29ae318b46914d35887e34a45ea945f0aa6348c31684790fd620ec8eb4811881a16f48c747d1848e2faa21fcbd528be15ac2c1943f0fa210fc408803d1a6a130ca3583810f7a31cc3f984889a6b15ac2c18d95186625dca3587e90fd6360c39987bf07460e0469a84b1271635c2408c43f28be15ac2c1924510220e14639c7bd0f7e1ccc3f583a312ee36546bd8d410986363426c84990aa6154459484491687105c5a149778aa618b423c48118aa212f44088386887f517c2c189770f7a1f1c39991a90ef60e8c21f8da328de2f7e1238bde92ef2ffc1c084c318fd10fea2f854f087e317ca428d34887f160ca2f946b2906521ca38843f12ee00fc922824717e925dea22897718e551c61238bf8887f15aca3a9489087e51c4a3b5489843a2f7a594c5511651521e2a78c651a9e52165ff84c30f86208c298c6d50a61520e2c1945f28d6154c2a88085007249141c287c70f7e1dec3f5847b01b651fca40947509b2353c22584c3165152064ab8c72a8ff255c63c547589b215ac2b385510932494c00e83c9082e2ca42618bc28fa350fc5ea945f0ad6160ca3a87d1007251ac92283850f7a1ccc8d483a31b4631cc62f8c6518f2142ca3ec4d909311f465ea945f0b061f44258897789121fe43e183808fa32f54a2f943f28ea2f7c2b585690b06154c2a78977088e31cc3e88c6528d631e4a3b8c5f074651ee3e687330fb61ef42078003070951de2a8938b09b230342648b2892ef2f54a2f943f28ea2f7c29385830aa61544a3b83a328d625dc26491c30f7e1fac23c862d1af636346a0947989b22d6aa35c551097a20441c049778ad6160c2a9897707021efc3f5946aa8ef15a42c185530a9e1f3439987ed0fb61ef423c83850c5a000c207946092ef15ac2a9897728d711e43168d7b187e36349c58d4092ef15ac2b485830aa6153c3f487eb23521efc5fd83850006103ca35897728ee351c9c58d2ca8ef15a43e88bb8a8eb2f54a2f9470a8e7010465a8122a8e3160c01f83850f8e1deca37c2c5104d51b62a7853d1671368e2a9854f1b4550fea1f8bd4a8d7309c3e88c2c99930904664543fa8be160c5e4946b1b22130c425943f0f86036c4118c032882091c6ce546b8b06517c01992451aee15aca33923b187251a62649464a8cf154c2a7850b1aaa212c3de91a9081a103c6ce806d00de09166018245198951962a78b5e92ef12f42618d831ada25dc6a554418a9e5102a31c3a51a7549162588387248a1222a30cd95180e35643e88d7a8913153c2a88641091150fe2a9847b287e0e02a2fd45f07ca0f8c5e4545f9a4651761f88ba28f33153c2a88641095a51743cc8488a8bb153c36884ad0a6151063688530a47f130c2648d352676308a206c5530a9e16f420643a38aa615441d148118f86204427c4b1189b22c426d1c06d081d122e01e84b3070649142a7855101e2122a648c377071648fa5eacc9117aa08746d154078aa651022efc53f280d104e2de841284a71b4c2c685de817f02fc129545b88ea29ca3b8c1e50ee1516633686730b4d51561af868b0e394af62f692bca8a71c8ca0e475f81021d7a8b3c05928a9417634486a6a0af459c1054d3da0ae41741ef8e0c99c3514c6708d3ca8af25bc0308900a8ab16c41e254539bde37841e88de2a8a3019c03288e0a89f1a44275544d8ca20a629bfc59526fd512e03089548c9f194c327871ca8931a3438e865309d9511e2568fbaa88b130ca21c4b11fd151065ff943f08f126564ca8061123950fe3f687c0a87b1924323871ca877047408f9286a8732db419d8ad2a86f0cc408386c90d861262928c0bf24a150d60fb885ca8671a1c3428580a42317c49085431873a4d22a17c72d06360b7a945c72b25161a1433686a68c67183423a8632a6bb07549ae542d8d1250ae1d691ef037e11b2a14cbdd236a2e42a13c1d500c24d769ae80e0a67b074499e5295a52a4d6aa12c6bd0d721c2c27e84850ce633e41d99200a8470eb49a45421804610c26c3c66d090931de0048c770422361aa0fc68909d5125e24b8524a83b183c05a9218a83713ac69b809b22f550662e38432a82f16b438e4615a6e21852a0ac44f0896504e2cd9194a82312ac2619150a81f07a413152d7a5ae0bfaa06c4c51ecd0f0e02983c2a8030cfc1a28aaea5cb1d1c9ca461595c60cdc56042538c2a4b94a008252a817192c24c5063a0c6441a00fc575003d50261e083c700a646aaa03c6070de146ee0d881b9014631248dd811f26bd50160228394a8071c34380863c995f05045c991b7194a32baa00c7e50f214fee03a80baa7cf06dc0df8082a7a32a2c624854aa79b166c2208608a55b0de4956528d86260c1c4bf4a1986762862894d28d22514e865b78b730a5a285284acb2115c20d1c4fd4d219a42425484f83cd214902f62ca80bc8eff16343bf4c01806a) (ReplayFast.packedGroup 6 0x87463c43ab8c5a161c1f18977290e51ac3f487eb0e661efc27c91c3070248ac42584c3096200e45c08c37177e0e04258884b07562ee41c084c3109613645e1854f0aa210f42858b32875712c491f8d2e87472f542c383ab0f9611ec69483e328d636343e684c3099212c46ca8c3f1af61f3c26c8d4107461ccc29887bd1ab20e1401c8bde8f9f03ec24d850b267611323e6c5871a520f8ca358d8d0aa20e043de87330fe613e42448d4128f235ea23dc24708f514c62a9854f28f511ee3e5847b0fba2f541f1947d17aa0f8c69a44f987ae0e8a23dc4f90f960eac5ea847b0f9a2f541f1858707021efc3f5843b0fea0f8c5ea858707021f0c411854f0a611f365ea83ab0f9613e423d843b0aa615445f58d1d0f9a342c5d189570fd21fcc2448d1509b22d0ca3247cd8a9e0f5c1d187cf1046060c299447b88761f34a2e843b0f9a34742568d15098e307c07d8beb0aa615448c7847b0fd21ccc1d18d0b09b2126c3f6c41716951f362c383e309862ff401c83850f7e1fac3fa44f98f960eac5ea82470f9a10ec27c87ed1a32130c6c147ed8b0e0fb4a3584b91a391f362c387cd07da51ac3eecbeb1a1e368c3ec87eb12ae2e8a27cc7cb17aa161c27c8d1917f20f8c1c087c70ef651fa27cc3ab08761f2c5ea858707da51ac27c8beb1a3a203c410818328dd1f3668c8bf91a960f8c3eb47cb87561fb44068445088210dc3e58bf91a96368c3ec87eb12ae2efa3e5c27b17aa1f343e587e90e6646a43ee8da317fa131c58847dd8aa2353c5d784c7271a309c696804513391f2e13d87cd17aa1fd426387dd0fb21f2c5888957170e01148ca83cb07ee0e8c5d44b118aa22e045ec938d008a26745f647f597fa255c5e147cd97aa1f3424487f50fee1fac3ed87dd964e255c6d18bae8f9b15443ee8bf517020fc45888bed07461f343ed8b268fbb15443ee8da31a8e2ebc1f889570fd21ccc9c68b111a591f763ee87d910461fac4ab8bb91786153c299817902fe2e1c022911092af154c4ab480d97ca301c40687ed1b1a2f542a98551179e0fc406d847b0fd21ccc3f9938d091235046bd8b1187ee2c424abc3f112ad2f963f68d8d04f615440218be50fb21f2c8ca8bcf07ee4e346a04be599920eaa406c7ed1b1a0eac13d8bcf07e220346038043087246546ac83f71a820e8c3e687db17dd203613d87ed1b1a2f3c1f883ab17aa154c06d847b0fd21ccc8d483a31b4635046ac83f7086a46546ca8045098e30fa3f6c3ab17aa154c1f68be50fda12e46ca8443086a301c6ac8da30fb21faca2247ed87562f941f6855309f2203440791a90fda11eca1f8c07199310e46ac8bef882a33225f2c445088210dc1f68bd50aa62f9425c8bfd1a9e368c3ec87eb08f6036c5e14be587da154c27c880d101e46a43f6847b164e368c06d8bae964f2f945f7443f8b8a171c28e43ab875610fca318b27256a154459a8553075a2c92619cc330982360aa30c4b9098e30c2639c5c70b012c9e593827b165710041c94b2799d22c9c594d48917012c9e95a83f70aa62c9c5c68c5f01b60e8c23d87ed0f992c9e13d8bd5164e0e8c10e8b28964f2c9c3e94b2987260fdc5d4495781b611ea21fc3ab17aa161c2a78551087e255c595803928d61f5c92283851b1a35646bd87bd16521ccc6ca83a30a16350426c8b3296570eac21f895717aa161c5959245007e322a595cc071af62ca46ca8b2d099251c2594c58728d6153c29384c307022ca4639849316552f7e2028d7b1b2a51842858577247651a461f495792ae00fc01c8bde92af2f542c3946b248a0e143de87c70e661dec1d1824712ae2fe45fa948d17d9255e4ab947f2902523626c948a92af255c62f548b8aa22cd2a3ec2470b0e1f5ca3e884b170151f63de91a917cb10541218be48faf00e46d187d7070934d61238bef0b0e00e41c287c70ef6255c6324c598c721c7261bcbef1a9e351c99d8c26904b00dc3dd44158aa6153c03785c108291f462a9854f0aa22da41d68b4e887f316410e8ba2875709ec1e583e307e20e4c5d1427b97aa10fc2cd87d104f636741f88bce84f709ec1d587999b120fbc5e443ab84f60f2c2b583ab0f3235dc24183948f330f2c1ca80171792494c1ec84d91a750eae13d8c850ad6160c2a98551072230dc21c84351806364401b87990da235dc69a87730ef21dd4399874b104a4744a2085e50bc6131c2b084771872022c9c5800b075634ea69acb99253a30e41509388986f35542de8d35081909ee1f8827b171a2ebc20691a9107230da13dc3ed07e20f5c1e58567291651f41ca801317522efc13d8bb8a8fb159c2b58ba9291a105ca3e548d87822efc26c8bb8a8fb2efca3e8bb8a9170fc42418799291610d45e1548b87960e5263fc21d18fd521e2a9840d08f21fac3ec54858c5a154c36884790fd620ec2f154838c361332a3bc72b28db1a2435247d18fa251b421f5475803a048aa37c54f28dd51c699d8c3e89f3154427c4cad842232b2a37c4b90a6551b62cd8583198a518e645821d179d511623d943f81b62f3a8ebc4611b3d33162a9862d182711e43f587f1107620dc2f085610b711f4621f8bd50fa2300c2cd8c8518263674662929d17320a841598c3919ce01143ef4cc58aa61de43f8847b01b62f22609cd9d02f233143bc874b1825331601b91da9827304c5e448118a9e)) (q (ReplayFast.packedGroup 6 0x100425383b5076635dc24a84930a1616042148029008a5184619487b8756100c1c3481190f636223fcc53b16491e6629d9110870f154c1c38799161d0e1e33883ab04f615341c3837d0ff2124c3cc88bf0b4e236c27083b91652160421191ab03720714291871d160a204460e872d2129236e2d3846708da108c0df944f0b010f3646d8d19079a34ca46dc3d507c2342a3ccc3ab07461e623fcc3ab074636242a88b1907de0e8c5e447f5882e2cd2244c4891a320f945df448987de0f845d143878aa20e1c1d1827b17aa1fd45ad43878ce20eac3e883870e261096386845f26ca13a21c3c67117f206fc8d5842502760eac3e883bb06f20e8c13d8bd51aee1fd424487f90f862ff41d18bd511b6348c45f8593070e00ac0144bfd882e0e4a5fcc3ab17012fb60dc84610a491f4627384e5037e1c4c23646718ce20eac13d87d117a92f7e0eb92148fa3153c2a88b6916be1a2427289af0fa22c6c27b8d6d096212d468c87ed18612ebea10858097031a2427448db87560e8c6c483e11a45234627b8bbe90f712f469147ef8e0a1a92338c54f0ce22c6c1d583a3135e2d7c27b8d888ce3153c1d5827b1672153c2a98b4f0fa215445b488d706fa2f6c3389189071a0fea338d44f23de1c4c34684670cbb10642c043ab8aa6153c2a883ab0cba2da45a7867109b2119c81e861b12862dbc23b87ee8ce30eac2a9854f0cba2d3c2a88b690ce20e8c13d8bd5101a1f443facd77096212d43fa480d88ce11a438987cf837e13b232ec3ab07462f54468880d0cba1f3c23384690e1a06e4292465d91a20eac46d84670756234446d8b1106fa09ec32e853917f221ea46dc80d079619c41d18bd507ee348c5e485930986519c6c8487b8aa2236c588465d901a234433883ab07462f542a884fd16da197c32e8a7b10f60fdc6918b810986364243dc61b08d640f46778270901b23441d5827b0aa221ec5ef837d17da20345b688dd175d203646883ab10f62f7c5f6837d04f62034588853929162fe64628bae901b2f7c33883a304f62f542a884d9166a14e44064bed8aa246ac23381b909b22db460e8b3497bf21ec46883ab04f62fb4599837917be46ac5a181b911ba1af42924bdf91a20eac43d899d17be2c8429c8b0497bf0eac3868525116a234443d8bed16660eec4ce8bd917f211dc5fe8539129223745ef4bfd8c36152c5008ac5153a054c19e8a6c97f30eac468861b10f626745b9853916792fb64ce855116da236e29c8b3490f713fc1d5887b17b209ec4688bed16660de446d8b43114e23141a0853b110d236e1d5887b17b21c3445a88db17df27ec1a08abe91b723441d58bed10f62f64599870d116a2fbc366854b0a4a0eec23b88db17be2fd64538341110d2f7e0b78173035a0de45ef802897df186c56b83411429236e47c8341122521ee13d83ab11a20df427f84d90926119c81e861b0b4e22fc43d847711b52fb64ce8b1109b213fa588c46708d21c34990499d8a3a147c386932291a30e8c13d8bd50aa615445a584fd133a154c2a88b4b09fa2c3c1d188d109b2255c2a98551169619c44d284fd074609ec1c99195008a14ec503810f187123462a988d116ae0eac588853b140e2f641a08aca97cb318c94e4bd982ea4afa588c553164923462a983a304f62f544688539164923462a8855316222d2a338c54f16be154c5a3827b07562ea4338846706f2233c5a146718c361c34389827b07562ea45ec88cf162623445b185a708ee124c596893b1a4a149432c80c7077606b40b9867117bf028490a4bd98aa6153c5a388cf16be23441d68b431a4a2ebe24985a6975315445ad4b8d863647ea5c0c3cb07462f543e78d2328ce2f225a1c467235613641dc81b916521492599cd2508cd2ca636086c50b01203e30d91aa8757203c1d583a317aa36445948d2309862cb2594c3ab07463644407827b17aa2cb43e484c7008a30e2593c595095a1b5416293be901f15442a9880f082e2d2c407841707560e8c13d8bd5162313f44cec553101a2d1a4abcd3b079a348a410c0c708d9203e1d587bf074609ec5ea854f09fa2d7c406cd910986131c3facd2318721fb602291948f7f153c2a88b688757153c2a883ab0f7e2da42a985510fd91f3e1e583f71792348c6bb80330b2649123dfd48b07571efc1d587cf074610d469147dd8e26117c27647cf8f7e1f3c26c854f0fba1fbe27e8b1a8fbb0f341f28ba88f9f1efc1d18bd50fba51923dfcbd507461efc28587cf0fbb12c46bb47cf97aa1efc596850b0aa610ec29c8417168e2d5c25886d31af51efe5ea85530f7e10d421d8539082e34a43698b568f9b006401381228f9700546c247bf97aa09ec1d1850b165a348c93f8d77096a30e21d5c54f16710e8e5ea83a30b0e0eac662447b84aa32921d5c47b17aa0e8c1d5945c8a63099c652447b8f961efc23d83a317aa161c13d83f7237e0e4c8ca843500560114594853107e22ebc5c38b8d18c62e623e5c7cb0f9a31fc5e147cd8f7e11ec1fb83a30c5a2f5413d85530f9a0fc410e84790fde208ca2084c7232a011460647cd8f7e11ec1fb827b17aa1f342639195008a2e1a3e6cbd5074618b436894411046315a3e5cbd507460eac68e945d17aa52141d147bf8f7e0f5c1f88ba88f7f2f541d185318b0e331223dcbd5074618b42c3855308f60fb4609447b977e) (q (ReplayFast.packedGroup 6 0x1fd62cc86088fb70c6416f47d1875a1f423ecc6490c962d82182c17517b2127418243ab82ea0c163648330838307042a889ad0382153c2a88b6904f61f6450883ab14f6044c3ed8b6d180a4bdc5ba83048fb715440e0827b075629ec3ec8a110a9e2da419f8ad30d92306459a43ab8aa21f6450888d311aa19dc33a866f285e169c57c855111a623542a78b69075650e23ecc55111a623542a78b690fb229ec33b86750cde2db42d3834115a60eae1d58cc28fb315443ec8af906b6043c0bc82a1024a0c141a48b6c860b154446988d50a9e2da42a686bd28b2515438e8aa30d320c1460d47d9821e05e42a888d311aa153c5b4854d06c61f645b686bd28b219d453d8125061e2dd460d86990e391f661a48347068222b452a88ab156219dc3378cc30b4e0eae11d943323d907060e081bf038a031c1d5827b0a9e153446c88d712861a243eb8b1b08ee2ce45b7861b287a1c7431e85990b8a16041dc8491086e119a3ebc68909fa47ba1e6c5990c790eae1d581c1079a1a2421446718e1613845f64429818e07140df854d0e3a10a41bc83b9075a09ec4628b290b3218f4271ca9d160910a6276851708cd103613d859d0c5a19c469143cd8756105c23383b9075a0de40e081b9183a07142a6827b287a06fc0d8868923da1c743628799079a13a428684490b3210a42c043cd882e1364350899d0a7647ec89443ab838206fc0dc827b0e261c34311861f08ca13ac276837d0c9613f43cc8491160a22fc60c8c1d0b0227ec5908677069229920e0c1c109fa103432381c104f6153427184d909ba0eac8d58417160a231420787d716f2348ca1e83cd0c7a34a43168b3c8faf15341f18d7716fa12ac38e85111b210eae206870d0382138c26c845f0a4a05bc0b981ad17b2267445a861b0c3e0eec1bc864704f61f5c29c87db0fea00a43ec8799008a091433783ab07e226cc4e68b868feb2fd446e47d98fb60de43ec80288fb72fbc59047d984f61a8420a80ad089a16648fd92ad0c9a0eac8e5932f15f91f5e46294590a95138e13d8469082e2c14248840f8b3a0e4a206c40d081e46ac23483ad09c51e662ce919500321602271c61b0c3e09ec2a788d716362dbc95684770b3a166459c926b1285103e0e084fd081a191c0e0827b0a9e138c20784d909222c6a207c40d081e0702323c623077211b2248c95707c60f5c68544258312048a207c37b04f6153c35089af11ae2c6c207846d0772138c59c84190b0219dc53e8311082b340c1f18cf0881f2c6c46b837b0c46117c2d384e3149a19dc6908aa5060a29f2206c1c104f6153c2a6864d081a13f458d866f0d4229f48e589af154a0c145bb8d03287a0f5c22f8cf2881b153c8d584690c360eb458d854f07562dba122c27b0c96193431f8244875709ec325864d0c7e091431683e307e22f3c2078cd307561032207c64b0ad646541c98441177201145e184af170d10362a785511a1e34545f580f30922465c6d143ab8a9e154412087351a1e345465b80f30922465c20a42458a9e15446aa8ce71aee03cc24887f70fb6103420a8da3048a36720e0c27b0aa6153c2a883ab03821c4c31384250c7e193432587d109d20eb422f81b7163626bc27b8d4b1ada337c07984910fee1f6c20a840f197e01a47da44258e26354430f827b19f20eb422f84250b3a465400c92ac884b186c13d854f0c8e169c2cc8425091219c46b88b1c83830eac13d854f0a9a46ac23681c1075a0ee427184891635191e2a784891179138e1bd859d232a0e4c00c865c892710ec5d744259a52363425f84a5187e48ec6bd43cd86f6166463943ab879a46ac2368417075a10941c983aa838350f432581c0875711b41dc83ad2356108c20b837b04f6153424984e30b020eac0e0c647038213a2271c489116d124e1bd864b118a1602212c27b0b3a166431e84250926346469183ed0c5a2c7a249c799160910966948d8d094a12dc6bd850b1b290f3613d842509261674271841708be0f341fc8b04892709ec212864b0e26354430f862309261602271c27b0b3a138c3388d0f1a32348c1f6862d290d19c63cc8671081a3554632862d280d1e661f183e11b1119c68d487bd0fb21fac4bb8bff1909138e13d85990b3a160c6ac8d291b1a36741f184bf096e1f5c61f8d952676301a212c713084a1f42249c70d092606dc462841709c611a2249c0190e2647bc8ca8429891222fa1d5cb290e3a46ac34684230b010e8e382870328550e1e2b885750772236a13dc3ab07462f543cc881108520e1c2a887f504f610a41d58551174509ee2148671075609ec2a8837d092610a41c385510fe9124e5ad8493119e236a3ccc3ab08520e1c3cc887a97471f445ad487b8aa210043fac3ad16b51e665d18bd504f60eac33884290fea0e1c1d187991b12130461c479990f60ddc2a8804501f61f243cc8b11075a0ec4469802916524caa3ccc0450f312e8e5ea83a317460eac1d18d8890f7105c3e4804528c230cc285887b098212d46b6487b9862129c61647f586ee10a41c38671075609ec2a885710aea0ebc31188db0fea119a214c55304f60e8c1d5887b08522d1c5ea8d891792355425c84c11b2230e48df8da11806367406d802d28512e8e2538d768853154c2148b46963305bc014442990f6154c46588c90aa22d2c1c3867107560e8c13d8bd51b12) (ReplayFast.packedGroup 6 0x1cb416f47db8e5a1f6a430c16b0a7a47e4123819a907707dc05a860f10ba4b1407048178cea1aa2402c3190ff31a2c35547f78a1a1262312c5910c491fae9048a4c82ab05543f4c1d326211efe2e384308ed7336c0e4474783d60922398c44b2832114a397d20926f20b5232ec3e30cb9164e2c785890b26456a37dc58927ed1bde01c922a8ce300dc8e38747010d1976398808c8c4b00dc5f245dd83d6503a2a9d1b7230515462e382488a9b2e4c6528cce8a671a2c17d44f9850e0bda248d2f90329023e01a817d011d122e1ae835f05960a5a244c1d303aa23a220ac415190111e6977939488474c7c4254415978a02ea206c40d1e6212c4795440d899212cc84543cd8b364e9a1d2c439008602c21c3c52902c50dee031815084f74d0c0b4924d0bba0662106c817100907061b086250e39069e0eb80a3033506960578452809308342a88553034a2d2c27e8689034e281c13d80491b0e19bc5ab834914e501262a981a5168e08342a88b4b09fa1a240e083b3034e281c02488cb1192153c5a7827b0a9a16044d2810f06f62dd461c838716ae487443085c316aa18b461f438786822b2c11d8cc286f7281c092867505a22d5c355872d06f505ce0b98b18841b07040d2820d0aa62c3c24491670aa22d2c13d86a1199e10544d2830b153d08360d281c122ce154c0d38a07009215445a5854f169e15348ca801300860f145a28691041a480c109838723da1c7456586bd06822d5a1c3c69f04f508360d281c1009246540098b4504f6103c4a3872b1b3507060d28553134a06942a981c1161e069c5038049168e12440879195008a308c1ec8b868383069420085510aa613f45a541a7834a154c2a78b4f0ff209ec0d285530a9e2d3c2a88b4b1192232c02481c1034e08341c383a3a32a01140ce43879192232c3ec841d0b021a441c683b309fa506a106c41d0fb2010c04d9189232a13f464841c1834a154c59281c104f606942a9854f169e0124229820d1596067436487d902d60cc416786070cf508362a981a50a9e2d3c0b5819b03b22bb419d860716ad070605781a78aa6069459240498aa6069446588c90aa22d2c2a78b4f04f6160c2ce8599034e0f2c0e0820d164a114c20f80491b3a36546948c8b17fe1ef43e387c30e661dec41184f91a820ed41c38179015614cc01484ab092a35ea1c3cd29007e154c50385530a9e0e8c5a74049834a154c2a78b4f04f616642ce820d164a114c0d383cb0b0601243168c851a4600fc5ff87c70ef60e1c50383a38482471c661833d15950e1e0578b24809307040d285530a9e2d3c13d85990b3a0834592841f08a6069c1e588cb119215445a58b5508f21fa43f5873310760e1c05583a316c212540148049076a0e94685940718bd0e8e380870d07990e1e2a98b55070e09b457643878aa6281c1a385e2841b06942a9854f169e2c9429d8539140e08345ab837b868e2bb2106c1a50aa609ec2cc859d034e0f2c0e0826d16aa153c5a7850b0ace09945168cff06f618b46bb8c851952348c0fb820d09162a7c6818c39062a04921bdcd9d195a322a0e0c27b0b3216740d285530a9e2d3c5928449089a14ec29c8a0716ae0d043388aca834f09ec2ce81a50aa6517c58741a583821c0432e87f70f7e0e8c1bd88ab034a1c9c3978b05183242520d2c7f706f622ac0e087bf074619740d28417160906963fb837b115607043df83a3163e09ec2cc859d0cba1c14380865b0df6069c0d286f7264e46ac29386e3160a2c4c20680c7164230642268d8d0db234a445b808510ce12fc3b5818486f71fdc0e087030f7e35441d1865d06f61c141c3887b117a23142c084232356031c27148bd8e56070243dc7f703821efc1d1865d06f61c14380827b2652105c60c86e3235619ec39581b9018e1cb443d8b1316c611dc49d487b83821c0413d887b059e0cc4894487b8fee07043df83a3116e21ec40848b793f622b650a847711f121ee3fb81c10f7e0e8c087909518620fb461c4811933226cc23b88e88f7f19740e0870104f61544a45932918321b8c5088b6d0e5a0d1c57c465d83821efc1bd870504f6153c46c88d70d3a1caca168b6f163622ac23b8b391286031c323865d23550dee1bd827b0c9615ac0e087050e06153c2a88b69048a0eb458d87f709d206fc4d791ab1022153c4688b5e9023153c03184891286457494f47f783821a7413d442987ee103a1bdc1c104f61c04382864b0852105c1bd948a8853119c5f691aa86f7070413d864b0e0a1c043818245075a2fb48d584170d3a09ec2078489160909163e7846c838309ec0e087f706f619243258429101a0eb4a328bed2356186c5898b630b6e0912214c1c10a9e20445af437d821a29d21bdc7f7038222b41bd837d119e21ec2d38b430846105c2c086910852191a43dc1c110f622b445b8417165922de13d85990b3a2cb429d8539089a282c5b28341159e19c61208cc286fb1fdc0e0827b06fa1674455930916250df63fb88ad06f607042a688cf0ce10dee1be837b06f22cca338c5a7070e236c5948581084646ac0e286710e3922b60e0946490f707042a7887b16bd22ae13d859d091121ee3fb81c104f620444ce8b1106fa192c27083ad077213644678b1310f64c948d586c5165210a43cc8599089121ee13d861f0f321222408c41703822cb23fbc1c11751)))) (q (q (ReplayFast.packedGroup 6 0x14b41a48b8d03da07ac1968169110a175c3698249030a02e468a80a71151061668c831f0afe07b401381e903d63dc48009009201e16449d89003007e1e5c24f90068173222c0f585d70492346418f81e901723e047c393b11eee163c0ad8f79245e22a442f91a324d620e47bd8c6310f1056e1bb857f0ada15ec2ba815a81730ddc2df81eb0bae09240428d19063e15fc0f6856d0af607a42ba85910172405c80e93b12022209c3b991a3245e404c0adc43d175d02e668c888b115e153c0f681eb065a056c19786af063e177444f8507103e1adc0c2878301720d5c440489f8c8a2b343cb4885913e0d1c4424b8d83da07a40f5832f065a1c2c67b488b91ba222c44cc7cd1131222e0f681eb067e0d244538c5f110d1f36a1781ed06361f341694873862e07b40f48c648bbb231443982650bb90a9e7cd8fa9054e3c0a2eec88b10e6177445888c1910e0ce4453488b83d602bc44582490c0e22c4449c8a706762372448c1d306262302308c1d50e461842447c1d526b517760f681eb065a0cbc0dc870d0bb922366168dad1b5522260df826291070c4ca13420d81a2189c2ee4163841a058a439c88910e6220a444c88911221d1e05785ff0e8d21ce4498d3b111a21cc19c888e912721cc449888e911321cc44788891127224c1a3833b11062234445c1ed03d6317a444c1eb111634d4444488b90e609c2444c2490c0e224243ec31903da07a417c82f70e06337a439c87d1a8221cc18c888a90e72e344468d4f111209ac439806103da07a413a8d471bee08447154d4f863635065c6888d03da353c44482d31aa2224c1a08d409aa3307c3e64d4f971a223419e833f1106307c4494d4b83a201840a74d4790e607b443e80611bb93506a178882971b07b40f58d41065a06b41978701171935060f681eb18be220c44492650692224a68cc1751a3134ee0f681eb24c934d605382671121309e3858703184e0cc2699c4d9196534c610b821d1efd34be1bb872b250934a634b869d0e3930de0c98c3180ee4ae2546cb2113f614b458d47ef8e261fba438c6870b650f565468871186230da1e7cca107aa34a41f083cf1ca928161a28a049a5b085c7be43d59a52390c1ea8e469a530f741f783e921a9349625e84a721e9348e25c84b7094643e268ec52b0a5e2dc252dc34114b5073e0e781cd123134660f681eb0d920cd268ac1cf039a21e2687c5250a3e1af42a54c1398260d141a18a0e982729e41a389c691831c8c6a9437786ee304c4604d0b99120652308c61126b5342627684fe9a071c8c0aa4cff83a64a544164cf3a77a4f5265fc72b0d490de63418cbe86ef0ddc1bc83fc99e3115c7ea4ce78e4a4aa266fc1af23f5336e38686ec99a70fac82f47ff8d160bf23c5c7ff0f153326120934a998b074c9ad4cbf890229da65bce4d1cb20f447444cad850a0b4a654c1ad0665322e196832f035a1c048fd4c85815e0672640c4a921e931fe2518f3c81e719140794c7980c220ea118c06d0b8208c2639c1bd0e39319634582f881e703cc141c3210506462c9174c6388ea477a62fc1690659315e87984af1e7d2f9616282c31ecd279e5f289e6987f163c2f091d3109530e60e9831326b530de7b384b3229130ce38586ea986313bc8b547fd89fe1ff42764c2da7fa08747614c27835a47ea611cd610dae15ca60fc1d906d930764a39304983706dc0d7819898270de41bb8932981b451c87d84b122a5301e1ef90d89807186c2334bfd81a245925fcc2850a652fd61628f9c97df0c64345835f05f60be40e1813d27b61c725f6c65309312fae27e947697cb0d1c42449e79092279c9cc4bd58a5e28025e7d0bb056e3f925e4c6bd093d233e5e482c5119d2f265e48f0f055e3be25e4c2ad058e3e925e2c71d0a2e23525e1c6e50dbe1c725dfc43b23552ee633b86a8975305c48cd4ba39eb212cc8984b878a7210ca5bec72509fe1aaa5bcc50d0d952aee1bc83b315762e025bbc5c30b8a1c725bacda71a612da62cc8b678c9619ea4bac6050be616024afc9cd12be04544ba4af5941a2bd41a38b6696ab1a2c56dc7250d55286633b859e93e311ac2a949e593e228644f2834715b5286619c8a18825714e409547c18f8247442f14b4f9f7a3f9c2598f06968b04ec5c04b198c96127a11ed3c700fa08f458c81c896871c4c38286aa884f032c2134b33a7ca4d4c7e185851f812c7633686730b012c660a093c4900b1cb4402498393260cfc4c14ab786922ada587c72917392ac67a284b91e812a8e01c8384953f4a5c2f14a558d160bfa4edcf0b055a3e824e8c03d070926fe04c87ca933b092c6524977864227441184427884e46aa4abc43b274d211e30d90dc8db31c94375870b0909120e1ca8483072518be36c88470c5d236e34a8d0891b308ec36383348aa7154c94448d78b9e144421848d58c9e127a469c59d0cf52346285849e919f0b0c1558f3081bb4a8406e48cba48e472a429c5690aee19ea424c9bf13ce27cc4ed47e5815e066a3dbc44324fd1ed603688528c671edc3f284750c1a02dc96680b708ea1edc3da87551092037c31980850bae113a464c55725cd22fe328829e917b15ac304438984b647fa0d1d34306621b0c33d40e38b2e0e2206ec0dd0346038a1abc357025e1d0a22dc0b724ba116a45bc6c31ab922ae35f922c90f7159c2b8867a90cf) (q (ReplayFast.packedGroup 6 0x87405d41218c820482476c00f011d1f9648b88ed1249104620882a1037a10543f28b8f17360b0c5c480f92722254e0448b828fcb02ec3f2895319260b0c2088ced188a03e415081bd082a4e440448c0892a7104415081bd082a0b141638c51181e03e4044939117c1227e36988c688230a8415682ab037a1054208808914be2f823f2c21727f51ce6188830d13150e0e190889e823703c401e811b246e0e0a387c0db0845184e320864318ea45bc628455792a627fa0e1c1f50e72085c5c741bd837a149c38787070dde070c30381bd837a184c2ab8b648c27155468e86130a52285a309c5551a3a284a2abc1bd141615545a941bd8386149c0da81bd0fc909d623a8b468387149c38781b5037a070c5628275184e33240cd42758e1e1c1c0de924f04861bba0e1cc6314da09d40e1892e84eb09ac13a41c38ab22c9405b81c3145609941348ae7167a1c8c23a88831341070e6318a6d038609b413ac33715cd070e18f827518c629b42aa8b390ab22c940e18715167a11d46af85031a8a02fc215842d03ea15dc010829d18e6336213acc6314da1564592870f22de31b4562855715ce09ac136892f167a11d466c82750c262a6a2abcc6314da149c38787070aae15541a28b3f28161bb2636c70f037a0cc2631cc6318d931ce17f918498db155462ccc591671318e2938f4698b32cfc2948b2c984f15545d5cb3f167214b4500404b809601345d54b1d963a2a025fcc3950726004c2b383c492a744344f44951997a254419d895294ef1a0c53b4bef862a309c6c782fb0e02337a300c72d19be14ca2fbc63b18b117ae2f585f70b0117be2f7860111092ed633b866f0b012ebe6528b92971b03e416781268cd3190c2c686d30b7e19a442891a30f2625da59bccc3053d0036006813b09cd2ca60cf8bd8963b272c2968a7c961b3d8c8b08f4094ab4ee48d4919293e7015c59b49e782ea1b246b2497582ea1b249b0849d0661249e3cf910e91bb033c01441578352055a462c0a901321e5a460c0a5189122ce3258cd124ad0466652846b22cd00362728b930d1a0a6a000c001001a0462458c26927b122be35e86ea9153232c8b38cce914f1c4c38286a6812f025c07448a5808a4e22451c5a9282d058e0b1837886ef0ddc58e48a186ee25d244ec37724211e661bb879891330ddc594417386ee05ca248c377092122561bb92f891270ddc8dd488b86ee5092443c377251522161bb943291030ddca1d487f86ee4b0243ec37728b121e61bb92bc82b30ddc0ac487786ee4bf22d3c3770b4d21d61bb935e90c30ddc9ab462186ee188242fc377257520fe1bb927c8de70ddc37947f786ee48723e6c37723711eee1bb92048f6f0ddc90047a186ee461a3cbc377231100a61bb80288b030ddc2c04027804e006409347918e4e4c3a3c1c9271bdd1d1e7c993c31bb504ce099844c8df7148439846b78c7218ec357c1bb18e51a060f681e914a919fe25c8d248c5f0d8c4f346138e5a2fba2bfcb0d160915d60ea94528a9f13f4a164227844e3812284c31717f113e632987f6892f165c37d43a580ee0e92245c13909f10f3621b83cc884f05bc24b43578d0a361a191c61f084d0b8e07c848a809301245da42e18092359a118c04918d908a61bb824b0bba4a1a113c2192049077e26093ac83570cdc4f941a1819e4782099c4530a7610ca05cc133017207ac11880a30492181c4624135818e46aa099c133118a1d1c11841338a1204cc2ee81ed03d602e4932823103b21ca412592ed114904ce28487cd046214241ab8133026a1f6c45141358bba07b40f48134826714241ab85dd03da07a4099887d10ee04d613a81f71ee6406410e8df682671774118824b017214240ec872906ae4bb411880b90e52076443081330fb62282099c3770bba02d42bf85750ada15ec5d780b90462307c1808275034209d42ee835903da077c0f481eb03ee308464a90011ee6404c3c687910452089c19181f103de0dcc3cf81ab05c604d409986810cfe487a0d0c5dd016a02e41188c1f060206840fb8c210f420b821abc5dd10ea02d444e80b90462142460f830110fa0d5c44a45098bba124e125827086af30843c6879f0bba07dc43f83570642443a1abc5dd03d207ac0fb80611be908c60f681eb0172499411888b103da07ac05c9265118108c64538887067a226205cc0b91126222c45841a782d614ec0d340b9817223720c2d22f234620fa05cc1ed03d60cb40b480b9110d056e01c93948173177444581ed03d60cb40b48b8d110a07dc19786af1a320c7c0f48347069222bc29680b902b609240c2823109263dc47bc8ea1245e22a43c284410e963ddc01c835689270d240f681e903d6142475c8eb71d7a124c2e0806f23461e0c3b98e95104e368475d4509868e0d242ee8037115217fc1ab88b30e96183c38f87790fce1eec317449383d207ac75b922f1d790d5e2ee824b03d207ac2ff827101aa4f7c045806d200908c61bb857f0ada15ec2ba8492830b07ac1a38d19115e14b41a485dd03da0cb40b48b8d110a07dc18f81e920123e04760806b006e06143b9877923461d2c11892490a12184c40d878f10ba022a0c2c1e91f023b043f3904282b7091c68c831f03da15b40f481eb1f0a406c806904502b640dc2e0806f245e1e0c8d18f1d0ee61edc4139030817334644458347115e) (ReplayFast.packedGroup 6 0x3df671d90cd043a3eb27bcc0a51d37322474d4f77919a2ed2750cc89240648547504f71836a048a59ccb39165a14ac5004f6b80360f2254bca97144d1c6638c944f0b013d9e34885b29b1b1a446c64f618a8a1cc27a8c35d01c53d1e05c83770dd502ee0258e4301753d16393863d0e1a4f5a7a0c71b0c793cf69c38f359e6a0fc41f2909e98871c0c6214f359c5e0f8c71e4f31836a356a795d3f51bc93c761f88de29d230f5c1ec8dee907b394474884b11cf9115e7bf8fc91fa601be2e0806f08ae4fa441e4a9783ee2a5a776c0b900513ba63218fe49daf0c9c6a84ec38a8622bc2a54ec19fe6087c6f54397840a080c2b383969d7b25444b04cc98de6155416c42bd99920af415f8f589d771a4c17d49b7808a504a4b1c69305fd252e4db894b022a258a6cdc35d028a06f46cd4eb9910a1a92653c6c9194d3ade46686ca9aab006c6aa4ea180960f224e6d1cb196526a620d91aa92bf27344af89a8931f1cb44c74e9f9706080a74dc1d7032d3a5e9f8829a9d2b1a4c0a24e5d862e2ed435343358e020cd2721ce4307f939663f78b43176a0c72721c40309fa4372673c68b062e339a707c7250cc138160e482089bef0bc40a2400d833e00326fac4c513e5369e4f984c924e5368e08380289b3b17146cdc6c30b01365646486910b0136466c58af29b1f13cc49f4d8d876616ca6c5c99109e62be26c4c52915f5361e1b088a3241935f644c8d7c896712cc2648ee89b0b10549294d839d2e3a7c2588e9a9af712fc26084bb220535de45183c49ae338d485b83df214535b679a90cf096a42fa349c6930d1e16026b3c8991acb05cc2914d5f83820dda6aec5cf0289356634c869f0289355601081429aa715548bf4d518d361a8c0a24d4f81721edc68a4d3d80f2034a660c79716b1024666080911ca20f4472e4cd39a7a353c6698e0e9a9f0f441e98e189a8f1cac5da8d45910a1a9a6a0ceed1b163b5a69dd1ab22ce24ca69ac5b30f6d34a668a870b19cd349635f8d149a3307d4004855505ea23342c046ad83ea002407187a10d59345633a8d118e4a1baa67dc1b919ef06c40cc4ced8e161c043534cdf83fe00a266eccdd19be37841f88fc099bf0f8c1f28dee99b306440c580e28b4b16948f6854099930af47814cbd851600a214ac2950b01328e8c183fc992b22140e1420b8392082a647cc8f0d5216644424b6781f200a2481c0e701ca038a470c59d16cd237e4818c9511c2045446f4c95821e044c475490391ca240c08688f29927490c9ef4c8d8f2e13b263ac083005131ce44c851c98df060436b89ce98db1c3432c8620988300d43ae874b18810b0607e8142857b0af41608fe498cf1b5c36a914498c74d849ec4c618aaa0a6a60bca2515da305c5494c5b88e22dca62ac471140d31465328a7308e229fa622c4f516d910ce2e784328a37146c3574c278dae178a608d12b21024194079911c981f3f8c36b8fde98132d5c239894897df2264291432b865608fa5f0c6bd02ed2f5e0368074883f05cc20f808285630ac415e82a51e510ac679982b120e92f467ef817f1d552f167528fad02fe3bea5e1cf511fba0ac4840417182e22eee0b6802880ff01fc2184bb78272041a5d8c87501d12e966619208973f01840e883132586223a5cdc28517dd2e5e93185c908992e3e1fb8d32971308a41314b8380aa01440714b778372481c8bc861f08d92dd6082865710d91c3e019870e9647096c0714aef8042049a328c651030e038a4f9c9f315de3d842618f3c95df12ac2568f4493e74ddc7b549ab80fa038a4c7c68b1945262e05b860d243125660ec929292a710bc21685cf0a4109861308f2c926b1a2427e86aa828f051c49a814d02923bea49acddf029636fa0a3c1471bd5012e02589f29147012c45145f7809617da490c04b1a51245e025944c847b012c11e48d580962dd2466c04b16ed22fe0258bc490cb012c46a481d80962f0a3b5c04b0ed51fee025930a8fef012c45f41c18096070238ec04b26f51c6602594488e2b012c43247078096369a327c04b0c9d1bce025943c8d5b012c82b466180965152328c04b2365184e025898e8b4b012c356455980961fea2aac04b0ca11176025934c882b012c9a7441180964bd2204c04b25c50726025925e838f012c37941c380961fda0dec04b23e106d60259198828b012c38e40e38096072205dc04b13e60f12044c26f0afd01d694e80372739012e03a91dd037a105438c81c70e0e06d42ac87150096038c5c78be1028a316c49a8959017602246308c670212070c6468c6f01d218f460841458096038c5f08b8f0e2a262c20886a10176022464983eb0c26132490940e3922e012c20881bd082a2e0c0a2810901c62e944ac8bb103862f443128bb6838706f4466841481c705140258b830822070c22e80e2828b254c025c14500962eda0e1c4c909662f5c67d8bba828b012c2d280ba8097012c0e18bb118ce06f420a881d1a220f940de8415103a070c6888597006610440a241c3837a10542aa85590811012e0de8415103a02ec0e18b8f0096316a0e1c58b0cc22c8c01f83850f7a08740e191a91356115c9e98241172d11763e3877b104d012e591845d17f6012c3de8733043a070c577892080eb01d405d4b5384aa092238ac7070e2a02ec3528075838601d252fc443235d262e62a8b9f122f))) (q (ReplayFast.packedGroup 6 0x4eca9fac4a709823c129f8d3f122a212a47b753f1894e13047af4f17894e130478b53e9817232fc623902b8d0a1a1c43c41598bfa056431e4457a0564b1c22b4487a58e121a9f2d0ed258e3f7a9ebcb73129211d45ab53c596da13cc4da53c38e1a098a9dfc4fd17254ef65d48028a7733f9c78384b51fe9284650884f312b94eb627e941ea73b1c840aa4ee99dd23e6a9ccd2c71fb612c47f253919e2a3d541088f02a0cf44b4833911f01e6420a4c6c98d03854e365728b31068a29aa9c3c8470c794dde9bb8b2c940b281452889c5068e29c29bdc6cb1ab14aa695d85a92089438e1578f98a0fb17c49545033a066441c1088fc4940b2814575834913d528161a18a04a0b741f487990e301e6416a9bbcb3509e626829b4c71f16c94d9631390dca1c31d7c2354487a1e2438482c84871e754d867ef8f53223e419c243913ea6bf0ebc20c8580998306dc6605357916209229a9c46b2511187e23488210c3e14da9a7c1730a49463e161882693e327c46524df5853a35d438a4da781fa463a4f9cda713e6131c6fa528b8d161a925f8d28b16c526360fe887092e326344b848d197e215dc468451b8a3643524b8c971062629429a6d0db0c9a3d4608080fd1ea20a624bcc5cb08610c0e188830d060625e299dc7ff05354cbe39286a6a65307f44505327932e298408689f8931b0c44186898ca0331ca480c53258cf635766ba86f28b97172c6ae519fa33e26ca991c5a71041173e2e585cf1aa14c86285849a93ab2754582531f94fe516c482529383ae4a4a87cc2af058a3e6a39cc73921f2293a98bc8530fe94c4636e9280a61f1984702530b86ae188482253098172070a97ec4f314f54be62348467269206c40df9190a5eb1d8c6a552e78ba217346ac52e38cc20c72966c311134d2e161af868b11991c662b38b848c6f18dc38c52c58c063512961c7251a894b0639286eca57f11b42f34e9586be3a5295ec89518e93b8e771817d1ea52606189830713014aee1ab889ca553180c82246c58e4a3ae2216cdc3085e10b43628d5882a7054c40e52a18a7a067294bc68b10c12e5e2b785690aee2e5a52dca5b13414a569a485e698b7316c5ab528b936613cc5b5528782a616cc0e14b25925e2c9423a8b3ca50b05a488652818e161c04352525fa4be4f6293ec75f07564f62939c7130e1a19642d34c4182fa310292fc3ab13454976255914898ab27ec62a8a1495570d1c55550458e4a4112507c9e1141e0cec4f6524996c609d449d5247836606527bbc69f1eed491687d92c71fe1490e23a8aca8afb15f493488a0a47f43ac9638fdca46f169c236522f8f520d2a915c70d08d9487e385870d0b65487628b850d0895486691981c8a4271a4c43f5211a36e48245d74a0394062d041a38ae8917b15dc45e520585860aac797520185d2155486b474190521d049dc51f1858a4b1a660c1af03291c3e1f2870e8cd30abc3344bc98d722f22248c0b90921007e00f8cc09f6b164438840978182025a146c6c3051932c60218cb0891b19342464601863218022f5c0b90bd530de21e8c368d8319547da44278d82109a8f0c50b086a15a421880210ad6127a0e4c1f5039147762d7814495772aeca0f44238066108a0d1c1690345470e0b69436847b01e411e465d8b1219723b8c3730ee132be34a8cae90ef07b443b48619ac621828ddc46b1949435e2fc80b910f220fc2d94f3985120b4a6bdc2c3058a3ce214ac16d05292ac686b8d7b1561435e87d90ff098e3cfa815d05b21c640ac86b806f21d5115e7c884571fb90af615e9368951f425c79984c9217525f6547897ca32f465c8ccd199068a46e61a389ca9f3f0b141578f9ea367466c4c8831114ad466e186831312e543e6189896e9d770bec6b187a085ef3aec0f482f69beb12bc6fa90f8a333295c1a489eea32f285c57f83431501464e57b834913d921fe6b1887e8f171e2c265429581720a54199518f8202038a4f1c31312a2278a146c28d065d25f64c6830712f9445e05c8874a1eb1cac35350a3a22e43d27c0cf811325278e18990a31311199e4f1866714ae0cf455946678cce0d0c52549e393de199c4f1518b85160cb28c4d003065d461e52b8a810676292a8c2c347167d45be5b28acf06762bca8b5c6f1115e150a8b2c99109ea2be255bc95d09ea284252dc4f516690a5611d82950661290e52d8a42835706ac55b515b8f2e13a2887c3391581443603e823ea1eb2ab44f5834115d5369e9398da7250227ca86cc9c3149e0d1c53450d5882a2192851c3391d79422e73790ed07d644ea83ac68915b536566ca814499ab335414b505f9f363f6c7e780f31f19415e30e89d6a08b221475c86db0289410e5c191fea083192c16c50378da639d275bc16b1d6d40c62868540a04b04bc98b501d994a0ff280dcca50425406635e81449c03047408f80289a6338046989041041e3fca75bc1bb0d5e05a475b501783ae02940745013a6c60294644500da53e1ffa32ec0390cb938e67d590c7043a38e2804c6170c322ed4453500783ea08140e4c00903912d3631e920f169940162888540975f2ebc46d5003851a0a4418e500187be379a6b3c3b3076a359a7eac1730a3d3f0e0db80830f413f0644a876a9a57005c6954f778d323dda7dac32902020a7a630c33302da31841974f859aaa038a7c0c30b1529) (q (ReplayFast.packedGroup 6 0x3adc009801d275543e625690e8a1230b2c5d289f2a11f15cc8478f8709864f2a839cca5040a3a7c4eb85af036e06e428d84eca01f487491d4f959f3a3e5409289f29f3b3e749044f95833a4934203493d8c0607c62f88eb882cb05940f88a6c82cb0c6413283670486091c807893d119e04940cd8165024e004c101893d1f29403e0f88b2c9fcf34c4a10857283e317cc302836903e202e475c41f18c0e099413583670486091c0f84fd380264f727ceccc323a936b61028e9f0d82072261accc3266d14660ce893b00c249dc50541f186320d8c1ad81f114ea24f47ce8519024a05e40cd816b22ea059409380130056080c2b98c3519ba2c7453284fd0e3930d62b9908f1a1a51446d68c350e921d2c3d48779069620941908e2c963b3c94a238f868a33112c0ce89f3163a3a7c0818518963b4c142b9931f082e2c727cecc5f065e0cb409286c319a227ca49ecba513e60494926933083e324f4092924d03364cc40b281270026080c0f88f958ae63e447c382af09863e627c3cdf31ffa085c7c34f9185560b148498f49843a38b2792c4c309563fba0f8c9a703e2337415582c500ce38b20f8c93b03e20184789cdf3055e377249ec19d119e2e944f989a7141649dc030834912793b1678582c71ff90e067f38f911fa603cc7ce41f1858a3e540f781f11e260e043e3874d1d8a30d4807821120e53c7e16282c31e4a3d247a6806f1e3d423e9638e031e2640b441286d503061ddc7cfc7a906a53c4690282c3055608447884d95a1f2444a5facf9f1ff20aac8484a07940e0abc5fa4a07a11e0aac7fa4717942a23e423a8a068b8f1c2c38987171b2901fe2e3807e9ea33d4414d533fa692460c87e461194e6295c482861114fd4cd687e918317f94bf6467819f07aa2c4a879c4ad21e52e965d293a8a443228c2c05041a412410424f511995424cfc51750df8b321a6498b88cd255141b653a9063a5fa25ca7fbd42b1af20a5a7b5d2211fca0b1c7814f43a58e393a758c081064e08fa6d5cdab043e3ac2797d33511692e565738b9514013b6e0fa80090322062c5c18191031623521c2c3850bc12f8610281c90d7e07d4004820504063a7c0e4801b003a2f8276ac219043e3fda627c2a3056e313a3b6d0630eda3d7c2588f42993f327c88c90df07be441a6c1cf11042a3cba5eac8990a4912ce6c184b31daa3b6a4cfc02f133d2d465ea8b3e883b10745a8858088131024a328f6aa0b31edc3754cc7a0b2331c83649ab80f226aa7b5c40928a93b6607c87149a83350476c8dbb07ce36c276cc3e907e63b62578c3231ed514b64f68af10a5a2bda753cea7109636aa763c01d01a6369a666c6871d8d314e62982ab1999523e39580b90cda19cc41f863ca91b402431e502b875e0ee427f4a83a0561a9a3b7c76f06260c2c541548b875615028fbc13f23ed522626c8e5e941316fc50453fba7f62462a43c2c5214150660c992b8a3ef033c8fb50d9a8324362635c5bf18d5521603d8430870b474c1c2415981721c9c0ac4fc3837e3f0aa40c07b01c551fe2308448a8fb1c2c2d9547b839a23a2a3cc033007e377a8b2c5ed191d413e8b28ae0997b413c65e832ea8ef06e402d5475a13e38bc10e8fa6a8e309a4652546f996a458aa35c0a9013221faa34c707016128262c88a09238d519e72082c91b8d0aa63278498854b0a9415f82a91bb90a9671682a51be5519611d8580a6e70b549b982daa8c704740e3539f80b221fa75ec013078d2ade9cf8b1293272adc4fd495192a23af44c983391311513600e944ca8c31c7c4c54f819c6a0524799498193023e02a2fc1c9208550de10482628783459c1e050cba86e432aa2ecb4309990ed61da805a9d4b36bc769821d1d49516e6f2806f1bb55166281874096b31a4c17e43c1999e0f045ac85ad05f943f631394589d8f1a241e34ec19d8e3b0474183e31c953b061f883e521f90c1e71c8ec104360c1a7e4cdeb07be3f22a2cc0d104c5515696d8580a8a701dc219492f80c224baa26c01b02ee2e0aa24c01328e9511634982f88b93172439691fb170a32a665487f6a88316242c790d0a87f119c23589d6a87b27c42004d678372098a335cda7053d19966b3923a81430e34050804689e313c44d3455f8cd6157c33251bba3764a224b4d0b71c6a08747d4430784323a0a181c303287a25b41838968a87b0c4c1858a38a877169c09a4cb98a5a250a273ccb3236e460c27284e70b5e32e2a1cc54d04063294102813f289d50de15b82bb1fe950ce6d3829ca85b0a6c0cf8b4494b7296c582542b86b625640ca8df503722ddc234528fa51e152aa13c5a708cd50963fb829f0ad6486a947d28f0339464e5058af306722b3a609cc132326294aa0cd41915c60d244f453b5a69209c28b0c68b2769320633a92811a2931fe1a28b64961b458458684bb18fd2c368b08c8116194dee34f86f326f53cfe79f8f5b09563d8aa10c4b7097240ca62bd245169e4b1c62b541b895e43ca9dac62113192e865848add068e27d2507d3b5141e2e8457b5419868a0d0c4ff541795660cfc57f4ad9866e0d1456c4a699986151230ad3710c2a29a2a09cb372411503e55f833b1641501e56f8b17068e27e2900d20127fb233c5365221858a48829dad3b5141d4fee4a4833b12254fde57393b3958a0cec59f4dc38c7a483c6e15047a08e) (ReplayFast.packedGroup 6 0xca4a194d238f420bfa684c4d905512fb6376870d1a69283635e8bec91e7283423b88f29a07125c2ca858b220d213e23a884e98ff48648ff4ab195623c9463f4cdf843a112a58ec57308961fdc10e8b1c97532ea466f4ca18c9e496260cce791c52385c0798e648fef504460c467f8fee19fa63fd4471f89306687b84ad220d2b8e8878ae295ab3a2c558821d0fc92ac67fc94431f7d1f968ab91010962452a319c95100ce01843f2444b9cfe39242568e52834f4cd4138416582ca18cc0d3844b15622b548ea4af7a37a2d8256ac247033a0b8c07c824315a92ac631981651562465a225c2431832317c0d386330896059418e868b090a29e653c8ad1a8022bdc19b8ad094f3294c524833b14f130660d3863314ea303609288ce8fef348c3fb84c321e51fde691925d21fd069e22581a70c66059418e87f705d23f9a5b7c26304e12b5639292c125e61c3438a47f784861fdc56a8b5798be2cc68c38ae595b2505a56ac125119e1cc23fbc68b090918ce0d38165048e18cc3fb82cb15aa067424d4ad58596067468447f78c66112c0b2824316de1fdc56a4ac396622b9419d8ac295ab090c940832f141d265e4cb8061123d2ac63038ad5034d18ce0d3844b0c660b2c55884c3096e5032319c1a702ca090c5b78a1718be0c5c319844b1fcd18ce0d38633096e12e47e28e53043a441a319d183089605941ff8ca1281e2b820d3c1a7089605941218633063a1a2c53a8bf51f3a0bac17484e915962d5c63f8d9096af3a047f8820f207d2b2e3038b2c8c67069c0b28243048e18cc0ce82cb18be2dbc8b746718c0617c436246338896069c0b2863309372bcc24d8a0a8c674a04960449b868e2d920d3c243089619fc296816516de069c7ce9460834f091c606819d05960a845b781790486112c33f852d02ca0c0418b86711a06091c0ce80fb048614b45f892590936362c39188bd0ca6069c244935b18324fec3198b5706762b2a681d17b283e460c7f346719d023bac83890fb1fe2423403585970642423c338463783ea460c00484eb0e0618da606c243089619fc296816516de44a2296ccc3241214b233fcc0d0cfe440c252914c96df17c4301844b01721b12398c9cb0a5e2a043038a6c8a5b0cbc196865319a1112e123873122f6067422586030a5a059412186a30d364b04941870d0d7248ec6819192954b2a944a18b6f27ca26ba681d2c10d7202e43db83171a0648c488c50ed92fe26bc4c381631359424648989091286058c49f473182ca112c398831725823e5635f86669a13181c56acb390d7a4b02398c44b0c0e14b40b28243063a42449328b948d9f44b489f84b121d9112e56a82470d9e112c45e852d02ca090c18b87311a0745d40ce82e91f2a101c0eb934b278609c256ac6cf089614b40b28243063a4244121873198be4fda367c24302ca14b422587190d9e0c5c8cb46cf863a424416c944904125252225c247089645d480b86051a12112c1218165048e0674367873118be07d400481090a5a09c40fe825d09de02e418083171aa2226499b8d0315aa51865fa91869a0726d45b9894900c2340a99bca571b122fd2684c44b02ca091c36781f500120c7435194930d361a8c0ce831d023a460c0fa800922f63422847c061130d3ade0b5851e8e630b2c69346cf848e112c8ba917b033a17cc30281650172090c367869305fe0b2c7ce80f9024e0054809827121fa098c3868b610e611b3e225852d02ca090c180831d21220a84121824720261b3a56ac33b0a522b526c4cd8915fd1b3e2b98c5f04e24fec87e8eb709124c149eb86cf06760d9456b863315953ade4c88aff15da423c57e81d128c1112e29681650486091c99b8267292a07d40048ca50d461a6ca4b83171d6e080c4eb81af003a112aa4bc31d024a0ba446791b994ae46e454054958ae6285e8948cc31a3a284e50b85291425107e20f8028a66f14b40b28271266e0c5c0b28271048e090c2968605266e525412d825d06c2077484891830d461a6c16c81b522520d8419681b70895525618b909127ff44a46b3c0b9051a0cb43108d66a66f0d8405c8243063a049434586a313e63e7499b81fd04ba193c450533785fe06dc43491289b5b4ffc6d646c184ce4072296d33702ca0c5c34d852d25821af435c870d0486091c360819d22f648ec8c9d193230613b447a53e5825e2e7a8c9d17504c644665f182708d831afc8c9452d965a181434d86a3266e0c5c27781650486091c180852d05961b040fa8009223204748bd93e52927099c0eb8eb6a7cb07d400491831a1309c412e844b88960ff445f8d08a2330424a15826715eb512410146c18d821fde62f916e8d8302e43e58a0f19860cbc6ce870d10e240ac398452d8d464cdc18b82a102ca02e412182470602011c16c819d04e62bd4296918327fe4464133825d04b607746a88cc91b4e1b0459b87f701c62e0c0a1879709fa2ea420d894712662a349f25119a7fe0c5c8c18dad1262080c4eb81b10ae2072400d801d08da112c59b84328a5b06742b98a0f1986269c2968519198a099c3d9879f2231524635f8916a66f1a8c0b29337271a1bb435f945594d62b9419b8ac2a8572bcc5b2893b134e1c84a10c06102a94eae17491ff1976233a99bc1650c0e475653a911398fe2bca0b2c31b02c93ade1028e9f0406275c2d78dad0ae2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c32381250fba4f442a2860508762f523eec6070dbe20742a187dd0a492276121816500aa054c12386a3170a115c65288db09b209c4644869506be2274624891119e6304a488c6df103a228c314489d824a03e46fa92f3113a4c1466b8c51068a316a44eca65260a4db432ec3451641115e4998a4d0a5a3e742e088db03924eac53241538806054c133835f00aa059412182470d461a6c27e83fd0cba227487e890708ae33cc7ce84f905fe198409e90dc88af0d7c87e890707fa13f4351824b079604940c4818f260a012c9eb931f1c860cfc6508456920f4924982445788ae4c149eb888d0cbe3e1c8198bff0f7a468c9258f931c35115e98f8456913b097412d92891aa246ac3a4c5110876150232ec16502a60ff43518b8509fa015405c82430c06181c36f8e0f1b0e39fc31390dd0026007409e812725ae3e741a7ccf31659054e201835f00aa0594121824706321a8c34d84fd04e2054c53a8c89253e0d3c5ef86131c862074889434f9596304a0a9c27101aa13bc1e5835f01720c041fe929f073a329417f888d260a3e746798125031e03e40bc8bdf1d422ec46fa856700560c7c66192f312ae02343a4874d0f521f1c0a9865d069e197c7c38bff206519761a28b7316da26d45b88cc50262120495787b282a72234046874b0ef229f40a9865d0fce29ec2408fba909f005457747e3839218a22e0c6df0ca62de202ac31b00a9157624983211f263832249ce1f2022083c7cc44879bf60844727422b9bc6516c1154457a732409a0a9c153185a3e4c06d806b192615742e0870f21c903ce7c48e2901e508ae7048dfb23e237620a9cf431bdd04a64838911125a058c495411b808e124202ac1650486091c2eb80550236115c21d812902a60a841808271049611ac1158adf162a2c2c48f81d50c1a213a115cd4119ba343450d8d030f02471c03587730ef21ddc8d1874b108a20a4117822b272a439c2b187e282a7091c22b8c8901723bac303811b00aa090c9408333141d04a6201811b80aa05941218247023604a4303843b054202e40a98eeb162609c4499846b023230720a9d407126633746868a1b1a06471c3c08a0f0ee61de418f91a30e96054c08c902d0926492a0a9c0d504ce32949ef902c8253046c02a81650172091c0a981290e3234ec138836101722c4c4998a9d193a4c1479293eb2305054e02a8165048604a40a985488253059402a811b0172180c2f886df0dca04a4589893307ab2a7473f930482530594123869b1fa1046e02a816504860f2c09483d5113a115c21d853b02f213bc1808271049611ac924811b021250aa08dc2a105b2121c9048f031f72046c7ed489d80aa2b2a338cde501b63aa21eac16508ae181c02a824307a9115e02a8b2c825302e41238d3b00aa059412181290c0e0f562a281539986283a094c26707960a8405c8247062e1a6c2a586030be2054c7f38009150e04a44dc92ff02fa302a02ac2a102ca02e41218247062e3fc444e83d50ce2062408e811f0f5641c4138836119963c9483d843b0106403c2358029003e015422b507b8e321fbc64b8b88a0e305941218317113a0f54338818f0172047c08e8247176119c61218317113a0f5416586710c0e4a04197912888af0f3c55b845699970d8430185f1261519c644e8165017219c42a5489d9fe20c5c15081650172090c1238ccb02f2227421d84ff1dd609c41b0846b128e403c8af82d9174a411c2598cc71a0640a697291c6a01f062408f87ab206a3c92775c893202d227644e86a3062e0594121900f05b22e949ea876d042e3bac814500f913a091c12181651fe2332c38c8e6504e20d8405c8f25192e39e687e8c1c9ccb02e469dc1d7112603a2665c89d1fe20c5c0b28243048e332c3028e6520e209c43518317059651249ff843b08d60d84150820904ba096c69d8e050ae2403c4a38e789ccb0c5c6448e6520e30b645d28f8fa08e4f5410e876c9ccb0b2c6bec32d2251332e0b2854b113b1a6c7f8831702ca02e412182470c0e3e3c6be889d0a7a062408f87ab09fe3994138836121fa3c94665903581061e5a732c2471fa135f67c78e64913b1b7c30386030d361a8c05c824705963f4413881c1113a13fc6be85429fe30c5c12183fd2306399418b83fd23063fc40b280b90486091c81a843b20e2062408e811f0f56063c80b8083005209c41b0804aa0e315146619128a06b1c642a58a8b023a047c0c78bb104e20d8487e80bb17113ede731820f206903ce7db8f891f7603cc7cc4eeb848615046618719062e02e40fa8c9704120024775801d284a0b627f8c0b90c0617c44428ff1270940fe2ca93a3238d3fc60b280b90c0617c44428f8f062e090c12384fd1fe20ff47e8827106c243f41e48057207e3c94732503fa89239927f8c7250dbe07047e882709fcf13f444287250dbe51241fe8fd104e20d840e0936526113f4690181529f7f4a9401443d585b22e941ea4f25831e3c92775c54b1516063c7754f8f83ea00240a9881d04ba09c2792c1891dd71eac0714ea7a1de44bc25891429cff460c1038e948f57224c440827086a31eac1a84e79998e4e6482f907b21d2286c6818f8e9ccb0b645d28cf29c53125c71493d323521ef45518ea69c533f442588fd88ddb02e430187b70dd9385e998917f1b1719549a54bed8172180c5f64d3581c6) (ReplayFast.packedGroup 6 0x2ca414c4ac1a7b24be255fc05301a52abe0c081831d312ab62368b7719ed2aae08f879713712a1e440892a94d30b0c1558f288e631cc453a494392762524294894294cf3e841578ffc949f393497f8dec948b047c7e04a4385960eaa51dd35307f9287609380f7033527fe019803d1b7d27e624e8ca105b127d638c8f7693db0264054802893d707d4004946293bb0ba49f949898082458c3ef80f70659260e5228a4f0672270a4abca53155e0cf44f640cf88d2119c06793dc927b4964675857117dd24b64968f29058e4222496c2ad055e3d62495c1b90362065248fc84f024e1e8407c82fe87d3329417f43e19d820f841f483e707e6391a1f4c3e121de0fa4738490785d60bb469a86af01c523ce4798906922f4dac48b91c513fd245e1a4833d1581155e2ab8ae315560c7c1a0855692230b1c7854907858a2406747820f209523ce16288dd843a0844704422b84563e441578f131ee6085c7d0489d9ca60fc4883484993060cdc1a28988901b0cbc0d547e3842237023eec2ad1e0518be0d08fbe83571f74424862f03551f763178a4310911f3e23a8aec8e9323a44d2847513651c3e22f83fc8dbf1f8c0a240cb81962372365ca5113d60cf45564695866e2772308d14321e20fac73a45c19ed6101c6ca43d58e0a336a1c0cadd068627d20a9c7050b65015612180550d42100c1c0815304ca0c6c18c887b03c6081491e88f314ca34c44e0833f157d054e1238055070218442f985990486054c1ea81e3247a2cc21eac6a1079e0f5434f80b9059a0b443378bb5114617041e7831723063b0434a8d6711e51a5636586950a7644a234acb0d033a283a2e0c52d243a1b2a0a9c05507021a84121815303c648f4201861482a71a541238055070218442f986a10d321a7c2cc80b9059a0b445da80470542255c20180b90486091c2e08153156e2e049f3915a8b8302e412182470a5a17040e082711a7644a234ac24700aa0e04350840304861a540f1923d0c291a56350840305420b440ce86330d2a315ca034695833a2c34a0346338a5a44a2308c6990d3e1fd49f088cc870301543508403123e181c02a86750d421a7c05c83d521be0f3a0a9c381258e416a08dc35b04ca3572079c3b91ecd015602a815301e6046c24988f28abb09ac18e43d5950e31dc1f483e7178d059664f82c519c1046e07983d502a601540b282430c220da42ae8a6525fa046c503946d156d15761b480b91279125e50e896f14ce240451d841f83a231e2115cf911f0d046e70b8a69266103f67b582c505863412079c61104d60d9c1ad805502a6124c07e86a307aa090c12384ff20e608ac26c80f31a1a046c20f8179092e385c4ac933319aa245a24bccdd1a06286c4468f912051107e092889c82372a7498240f387aa13fc02a8153092603f430883670d460d6c839822b09b2059413583630486091c982855d128e10ec1dd841f023605e4982894708aa385c0798b12883f049434a422b82ca0f5413580550486091c4999305111a251c2ae843b101a3e745328f91083e08ac795849700da1c3a2aec54114ba2c24661833f157103f60a9805526ea059437286df0be2181c02a81530d360f5405c8243048e3544308836704d603f448886e50dbe228c64e84650c0617c495684ff09b20eec32c855d25e6335207ec9d709fe24cc07e853d25e629743198f9d0f9e3352319c933119e365442784311f22265411540fd824a29944678f9d1fee03f4276461180aa054c18e455d8c0e04942a187dd008e05ca1eac15300aa0f54249c2650639109e213829687ab0f54201441fa0660abc24943d58796054c02a81650486091c27e831d06b60d9c135841f07fa32942ae935112b2065414b81b902d6233c38e83d48abb05e4351831d06b60d8c4278e170312012c3b580d308ca11542308ca101e629d46ca888d1f223cac7c3806d055e124c6ee84970e1d03ce30880f31a06286c8e392c70eee157491746119f223e247c38e2921c514367d08f73042e377220fc6a30d36054c02a831d06b623341b381650172090c1238125008e0ff46528611251e1514302843b198614346a888a3255a18a421383b108ca107a308c8cd0172090c12386030c0e2074488854308ca117c2d383b1084e05cc63a450d8e1a143448b88cf07ab33cc53a41538e9218cc133826507aa054c02a81650172090c1808ccb0c224a049a58b308c2304942a58545254618444a38f6a8e9318cc13283d502a6015405c82431996436494087488c670c6431983d511e73b044998ca5260a0f861f783e107da393a319c3d502a6015412186330d164a042428749a6961852319c05507aa054c345848521b1115e4798a5c87ab115c133826502a6059412184ff0d462e14495893309b218cc1ea892d0e9243f467989068e93097408c87490cc124b60a0835f125a26e21eac26707a918ce0b2893300aa090c09283d50a8a304c661863327a90f5605c86030c0e1b7c1ea492b82a6115c133826500aa090c495891f1cf20ba462f86149373063c0c480e2925b096c0688c1c9257054c22b826500aa436448fc6071609115e0a9845709fd23ce56e834516112276446930519e623cc4d38ef302fa019c1f18dd28d2b33cc5308b17069227e222bc3190d2a05040a9835f00aa059405c8243048e09c464486a3170a115c26c889d17be)) (q (ReplayFast.packedGroup 6 0x293c568c19d0355293e092917b22ea0bdc986826285771104201429384e20d8434e81e30de60974109427d8d5213f462785ff04e2091c12183cb1a8609f45ab819d0e62285c4e5427d99da229c303812522f645d4933826304fa41e415d8f9d01f24d1463c8ad084fb33b409280b90c0a17cc44286071af615c41498c6d041209f432c4293824a14cc1498f9d15ee4d146868a4e9af7049430388a124b207f45b083031a1a3df26a1cc4f0bfe09c421d84411476084a627cc4f1a86166405c9165262e17c44428ada989f29b46a1824301721a7434b8c4f06b647ec1368d3b119a06bc36d83770cda24840e4887d0ffe2c945d49168989f357c2fe863903c6193462786f29abf02e498b82710be21b6c6af42bba2e60aec15b8ff89af30ebc91b4d439a8617b405c85f90c7635126b7c5f12589350e05c8d431abb17c430192c29a87350c12188bd024a3574203907914d93576676934a9a872d5c5364c57851e315a6a0c19d22ea047495e4d3b8fea1a7434b88cc9a1b29d4540852914f9314e02293ec8afb39bc2be8fde8dcb17c437292c490e721cc6864a8781722a1a627cc4f18a5109607b8424961b13bc5864bef862e4a5a04dc09b268d1a460288bee89cb1a4427240f38c4603ca69ac5d31d6134ae1ad901896cf028c949471b83da2d9a05dc71b0175346636191889a1b1a2c72e46ad83d21ab2682c1ed1a311946020865087070aac1c14abb89fa2aea681c7251e8d146e7b593050e6229d4803820313ae3a7c616870b00a2146a509ca13141533de8ba87fb033926a6313893d876226a2444c93d0ad64962349d1a720f10bf6144869305fa18844444b6d9c8212b471b43b187622db2675c38d27d9337e0db81bf206933166f98ff9198a3ad266dcdb319af08747724cd586b60da41329072942f285c7be4aaf955e3b8a636c0f918d9324e86190a095a32b4455890c3290d31e615b8ab115a131b662e8d8b052d3066056804697cb3f0c17d4ad595622b5466f87f6979f324c1fe414da1c243f20a5c14b029a372a5d4c29b05320404927407f80fe52043df468f8ae21a3c6b941c783ea00240e34a5194e2294419d8a4696af2d5c15b82bb05723c3a5abcd7b1f660b1c77d45c78e06171a1d0c039074125164a282bb179d2c2e80e8212954b406c1ff4a4f95aa293c76a8f7c942f3b5493b4945979e0b147d4491b9b3a0cca225c44b1d1524566d88db5096236f247dc29b052a0a62477ceef1d5e08746dc483597ca350c78345798af22cfa272c3b309c91d6e48d88ef122a0ce447d46eda56a015221fc72306ca220c3d981a925e905de9fa8fef09523c3a0b3c05502ce090c2cd8393232a10dc2208607008a32140bb8271049611ac4a38b0a82ef0c5c13881a70496251c4a2416780aa05dc1e68247087e13f43768167033a11049e688351516150445e85c51a55059e0b38177232d1bb602a816702ee090c0228125234e2d5a21fc16700aa05dc21f84410dda32148cb46ed80aa166c05c843f0be60e340b38177079a229418e943d170910fe0b3805502ee0f3412182470172166c30488bd24fe1f2400b86ed033a285c7ce829d053610fc96d875b037231e45924a17848e067412191ad03551bb602a859b0f92005c0bb86090b8a49fc45e816704860f5414e93fc82cf01541218177079a09c41b082470172166c0b382d90dda1a8c34d88cd0c124f341c68c8522520a3414585810c422ea24a2ca1726c11bb618b824302ce0b645d2805502ee0f340d382710172166c3768441071a3214894828d0516188466d46ed80aa0f3412182470b36182445e8b250f92171400b86ed166e06743ad4167848601540bb83cd062e069c15080b90b36368402282cb02ce13bc27e8cd518be24f475b894527ae4fec8b78c190a522a946c44c19983201843a44945a0be242c63689450daa12b45b24c6d983215f610e913a82cf01542cd80b924fe17cc44282cb008a36841218177079a09c41238cd7023a45ec8ba81670afa24f46368cdba87a2e2266bc2cb19ab048c07b8d7c99970ebc311846697532e241148ba8942f285c24d4cc581b6250a0b3c167010526364c682988eb7127c59c8f53227e44cc8968e6f0eb63f7a591c5c506ba46b4630898d86be0bb446646ed8a9615045d288b482ef05dc13843d5a69635e20bbc5f10c0e090c12380b900aa166c1b08725110a33141ea92c10dda1af435f888b019a4c2c93f87c907ee067400a801717da26340ee817702862c8a662c60700aa166c2f880b9110a0d8440e8627164a09749824b0b96164d82650cd7f00a92ca65948a64983b307426384ad1e9d324e8c1930498f3033c8d58d6f0b4d31de8c1943e819f11ac65280ce98eb169c8d549f791e227f423a89f698af45b401444b59e063f6c25a8fe4985b307489684b51ea530767ac9131095e44fa605cf6322a612d48a3493d99d605ac49e4bef84be080a5d6cfe5128b39d44a0c21d2285242e7358fdb043a44ba0b1c9151282242c0b18944970b1a4c48f4b79a26644e4256912a90db21b42b88bac96e3487c2c04b6d819611b2594ca7f08ee241258bc17317a926a601480cb13512c560c18eaa96173dac3984aef8be2180c05c92a895c726240d5489da89a47fa1e8c3d11c41184630883e5913a0f8c1f28e8e943b28740ce4adf9e763d541f58dca9597) (q (ReplayFast.packedGroup 6 0x1744195438187022972591c06d08252c765eb9120962f217c07447eb8fd6472a57bce690962398a577c1e900b200a256cc59d0fd9246e05c891a95af0c7c37f4ad384ba37da568c5c709d9164e2c98ad1220e16348824ad18b0a161c8844a83a33a27a2146d1ad051929a678982ab058a38b2158ce751bce0acc71242a785620a9a51dc26f14750afe6908ce1057e327a4edd20513b5293e659826321fa397a51dd21513a9285e4fa8ffb0b1a3ff24fac58b0b0e16147ff43838b7e0e0a488c8f312223e1a146c28d0b0127ce7e483f307b6378a46cc0b9066223645b847dd94d21f747cd4969891225a40e88918820f06fc08380ca937f072ca3d498d8a4a51dc9a7496989122642375c6eb28fa4162006cb9300191f3e48c87cf15f9135e51f84d714f524d64a9851e91b7233491048478e26236c17f813d108d22f66968de88763004c00e83b0913b337ca0f41c186ee22140e0487187ee11a2430cbc318211fde85a9097095642c23f2c021052a08fa35bd24315ad17262528f0482a71c0c0a945a584022182274d17b09d1146e44a8da28a332b4c279898687430cb43cd8bba86c308144eb923323b901e611f910d00f23e1212fc9bf283107c658b85448367097c69e40c992a201843ad406f80de06cc06485ff00aa0e3422086070be61814123824301721a840f8819d06c20c6c1668bb504e210042d893fe86c3091c0d980c90bfe015422082430c0e17cc3028437071a01bc0f8819d017223840f1887b247a31cc1b0835b04ca0d9c44e85731426375468e851886c3090c0f1923d048e2b420f8c2d103c607c41ad836719ee04920f8c0b905a21a7c13883610de609745c2831c80df03240d985ff0be6059c1b4860501723ae40d980c90bfe01540b3831b0882091c1b3835b071a33dc09283190c0e0da4132843704860f2c1fb851b03e2233c61a8dad1e3e33141638f011dfe3bd40378ef683e31cc498f8c770ae506ce06481b3074209b40f8835b06364c5c577840083e303241d0826d00aa166c1b481b3017207c41d0826d01920da445e8243063601542cd921b0c122c8c4c68d7f27f90e861d081b30192169413485fd0bda10046528639017217245da8d8d0cab4ddc69845c98d3e0c740f186490cc1169634c869f017209c46af8361270a27d21d0c0c902ce17e40d982fd8bda02e431d8eb88367032435080c9036609b402a859b0f92005c00983f71afe0da41b3826506b6091c121831b0d360c6446682030c122fb45368ff7045506ce06486a103650aee1d08aa283670aec06481670c7217f413485f90c76091c05c869b062e0bf46bf87c907ee0b64009820310e2435c6cd86550aaa1adc0d9819522510bf627e82bb0192059c31c85fd0c761694165849d05fa27cc59642fd8d360bf22d2c4fd01921a6c0b386390bfa18ec12382430b4a172429689f9037606cc0cd90a28b9303240b3826907fa32942fe82430b92330c62f87ab967215ca37dc7f70fc9172658e8ac28b4b03240b386390bfa18ec17ec5a527ed0aee06481670c7217f4134863b04860c741af868b057635fc1fb9200857718e431d831d0d160ff4652811b1f3a29b415d8b1d27190aee2d2827d95b22b9a08dc22b14d9032613e82bb071a10dc22085f30bfe181c06485990236091c12180b90cde2ed44428ccb05fa0994a17872d126a47ec0d686fb05a6127428f85c50b9249249eb852f142d1bee05c82cf28922f9437d42fd8bfe16641238243017209c431087ab05a6067417e81dd04260d8412d81ff1b4e4ef414f47ab84e20d8405c87ab03ba048c0da825b04251eae3d58d4103fe098a15dc2bb04ca2c2a37dc20304250aee10982430236032413e85ff0be602e45da827105760b4c17e8ca289ab4a3426a42bb859e0aec317cca3042517265098410857707f4632427d8192166408d80b90cea09f413485ed04da18e48b28d4716160fdc6bf87c910e2004c1018cad27ed09f60648599023609f415d8675274e11ac59285c592d21714738821b1bcd171610f82191fc10aee16986750fea17142cc921b04e20d6c2e48d3b002e1f24552427d8236032433a929b04fa0d6c1328d3b154909f608d80c90cea4a6c13883611a76100a064c11b048e090c05c82db05aa03e415d86070bfe1aa4676827d09fa09c424e82fd01920f346d08ceb0a3a499c208916f128618bc4b48b6d01b63a92317c9810ede14a419d8afa88233df476a8e89043637b2064c0b90486046c16a82bb0bfe0b6c07c827d04e20bf435484fd093a229c67682470822328c87e82630372032437d42fd8c0a17cc17e8289265110462ff82710c0e091c12180b9087611ac51d8263037203243d585251ec10aee05c8d5d057618ec54142bb8486046c16a82db01f209f413888a719da35fc05c8719117a0aec208828526824d2c0dc9449286d104616a82db01f209f435484fd093a2b548b742bb85aa0b6c2a58a8b07aa1eac0c7841126e509f64538ced275e1cb44c78ca923f5046e13e88670172313c2f986050e5a04948fd81af035a2214132835b0bfe181c1238243079635140f18b6910f6193408d86f31ae6041c4eb82bb149e0e343174a4f824a293c92a8a7514164b345e24a4f9e224b1c3988e02857710ec149cbd50a8909f6121827d189e181c0f1923d0c9a17fc2f98605048e0a4c15d82711686) (ReplayFast.packedGroup 6 0x14d60168e2e886302f484f8c1f1afa3e9c108901f04aa09c20e2c407017a056c84f85d1183e0aa40578d7d04f629bc5748337038a2b1a13dc62d212d056e20385d1183e0aa4366815b014602bc13d84311afa09c412092fb0a6a18b47d4803f118e16fc828453594de2ba419b8ac68863101c05e8f3c84f7056c05480af0146101c15494410ba209ec79b8431079635f427190b6886327443e3877b231e3eba13dcc1f032606349c490cd04f64304255945482b7101c154944102b6219405e86cd02f210c476980390fb242bc6af90550c6a4df40ce90cd0b761f0c411853508a61d7a29ad0cd0d9a05e428085348b77340460a84ab21824de435e892088630aa412484070552510436681790b76179442087c517f610c43ec8dae8863056c43284070552510405e86cd0f8218d42e9808126fa45d40ce8453121a301421845bb880e0aa4a20815b10ca174405e86cd0b7616f44fa87c10c6a4df48ba819d08a6213c526890d18091f0676690a707c618b43e08aa2949b114c21890ac93eb16f42dd815b10ca101c2e882a9017a1b34293937d22ea0674229884f121a301421890a9214e12ac4cf490d88fe192c486938b257d243668d93792151056e4328407055202f4366890d2192426c863858f20ea27d4768815b033a4bdc69c899f216527d605e8407121a426c15490c90b1e431c1208fab20a600fc2df8d452165267e2c783e30c5a2a7a06ec0dd111d2436154890d25e22b6a486c53f15b61a249bb4865855230cc997415b8d9a05e43ec90ab0c6a056c82947d980da30a497792de8cc7213c9364407880e174460f8302880f174415480b90e4a1a2c35386730cda198c35f86bb0dba1edc43281fd0fb2213c2038ebb015235ea432c68b28d645ec3ff47d9a4f635f469646638e4a1a2c353866d0ce60aa48fc8b5506be174405e80b9028a20fc31085a70cc62df43ec8c4b25e62194299895b003a4f72432c2f3049202a404c8eba8fb31ffc09e8e428cc713f43f59489149917461548d2886af02e44628cc0855317f415480bd00aa307c0e0c5f10c0602e439292c30db6070413842a983ae028c98d85fd017a015405c85d0817b02f43038d7f017a361c03781bb814630b205ec0bd037616746c241c584824bca0ddc1c5017a167405c8cf7033a33040dd87c90dc61b741248015002e0d5c154866304764d0c2c081c90cea1a8499d466383760674371824906ae1b7405c89210c423cb2154c0bd038a06ec0ce86e319ee09242ce87c9002a02e4495840f0c6a0aa495080171632004c36e8cc10802228c5c083c886af1934379934304b23cb2154c59d235611ac2d38f2d0c9a4d0a0e2c0bd0b3a02e494d8045015e14fc486919525e245d48bd8b8d2686113c12485d327b209540e283f70552268c1ab935e855316740229195253614fc60287d919224bda0e2c46d0b66268c3ec9262817b1bc42ef82a924fe15a402280bd049247943938663037e07148c0934301f22f0c58746638de20aa4022818f0cc60d6c0da942f024d198e8f286f10bbe02f4124863523561c9c154818f01d22c94138825526090aa637885df017a092431a91e512560aa48d587270cc63daa154d1e5017a177c124892b0de218d48d587270552198e6168b248553479405e85df037630cc8f986630e4a1214154886509fa005c1ca4663933e02f436681790cc5267e50b89f50b224502331c90b133e198c4a0cdcb1b6639d46008e72817b1bc42ef91f323ca1b340bc80a30326361496591c10b0615a48fa8f450db20fdc2338b251ed613f424c890b133e198c6e580bd1ce9198e01891c70eee21143318940933f3f946f3899f1e05122624483649b0f181c95a4aad955a47f25b7c24116dd30ce3818c32961f095c8c08b0f04e106ee0dd92469b0b02bc05487c89afb02e439391e50c2e18641bb47278e4e18f26bdc19d0492213c11f4d7387260e542b38ebc9abb2f5c0714a4d878229320adcd5d02b5357e9ca8d5da5de1c426a3c11f008d241e4838f5097a715ac2b38bd28b93351c25f85c89a8f3eec2548efc9a8b18b41f1838482430dd40904d4384664cfa0aec15d24e9350618983648bd71a9c31e86850d0e17aa69ec6b1260534ee4d0831315cd2ed605c8bb4991b1a246464d39a17a427485f84a5218934b6433827080ff119c23681bf00fd342e26f805699ef14fc0ce4cf19dae0a7a178c2f1040933ae321903e998b085c69c4bed93e62fb46f7420b828a0bc4105419b83ae066c08e811f17850f761ee83f3221532a692b83ab0a8d326639291e529223442222c44508861bc263ccc791fb20b1c7804c79858a0b0c7a64c6d8ace15ac74b4c4f814a30b261accf11f9530b60eb8d0a963b2c747724c1d8b3601523f8cdef02923c2a23ec7f108f92c767f08b1d2281050e60e8c2c80af015c0a143df87be3b72608c2e91ea10b0600682c097db0f747e54bd789b6361224ac49524651bae8f286ea978b4d0ca454bc3a22e26e25ddcd0d0ae512e625184b922612a0e3548adb0cf5239e86c92570d2919e633c88e7043a085c64c8f8693072eac2b9469593062a0c1a18694970b02e42cf90589563112c10c8ab096e3164450b4b6da10642d415190668f9b0a2c8e146e58d3a1a5c46687cd1a76188c36d89208d5f086c10c8e4e8ba31b9c372432b8d7e344203ec07d0d5e)))) (q (q (ReplayFast.packedGroup 6 0x9bc03785f90bfe09b407e846d011103f665283930426115c1f08cdd0d4203f4536424580121f0431c8269048e090c137806f0bf217b42ff80b904da091444285f70112203c2368ca5042609fc18e9179109e009c3df88d7002e330c99c917b12c509fe004826f00de17e42ff91eb04d2091431c85ed048e18ec3e0808908da3294109880f01722214150811d05a20c5c45f82fd1a1626e481585810c7e09fc1f28cdd14362b549bf427f95aa2c0a122c26f00de17e42ff91eb0f8218e41348247048617f42f681b122ea022413f80090bfa17fc2a0826f00de17e42f680b9110a0bf42fb84ff206222641dc82448f832754137806f0bfe09b447187c091ef3294982427f8012062431d8639017223dc379854104fe22146a382d10bee084c288891f1d3d2756137806f0bf217fc1c947c18bfa09bc03785ff260a379c723947111721f02044c08913a933d6037938f00a9072e0e58cf498eb2f9430447bb8012076405487ba854f0af49cd82a695bf002499242fd8bf20bf254ac41708dd29069af8c748fcb118422644bd897a12fc46447a7858600ec3d341f3855607ca1ccc58f073220a2361c0b90b0208fc36187e494732b7c03749d9856e0a8c15c8ef893a70d8c8cb49bd937a274c51c83471481274e1a48343152926f64e989bd068a2762641c59d232a3db42274bc78c4e09c25c5c0b9048202b41d0482d83b20c723f4c7e91059234621a88d080132e2c004820f042e320a5c5c009178e08445c54da381de045a6cec64b2715366e36e86e3039136360f4883f0c3a1a3c82b4c8f8b32323c41f89209b1313f42004d878e564ada6bec0cb08d135ee32688d29adf171c8ad48eb929a018447548e3932a019403388e29abf163c0c2486fa3ca1c9a017c4c1029200bc437408f8b7a01b491292ef011d354e74386d31d091e563ca855e832b07640ca4a9f83a223e23d2c7a50695077e54f81df098e12bc8a4475982fa1d626a0d44b11e12b7e137805492ef092c10243e395be402c56f83f107c51c46369858d0b7e1c4441c8793a3461e4c4bb4d39864206124bbc64312ed34b621a927c9a370bbc74f43ef87de3c0c0178de699cb33943c64d13862e1ffa65ec5810f6e2334377448d85d21232468d1e10f92005400b88d0870716441c1407b80f6032c2174005800a471a437c0ef0c863c8a141c2c701de190c141477f81e20b1c437877e97af2d148db829a8ca304141748657282514ae0c88bd719b10d6e1ad865085c70b8c6a9415d8a5605725e6c60717990e260288388880f0c042034c1d82da462a0d9c05103652f962fc8c1c817716a405d435f86be458248fcd6317c918de0f48636804f009c48f45c1854217021c2c58f0709102605c840898c302e465e435d86ba31824f1c36313c5340605c905899272c3479f461f8372187a648c27d14a11e0e30d826f00de15fa1ecc78307b23a4478e43d9a0023f1a1ebc3d7214a0f6471e43d787ae0fc47184c5b895a3732614d3f918523c3c2578fee985312b42638f04979b2c14037826b0486091c1548c89249e2e525c8c97119ce25f2314c5c30c512bae62d8b20953b0c4c9b64a5f8e6a0152311c06f29050f8e6e983e31b910fbe018803b1b950fb618d8270877b085c77a41818c46119c0c083b9199616c40cbcab71a61060631191ab036206e423383b919960f845e68c2907de0fb46f78dd303021cd46dd8a5b0882065c744817f1325060601d862308ce0fbc1f68e67077a0ee466583e1026a159c22a8aeb1d1a2a742c883ed07de2e446dd8a5f015e3a240c08992972316f45c89429235211dc8e64c298c46119c2d89304982b384c1f99068979b188c23385b11a612d46396827096832d047f085891f712d062c5859721dd2bae395938695d32d445964acb95961c8c3908b4095972ba438f8aea953f077c6054a73a4822d0c2ea44138a02104a52ad3d3236a2a7a527c50314a923266eb8bcd1edd109e0cf8acb17b2109a1efcdb307be3b922acc61b0ab1111e1dc8bb284bf111c12f4473920a11cc53944dd8b3201642d883c709ba0f149e381e90d3a23342c086491192189c65243c3996643f41e18a4e85f3344c65982f8980b0fac7354bfba5120be25e1cbc31926433a5e1cbc3217e12c484e4bc3a18612b484c4b55864208b2384c1930de1156e978937d03850d6e384835d06b6156c05180a717291c2638482471e812d3e12092e104ca08fa587ca7f04de2412584c3ab035614ec0ce475980721d622e4c5c9169d2b6e8ef806d272d291672082b31c39241e5228f708aab15544834ac785564b1a54fc03727bd29be5a19044949b42e476790bb1e6630048584a479fd212a478449f585121a3a178c70b0e06072417849df80de34a24e8c06f256927160d781bf012a03a2486c0b90cea1c946b78d288447019c0e987230b6e088c6a048c78cea2196392916a8d971b2c43289df066e2712432c3390686291a411d24116864c3a3e1ce5b043242923e0cb0915ba0d1496346d58b3a2f2a2f2cf8b20c2087470845e38daa157a2e8d0931e923e922ddc68b265d14d618b85328863310c87a427b8bfe01520e2c2a902b7101c0ad90d11f62087471f415b82b6101c05e81c51d96427c2c286cd02f214d421880d5011a1d34421827a8a6b3b2c82685351abd10c6154840702b610c213dc27b0bc5) (q (ReplayFast.packedGroup 6 0x6c9cf4831a40e254a3cac3ff0b3a1e92129c6d30f2a094a1adc18d06b520b60fd8bee8fb31a841e747bb8d4e33b434590068f5716fc5aa473d9ac21d1c2b98c2311e6244463c8a4f117918d616c86219a460c722fbcf0709923fd22d9c7770ac61cf2239c031270110ce47c8cb912910f56020832581f2071c98e42ed88e629920f6c6730cda18847074101a41222ca006c26b0019011e8e98fb4801b003413782cd00aa0c74175804703da0404481824883db0b34023800d04de0154392895b0d7e1bbc12480a707a9011e166864d0ce60c741748267019a0494392800d03da35d41208581008e0bb44ad86bf10ee228c58042ed80420a3c11f400d859a1c94350831d064a0ba417682cd0b3a19340f691950026005c4ad86bf028a169c64a800d09e234c2192c2e9059a167432680cd086606b40dc8da50aaa0c9466185b326fa46fc12445b38dce181c3d5443385d20bac17682cd0b3a19340f68903086605142d9860711b62caa2d9c2492092340a219c59d0c9a07b438686dd0d7a1afc36d87b70b660a741d78017004210cc227918c819b0aa406645dd817220fa274d18d002e341a1dfc24b0bba1882066c0cd0d420712066c0cd25e6090439291f9019a4d0c90486750cda2f5c974853f0d7e02e433983bf22fa32ec93f8e0f10fa437420183cf16090efe39291f9019a4d0c90486750cda2f5c974853f25e618d40b486bf017219cc3668179189207145d48d0310fa20fc4518b2b08060f841df40cd819a07121dfcab709d1033634c80b90cda19cc33a8725019a0efc3108265028a070c18e86dd03fa32ba1dfc0cd0cea0efc42782491aea08fa1dfc0cd017a0efc350872523f202e433686730d9a05e40ce8cf70dba2ea443e883f24c230b4274cb25226e3b8488e87d921d503361df86a10d321c948fc80b90cda19cc33a80cd19f220c48c18d30819b026434c872523f202bc4bc82411c2219d433980a3077e1a8405c866d281603343778ba90326064443e8621164a17dc43040cd817a19d433980af1c22028c1df86a101721b743db80cd0f761f6c9cd8a6d0dd2100c1f08994819b1c3412080990152028c05c8265019a0c7401481fd246203e467d8b6e877f1a8434c80b90ce619d41df84e90dba1edc4168265063a07f465780af0ca932be0ce917b0dfe0bfa416c4e90e4a0efc3dd81d925da4dda3ddc6dd0cea1eec1388e11033a213c97547bb8cea075c051866325d513a639283bf0dde14fc9bb43bf8d421a6439291f9017219b41df887d19f2355c05e8402877f1a84336872523f21a6467c86750ce602e4418882d063a05140e186dd07720efc13582650cc6034c6a887bb09d120c667c8141195e46dc3109209028a20ac17f4049809220c23a1c0490e8520ce0248832905f01244174d039aea340a70bcb2113f614bc5894e11848e523a647c6db191d38267258e81098a373a702c2e9200d380e2aa88ce84630fdc96a40498462012240ec0fb038e4ae23f3c6890d3a207427642e185861f9a118c231043a0b826fdc2d905b60c5c3354df79912020a672cce510b937d629983029bdb1a2c43f4de5956e48fa2f2c06b00da179224cc45d1b490a0614084989a37500c8f44cbd8e1a235c8d54c5b80de181c3764bfd83521692523c0b711051e9640783fe86fb269c1be8a0a89772484638413b8d12189c8f783ad17fa04ec40e8bb28947291c25184bb1e0916ce97885b31979077e3d281df1eba2322605d2351192316c6e847a583be302c46484ad1eb5191632287a48013002468d4cbd801232f2647c009191d14ae004852a8cd70024335455980121562483c009120d378e0048f7094df0024537455b8012156a4d5c0091355208e0048822833700240cd407f801201fa64cc00919311556004855499e300246784dd780123cc2105c00904151b9600486e495a7002456948db8012236a6e0c00920850d86004836080f3002403c4dbd801251a2555c00915551b7e00486de9a13002468449f9801227e24dcc009137136e6004907c9b6b002476c4cd9801233626d8c00928bd369e004937a9b4b0024a194979801225e26bbc0091b4d173e00485ce9aeb00249734d7180124a1a2e5c0090b9535760049308885b00242164d5980124c3a6a8c00921a934760048f76999300246644c95801235da638c0091c092ea60048d58970700246a84b0380123a7a509c009192924860048b8292070024481404b8012012a451c009114523560048920919b002446a48bf8012233240ec009117d1fee004881c8ed700243b5471d80121fea38ac0090e391c1e00487148df7002438346f380121bca309c0090c2510560048414838700240e141b5801206d20a2c0090289038e00480e289eb095c6d244f1956e13c427b84f516b513c627889ac8d9f0fcc63843d787ae35c2225c6fb0c22112c1f883eb21f21b3a48fc0091ab921e600481871c020634025480f88022f2a3e0c3f708911efe16787de8c9f284c9aa8d1d16bd17e60048d750c9d17de0048df500423b1a2f6d1fb0d421bc22d2c1d125a1115e5d4926487cb32949ee88208297052c75142fd8b5e169213fc0091976034c3fd4245855a0abc46440fd801217f4137806f0bfe02e412386390c761f04122819d125603f466488790112203c2369005114503f6123824512561f0431c82690bfa) (ReplayFast.packedGroup 6 0x2cfa03bc07b00ee062c0398071008646341a993a519d205bc2b385690de20e248fa84690206063416c93eb241208146c38b25028615f46338b648207038c22e81870205062e0518070820730f416c40738b8a010c674918d086202e402193a50ad201dc8fa8353231a05bc03882db023a35f40398b2481630a5c6c5829a80e701c404980e70172010c8c6816f05b6061c7008921042501c60388043231a062a038c103008609041d280b1048e01c496593a5231a21c42b5807700f61bc40398bab0afa2c9413681dc80e732d424f86f1016201c40398dbd1bc606641999403164a2eac217d13d0286120a081c07701ce0394021807b140226848c681031672375c5968c291816043c10e8f6882df010c9d28567031605bc0c68a6d234e1c74141c38904550a066ca873b128905be03b92cb06a605bc6c4828082df01ec0b78077274a15a48fa92cb00f6062c67d887119d215ac2c18a6d19f6306c5ab88cf0932039c1208b2528064d2c268873c8317049403d807702060d4c0b78b2d1852302c1c98c29006233a437893a50ad247d42c18bab238e1dcc3ba873323a2062c1419125222a09e48aa42838da629c20c5d159224e30948ab416f9ed6050c5354103a74a15ac140849f09b632d4081890280f701dc03d854282370a847018b56820f1d0c40f407b80ee02f42a040778236028c03d811b0a7a064c8df856d0ace4704021918d25960d4c1208cc300ee041c0b7818b164a119c6be870d116a041446782d914d9062e13693f682df05bc6c49253003a05cc8ff930482df22d43868467037e05bc0b9c25b260905be76d9304820f010c03d807700e2046c1208cc30a7a062c0c991bf0ada15a48e0918d11ae10bc4688463020e05bc14c8b830fb62d5c528416f97060b6a03bc07700f6046c0c98043231a47040c88241198633640cc852b237e15b445a816f02e5066616d82d91aee0bac14f417381321e8418e8cec80ef05cc03d91bf0ad20d4c03b842f242e4ed20b9c07b023633640218241198606440c991bf0ada15a48e0918d06a605bc03b842f0f4211b43358cef27f905be03d91c1023614ac021818b032246fc2b39315259621c445a9403164a026413286ad260905ae843906b1eae45141419122823701ec8df856d23824c54021918d0236472405883a502e601c40b5891f1a1d05ae2a591e5186634ac0ee411b808601ec08d91bf0ada15a42b391c1262a46341a9826f01ca039c0b581b70c3e14dc287851502ea099c135898d040a2ad49f58da517060bec61981aa82d701ec021918d237e159c08d816f01ce15b40b5892110bd05ae03d91c11206010c08d8241237e15b48c680e701ca02541358cc30f4219ac0b5416f81ce039400e841502de35dc5db826b041205ae16c831d0425046e091842528e603d4481407b8086066403d80cb824603d407b8903196901ee0cc927f0ada15ac2b4856706a64b2c6bf929b008605ac0c687a70132046c40e80fb123e032c03d92b128062c94982411b82d62d8449a870d26920ec438d8e0123fe046a3d3c16b01ca039c049891f16c248ac49a4199848e0904661819901ca039c051826b00864e948c6856b0de237ec0d541998482330c05c824700860d4c0cc8b110f4e472405881731faa359403886532806463448f81dd164a0d9c2e093ed14d91e9e965835303322c441208cc3048e010c75b92b10e021c343299403231a2c942e08d8913f229b20ccc35300ee0e945bb8cfb033207648ae8569085e2ab490b8bc68c8315cc64b8410890744b47ef913f0c8221aa214c2c71e190e56652857287270b0c16288c886a70fdc95a839306a60e548a78e7d043a3fb21cac3f709050e4e1fb84d91ae50d4e1fb83930ace0e5400983c709b2120c48e842922620fdc48e8483280a0e4c2b3839500260f1c26c8f4f08520fdc48e92cb090650141c98567072a004c1e384d91fb6457c8ed87770f521b4c1628c9d002e00542b5858317f2175c76f808f02fa446c3d3835323ae117c18f8363158644b465e8b83149a0b6c5ae4ac38bae149c26386f1158521ae43588590ef648a45cc8dd0906700ec1618bbc9017202c419491d87ee10a49658393072a120ca02915f0ace004c1e384d917ae2fec7568de91fd6036c3168b0704de24725ebc3f7072a004c1c98567078e1364a0292cb22be120c2148bd717f72fec10e862d042237341618dff08f6282470a4bfb9dce3d7c73d915101b60b241078075207601ac23d906e97af37a41f88fea96bb0a746fa44e197b213848f64b55a0463eb41078e3a8973444424e82d8894f12e489684a7227d2b069a48ac096032c0c0b58360949f08dc138447988f247624e1cdc71e6e087477d49958dc205124b7c1d92659254e32f88c892230a8460642e783ee217437e82e6856b190c15a938290c3218415b946690c3377c5ae8dbe8fe71fcc43089548b5b472c1e485ad17f5236e89e86d3227d16ee2dd8302910f02e49978887186522f60988cfc91670aa497846e38dba1b8c0a24887910e17a42fa8571191e4b0a3fdc8850ff5188e137862290ef01bc1c94861821e04544b744a5894a496c72484bf1ced1fce0878113138512966e48dcf094a37323dfc06f0491140e6cd887a891f4a6c022864d0f7e0b3c29f88d2800b0b142ca8641164e140c42888590fe61dec002848e907f))) (q (ReplayFast.packedGroup 6 0xbfc201838d00320c5c0138725030e029c94f868108060e3443a90170e4a0064345831705fe09ac644838b080206ac8019313155a0edc2c04187814e09ac1478c2d0355039690989c516b1006620184010a6203948068019012a37b200cc01900860e3c94f8b5881cb099c2a68401080615bc2b485770af6061c072801300860f24a1d85d30aa1061e2b78af081cb10042988dec8127318c3af405791660334242404b80960634020873b00ae50bc300872d27121c740938cbb168a024c066887b0d320824072840307c2065a072cad90b3a1e544c683c8812706340208057285e1c7439680e500964e240938b45030e1cec300809303260a046748709250212ec5b08b5085030f8433f8a75140e365455b924926ee01bca3f83fa80af0e24020873b009602e40c3818d0502159c2b786871d720f1402b86fb094e21e42d88620894f15c492c8567031a061c05c81930802054c40783e1124219fc55b8e01140e298202bc1bf01ea1c7418b890700ae24840a943c58172231405c818d00820f12140c04b017206340208281118a0f16a0f86fb170221e49c442818146024c138804b07121fbc0c681870126010439d80b903260f14068920d0802251c6ca8280878b038c64b8b6e850308a444080fb050229d21c4c18d00820b44066887b0d321c7418e8389004d0a062538b78812701040c680930e3a049c3f982470999024e02582d1048e311a025c04b01ca012c05c80930326061c9b180710502010448e887911e9012e0c3818d0d42091c05780710b3e026438486a300821cec14080b9032613fc5bb887900964e2438e881d21ba24d41e2827f170621a4919481d81720ebc230927301a21024444881c96ef0a0427f80af16d701c41fe481d98fe2d422bfc25b19490a0627e80a3015e0a040208099017215fc6468879024e1a8c4628247031a061c07187f30c7915fe05c8099118a091c05180af031a061c071804101f64e2440e82290d460fb46e1857e8503064c27180710d4202e4020809914be1c245b58879050229b25b5c57d1266319c590457f89b613649d6857f260917ae45385ea96bb0a7c16c4b55849203f402a4b01960605a4580488991123ada5a8c22b17752cee9ec84508b0f0dc42c38b3a967b338415b8d208e230abc38849a981721cac123948c887f0c4c21f437783d60dda03dc44300f522f627988bc876b04fc1da4009836e0022111c313044526562b389a88d8f1b1c4ca483f802620fa239c03f08e51fce13787f2966b09946524907920e1c72375c0b90dd52cae2c48d44958708746624ab586ce3352556c0b918ad10fe0e9843e85f30a1417c419b83363122538c4ef17d90a3605c828c874302e41d049a98ae235e2106c20d1351147628e864e886710cc5468477274119ae33582d890bf5144a2b481783ae031c05180e88d2702a44f5818d0e3913a60b4828510d1076e0228de28333171452c869310ee076c3548b431772205c595929b231a133400c84e904d606ec298854b15d206644be8b5489d32d0c59283070a9e4dda0edca5909fa0d4c03885c50d2621dc10980b903b6167494d918d0cde1a742748013002a34bc42f929f19124c8c53888d504ce19d410191ff0a1248cc9e8893494e30efc9ee485f964a169c9a4846d04e20ec60d891fa83b729641a980b90426171443b88a719da13340ed8b2507624d245a88d5883b7296410984fd00e229c42b3838901d2075c0ed8a011a76217a538c8a714b21a4c5968ced042613f43e4927f00260b5c6ac849d0e4a1cb40dd8d3b0a962ba46b645cb8ade172c5ea469394da29c4022929b0d2529c659689a114da044c4e189a1062229b2535c21d1ea92966207940516ae0b6c53649d181122084271487790ee09bc4e848778b3621dc123824304d64ad42cd83cb179a322438c891b1afe31245ca40238046008400a88751bed29460fb8ce493a7274c52c4a4d9c7212fc4e145439b42150a4e6c9cd18c929161c583f893ff08cc124499584760cba4c6c46501721bcc0e1867a92f302e46be4963824a247e0668852923b04940eb871c920702e491b45eb8e5617aa45ac59d0c9a1772248c0150036213c248486b807e282229bc53712f252146aa80e2878b0f1427e83c890bf09bc4d084ef165a09ac0878ae7167a2cd40988cfe8bf317e424f44159a2e10522bfc4e3180615fa3f9c61d0c36345a1bbcd7506ed1e9e2b8856b23fe258a39ec8bf18e91cde65289d708d91c2e2338d7d01f249ca383cb5705b62ca2381d3111a211ab623a8b6a8c531c5c087874888331064a13414b9d46052c7c041e9842609ac13281e90e52180c2f886ad040a18a43db8e948d5b16ac2d7861f18b64cba30fc6db1329160e0ce9277140115b6132823f0f7d158e0d781bf22f6378a2a1c06f048e150c13d80b904de0f342a1838d1912099c9b18125289244447ea864f062e080c2b9454384de3282295d0911275143e1e58bcc89331ffc181448b824a270c3f9932688c7049439b89c2829b053412a933e88bb04944e144318e061c2c389934b0e0d0d6e2b1903e8333344c09e848b10be4a7a0c5ca451bbd05be1ad8248820700fc4ff403d807a00ec643407781f20b2c9a2407385d22eda038c043231a01c4039807b00ee306c6bf927f0e12159c64b810280ef01dc03d8043231a33a437881039846) (q (ReplayFast.packedGroup 6 0x19dc1fd45f589da0c6c48645f18cfa1a2c3448aa11ad60c2c52844ed8b82049449d89a7141629d408685f1021a0c0418c8aa1025e13b22f8d2cd138517062e0893a8bd3033438145c1a85e269c5b18a7504ca1f6c5178061259a2a8405a81f7184204bc3c687630efa352c16182208a7b16dc73845238c1e50d2276cd4b0ec21e243ce82e7093709945174471824a257c4e14441819a177a1efc0b91dd50f761658db487471cd42cd938f074507860f08b2084f7085c7f941e1988a26d20e0c1e103ce3e6a0b3cde71fc2085c7bd407f85d236b202ac551088209ec03f81c114be0154121849b04e2059c125938f15b2067455783ef08e24ad43038437023242541ef83dd276e1d148d1882918290f761ee8e6088e301fc2388332893711c40e0844104f6015452f807f06d20d9c1328009194a0bc4275849b271e2b640ce8aaf132639b472b8d4089370bc43524471838209ec02a8a5f17ca01fc3f68cf5033a2abc35081671ed60c6c4e5444180fe4c12219cfcf043a4482199d03922690af61b381dc84f717fc2fe807f01fa152c07e82430bfe17f413d8cc3175615f213dc26d172901fe2a8807e83d313fc698407f80fe2f940e0827b0c0e17fc39a84370882251c23580cf03d20e544468183074622b470b41e9928e033c2348b1122ea10cc2b9407f8382138c2fe878304da03f41348243011207740f4805128e20ba403f8ca7225107a65ca8cc30d0907061378243003209ac0e08a5f00aa2f9421b84410c0e32241339363057a0ccc05c8c8904d609bc0f4851f0c9650ec0114333a60a44a419682cd1a4d0af60e0801904de01542208a5f19124d8c30385f317ca090c15e826b04ce32249828ca5253e44a4199849b25010af600c81c104de01542208a5f19124d8c3038437048609ac1338c8904de07a4291870d026a008a0f4c26f01aa07a46ea8a8d274216dc03384711cce36ec6f78a551c3107a61378395207a008a0e0c01904de1bb20c8c973061628fa0c3c9bf153d056e05c81c10c0e17c430192c314de1b940f4414d8552015e066814d18661c243928b9d030e015c05c8485265e344437886b909fe17040ad83ed150e2aac0b9c2350491056e06686f10a7e29b20a6c14d019a1b620a6c14d0602056a0a6c057019a053416d82bd14ea02f4547414d819a015c7b585e90a7e05cc536869b0bd214f40c3853f019a1c945ce805719ce0fb416c84ff198205349d484ed0492268c08c930482e7015c0c385e90a7e03343928b9d196206445c2857114da0fb40b98dfa8bd3033437841878172061c06686f90c7221ba0c3c0fd030d015e06686e100ae14fc2fd40578172022430d86fb030e091c2fa85e900ae45d4509864709fd1bee044861b01721be639385f50bd21fea370c5df09c517ee2fd81868db708cc87e46c596d61002360c47523c51ab64cb806700ca2392342c5471305014610180510e6d19fe2a8809d089d0e3e396838e8c6b14e450043d18c6a0f44715463587a60fac83f463386ce1552317c43908cd18860ec896f009649322fcc0a901322fba2f7c6850cb11796009801b03f621fa2bdc577052208fa2a8c01900dd150e3568b4a89771cb482e42fd8b223dd20a5c019256a091c17e814b048e1104809929f0c0e17cc2cd8019048609ac24dc0b909fe18cc568414b8882404c2cd80190fda052c557895c85fb006495a826b0032181c2208437202640f4041c26f004731549b6834715d5006600c82130046029c644826704d6181c00c82430a620ff422084370976020c101944905fa0cb416981aa85fb32245d2851f0c9e1042041c0230a620ff422084bb071a10dc0538c89253e02e430285f30032090c17b931d09363ce414388a110ea020c17e449b804614c424d83fd088212ec287c60704d606aa24dc02307fa110425d838d00321814053929f0be60bdc98e8c890c0e090c65682910666078c676402390ee0064011826f0a1e1c641fe849b0a860f249448013003637b22a1c3fd0a62333a24dc0190c5d06ee8c182128047143c00c821304de033c1e686c0803328e443b826f147215441e685430376090c06a80a704d6313c220915f0032330c296864f11de1794045874b0ef2126c6058c29043a20948ab401984de28e400c8401037615442a1826b17ca0f340538c4f0882008c27e86a304ce32241c681df063a0d8425c851e83bf0c5c0d540239912090c8948333243e246a00cca3904de15442a183cd017206ec5f2824307ee15ec2f980a704d6313c220838d1912008c2988019110a4a0431a8333174a077c507457b90ee28e22a8ca39017206ec5f285f10aa20fdc36245519472090c0dd8ce91912493c13385f104d60aa430380b917ca35fc3e48013110a15441018ce705d24ff22a8c0b91ae21b2a0ddc1bb0a9b1a8420041bb837628e405c86db0dc20fdc45192ba83771534168826f147206ec16680b904861a643508d1d0d3e0c6c39e8401076e0e341d091288a9b09bc02a86a111c20f3413586990d3e1cf4a1e8019063912ee0518be2894f36ac10d82191b75105607c934487f7290491b43c592023e1a1c7c8850d550e2620a85f8851f252c517415d82ba1be445e42818dba15120cbc0cd0e4a14fc35285ef24e1061e0668d1a8033029c94f84030716006418b868b05fe061c945800d1b51061e053929f0d16) (ReplayFast.packedGroup 6 0x3f3c9ec8d2d24be0c7c7ef8455162a0d441d34025a06e39ca000c5c5004a1a140b68de707de092c98282551f1a000402e802f1fb60a843ee920b17a614f422184391fbe51647e7405d9f1a079402a8fe31e063aac5fb806b0f0a1d2c0178fdb06ea03c439f805d02fa021a017c2a116ea1f72000d30504aa3e340f28fe11bce01547f18f0307de092c0178eab17ee01ac3c2875d01ae00047ed80d900be03bc3288f9a80bf1d2c3ae805f0e7d03669828de706e20dcc7e38fcf171e482c46883331f362f440a48da280bf3aac02f805d022e2f745e888d11f9d00063ae8de706ea03c439f805f009a00047e384a906a60cca06bceab17ee468c41c87850e9601ac0f2858518d2476404593950b6a036402e80d702f605fc5e884351f9e0dcc3a087710e7e1ad407680f1020e141a017cf8d00aa3f8c7f08585005e110c21c8fcf1052468c41c8c0f236100be0218fe1260a01c4199918d1bce3c0c0a480551fc616141f78fe5053e050c3698ba5005d05b61f780250d0a05b40ca41b385d242120b6d30504aa092c0b6419594d6372a0b6c0e700aa05c42df8591260a05b40ca8e750586471c3b991a3045a0c8418f8e2505d22e9a0cac05502e208748a182c30b3a16448e392230ee6336c8d1882922ba10ca0b8d2ab228105b65cc877523a216fc912414385ba0ba46158f9a81cf41a410e8e12804b1a140739305004a171423d854d0b8a0bc423d802500aa3dac0a1836706d20e5c00482d913560904200826d02e224846e080e3032a36c413593dd0ade06cc8c086bf0d9205b4233417185b23dac0dc8c8900fa17341308c4b23ca4a141d5887102db1d7c21a8aaf0c9e23ac73741438b8a11ec01280b90802050c1748b2f040a275c00e857119e1050e02a82d90286006c11c91ff0406159c2b882ef1a5e26ac13881d70ccd050e23d840105e201540b682712806050c351900682db0b6420082411ed630b464486a302da3cb496e814482db0eac92b8d0d0a8a15f20a1c47b08020b6427e82f100aa500c437816d0662050c0b4838d140905b602a8f2d0999050e16c86c707560cc40d681b902d205c40b682010286160438a8658828715ac1c584a10a92050c60940258b8a015498280250ace15a42b5859d23fe08141208f6b27d6006c1748319047e123413894030662015442f8cd10be112365b38c8924ae46e2012c5c5260a11ec02a80250482465400991ff27ba2cbc101856f0fba08fc24682d90632133413880d516ce2084644925f11ce495c58e85b713a512360098203165e015425a8319091912d6009820323fe0154207844f062e140a246c01327ba497c1f284cd04e10a762bd94650539039e07385c4890748cc46a442fa0424e4c6fe82151ce10a7e781858d07de3f6c25a877f178230042418fdd00f63aaa073c0e70d0905ae2df86a4805f3c0c0178f9a81cf01549828ca502d60ba45978205003a159c2b8848d053e2cdc12480e70e024d2c29e8443088a2e94327842e8a7b1b148d740e7872e0ba44eb805500fe18f40738270872f0ba41b383691b5905ae9828055072e14f4124807b00e23214053843904e20d9c1b4831b06321f741f7805517c21a842be816b18de1b5c78193c11e9514f61cb805528060cbc137805504da092403d80711e8a321421c80c91cc239cc6e58de7106639ba1cbd305194a10041cb80550492010c96a8c46872f4c1465284010fba015429e82710492029c051839726ce4fac9408d11101914f6652840104d60c6c18c8a7f10be14f424b46a58c862b343c992d88d0b391c877821d1f7112f625e8efd09823f1233ec59b0aa21fb2253c4a71d4919ae08989528ba309142e882c71e4d183623991c68c07012c8b145fb8bea23241628dbe8beb0b0c1638df28be3250473545e984ca0d9c4664093a52a024a2e0c2351711070e43e81c28aeb26d4030894889db364c08781131395126e5cb8b94891306bc0df8139162d0e0e8409065225644dc1c18fdc807b00f477e435581721e5a19acad71c390b061208e0a84eb0c54335410da3ce471a039c18716c624ec579810d04ea01cc53a89a7038a033402a83170de217a455084ef27c901ce0398acf030e0cdc579427580e6061c8b74273815e2cb20eac53b190904360c38af300e62b3c19c8a0a80e7061c0ea8073021a09cc5b286bf0aa23452139caf3068e282a086c9a703aa061c49d8af316c601bc61c87b10f122cb4086813b815e0922086c2250466218c5174073830e09c45b1818715e61c8c49d89a704e6269c0c38af3027609d40988b63127601cc2778b9e80e7269c0c38af314ea0c3c09d827502622d8c391893b09121ecc3b1823321fa07ec6a58109021a282c0b492670a5a21a4920807310d909d64d381d516b609d4111c4fd22e104ee11981d504462d6c27e89a704ea1f5c09d83ad036e04fc160833484eb2d8c0c38af30e4624ec139d249148e2d1a111c9a715422d8c0c38af30e4629d418784890f661e7c3d8868305ca088c1a18a0a844709cc579872306aa4d0c5b2822316fe2d7a111c6b1105e18346a18b4683ab2c4c5b1818715e61c8c49d81d50aea262c5178b470db607d411189a6830f126c2e08a0b09da24ec4d3818701722d8c2fa936916ca2cb4a0e8b1304ea0d0456742758c1e17c4396831b23f606c40d68b9b116e2a8420f86a704ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c5ae407580aa02e42c08d4f262644a2034c249253e32240cd80b914321604989849a80b726ac96e91911705005602e829300aa09ac94f8c890336002c13780151ac22234698805b172a28044d0818302fa32042b98a03195218b416587f11b3249e202dcd3100aa002c137805b1902008c06386471326413c1a381e080b734c42b38055080649a41c68c81028644a4611839b060a151200ac56f0ace0154124826704d64a7c644819b001603541508d61111a020c02d93d9047e113400a80690f96465403a915f07ee3cac04585bd28521d3461a8843185d016e2b38055001609bc05c82390d421a8c195814b004613f402d82cb1486236492f85450f81016e05c82d901421f3419388750052228c02d414b8ace031c2d3902b08d9020e02a8a01030615cc35086a31d850176109929f1912099c02e856f010609242d58531104209ac0cd814b080205ac1018013003651249f6823f05a60c9c46a416b8ade159c17b828527b208fc00a901d0f924fb433f8d9b2251052e135800b04de34a4011408380ba09ac94f8c890336006410985310b56052c4998bcd1042020c005405d84260a4c133826b253e32240cd800b04de02e4298820523fe142400d816b0492098456092dd1a2a004c011805d11aa4fb20b5c00b04de0064450816b13a1125662982da852715c413384950526322445b826704d64a7c0cd805504924f642278b94852715c41338577191222dc2508055049208fc94f93d90ad6066c05c8d4f0cde1f2c16c8d4d052512862b88267092b27d41028212891b002c362808889130c444e14467926610de345883f1ac614c424487fe80d7192c0354433809630c20c0c0fd0301011e0238854884714fc642440d81fa51721f5c0fd18850ace07e920e856303f426642018112039a0b8c0fd01ce483c044411184022e8a073c0fd01ce04447f0824902e20a8415b82c3055642dc7aa9085032b010402587de82e3044407e80e7228241a47f0862b10d60002088c0e71fc2090408840e784d20acc0b8819507d60acc158862b0002039c9828025007e10320b8c00106fe0acc0b8930487d709041f543cd879a395a1f5c2b30223044400042b380020acc1ba8de7005a0ac431583eb08450ace159800106fe3372159cde705660fbc15882411f1a16fc315838500010ace01282b104823e342df862b187e1a12158c0fd1fc603f4955411184d20dfc0889305032a05c6652893305864b1a088c5c505620dfc1ba811107c21a8430841118b2e03f45d6930502e2044437b87c70ef607cc842821d1c490ac613488f70cb603f426686170c320dfc2cf89330866353496382b305620874842443386fe196c07e8c4321ea167c26685dd0e56500c13485ef1c0a4c12211c3850ac24f22206c5bf194a24cc1c243e381fa361a1edc0fd04910dd66d98cd71d550026004807d01c503f607e85ff06ea21dc1fe427f909e09fa07ec3750bfe21dc49985fd04da03f45d043d9996e36dc1f58c06879b1b3c72a83db1ce10e9e45c800086eb51c416bc0550425078e60e84948303154409a860709c504d62a883cd0172166c02a92b5136e04d44a385f30e0e19343cc942720560602037c06f09c504d64ea81350aa201540f182d706ea0dfc19041358aa21cd41e6805503c60b5c1ba82430016314409a85c304d64f34386819d1019078e2a881e287030c249ac437d98122c820f1c37d00aa0b4c31c863b0de617f40f1437d80aa0b4c95a860711c2166c21b938f06fa02e443d8c730e6a0dd41218b29033a2abc4e789c7139214a45b6437da71e1cd402a8243256a32247bc82d3065a143a1bac0550cfa0dce4ec89c305860ab47cb435185aa2b6416943338d321a7c2ce86e30de6214c43d858085fb165417e432196520002028d34900a10bfe01080150b810b764f488f113fa27dc06e417782ee4ee2100c4c909623d3a0f2c393208d06ce122840d0ba103c630884c907c502fe25e85f71f79002e06b8685040206cc1f5829f168203c413381e501aa087410b92cf1d563f8c29886f708463f1c3de800b00da168c39983a7017e28a20d9c0d716821a1410080f104d63b947f092cf0b8a14c4499884b258e1f1c150877b063a07cc0d940f184ce23dc0f280a3014e09ac12380f107b22e541c08d25174103c6053820103ca000410e837f04ce09ac9678531117603c2100c20100010a7e02a85c48403379c1bf826b0b8a4c142988933158e4b1c71282a11a4d07c63428fe31fca469444f41e581ae099c80e9304838316740928963109e068c11f417f8b1e16248a0417b824a270c276837c820f152c083416d93020cec3b7416b8e0a170c4eb85ab10e50526759821d1de1050e9e28b64820f2ba42b940f184de26845138add160e183c44840ed93e629c47f940d995622f0a06bc37f0001021e9f6812480d703ec332925280bf319c46d405d80b21002018c31d253e0bfa000c001004a1a12017d111289207c2012c5c500ee17149828055004a2b64168929b0d422294200943d08f610e41244025975a365402a802f1bce39c47398e250b1600940b58e12804b2eb4712864300aa00946f38d95048236cc01b903e805f2eb46ca8055005e3f848a0908500621b4c675402f975a3654982821d1dd201547f186d31f3607043888f8d04aa11ec1ec8fc7009a168c2c385bd0482) (ReplayFast.packedGroup 6 0x2c4a144638016363a224c0b91555110600584e28253002c094443780161d2220ec00b092d0fee05c85c6834f002c0d343e9817236e21f2c0b908390f7e05c8bd487af002c47143ab80161d6a1afc0b906bd0ea600593d6874b002c592439580164c7a1c8c00b0e2d0dc6005924886df02e48ad432b81724022193c0b91cb10c0e05c8c7285e3002c46f429d81722312149c00b186d0a2e00592b8839f002c0e74283817234ba13cc0b9157509c605c88a084df002c1d2426b81722262133c0b91129098605c888a847302e4442420b817222020eec00b2391075e05c8d36829302e42d3410d801632d2075c00b128d03a605c87b681cb02e43d040d38016034a06ac00b04e1031e00581dc818b002c48240c38016244a060c00b121d029e05c8580814b002c47e40a3801624da04fc00b1271025e0058924812b002c491407f801624fa03bc00b121100c600588e8805b002c47c4027801623fa00cc00b123100364a4800b803209ac006800b04de009c1d4936d08822bac178834518a1009e00c800d03ae002c0518a3a803300c400683a9014a075c04b801900aa009c099844d0b9e031a013c031001a404c018800d05e20e3400c809503ae025c0529017018613f494f8077013e1a0435180c5004e01fc9ed820b014e04248ff85a1176203ac18c83f709de10d401680c114ae25cc00c830119fe04c453d40c181aa2c3a016c3cb0032015400580d51f2229a450b8a67005a18b42dc847d106d00b600c8055001600b40a440a7a53e003474d84f90a35009e018838d001a027c1789017004e4cca04fc01905e2157204ac031071a006400682f1014a322480988c1086a4e24a1e855d004f1a2c0134077801a405c06283a9003209bc06686a10d3e031c1c583df15bd00c604a800d03ae027c94f8c8901d2184c05c80c10062031c616800d1c02229493f8b810ace365a018c09f0172025405380190d424a7c0068c890c26075c07480310182003400c8e0100ee49fc5368567050500c600c86a30d3600340eb80e90182031494f8c890c26015480e8e431706029c700826b0062092419383dc814f30b4006409f8146003204ac817001900560868fb4801b00640068015014e0154463801501ca090413380a704d62e545008cc30af2151c1ca400d802a029c135801900aa1b2c006832b1409003600c826b063a005404a809f01721e8413380e5194a029c006810681cb0054053848d01ca1b14410807126ce1fba0f5c87d23c9005600a81eb04d6465a063c40307c2031a006c68b003200341f4823883d709ac00a81eb0ccd08e600c86a1175e100406384f11cad07ae644801900aa07aa072c93307fa031e137800b01ca022405380c715d60054005826f04d609e49b640c7801602240538441018d03961458bdf018f3224063801904d6015486c88e701ca1a520f5d25701cb003419540c785160052043c041010d01d67d9821d21a5006600c85310425006603a826b07ae006203ac075018e029c133929f04d600641e584d50ffe10dc07288a71fa64b52072c00b04de08e4410919e80eb09ac00c807508ce135203ac26b00ea0062063c26b00320f2c52c846712fa09ac00c83cb14b201d679a800a8033006405180a706dd006600c829304c10066133837100ea098400c826f03d608941c8829d0606031c40b8e9d247204942318471071a0e2c4e1935b07f60a3c3d885770c1e1e2412781f503ee03944de4303860611ec109430384c201d41b88391053a099c644830302f6075c58182128607099c644929f003214cc1f283ab03ae184c616866324d6011438d429d84ce4a7c00c83031bea126421b829d07560f94935841518590f9621b93bf04ce322400c849d075649ac2278d7b0a8a33b429243aba77e4f644d18975086a0ff214ec43703d6099c00c80c7102e26541f28bdb003a0a741c592388723099c130819916150dc6178837101460dbe03a836e86e30bc403a8e6506df28048c28ae685e3029c00a429380320922095c0b907f501d61308019052634a400c826f05e213f44b880a7253e322418184371bea12643458d63093a04ac2dd866d0ce64c8c1248c4b134601d2178c7250ff20c0a149c1c502f6098400c8d2884c30984145c0a716090986137800b017209840eb81c517be03a4575936d112609e61a28a6484c3098400a848a84c3005439c4239801609bc4108a9c83d31a840cc41e1807e1b442618046833700fc595416b86de1e1c37b414b80aa0024124408b84aa0bc413883670e5a0c6403ecb0313ae01f2004c25505e209c418a836706d21a444eb8008810730ec101406981fa500a02ec0fd10dd013607e8e1110dd00a6224945308a5008e58d8b130a522c8200ad29f1912066c133829300ba005402680290a62015405c932307fa09241378c4b0a6209ac00589d1089a2e5c229802301022e1a026c05d04ce0054298805504920a4c034929f1912066c18b820313ae004c00e9449232a10043508cf105b100b6016821d1f9a3f5c7d18371009a01b413c81e7279d01d6371844e80d3005402e82670053159c498401580ba0154124829304ce09ac94f8c890336005418b806900ea19dc0148b950656041a014c6770ad2002c13780b907220e2c04182390656008c04591f700520a2c1d580a18c9e15142b9408b89e207a2041c23f0042)) (q (ReplayFast.packedGroup 6 0x2fc49c8843708c613cc69f41458dba08ec33a80cd0e4a05145d488d50d12049410a8e391386418c08a8a10842b19d406684dd024a1c9436e81450d121a1c46a86610cda19cc10a82b9054623ec13282051b05085633a80cd024a08ec132820520c613b47b282151e31137633986dd0e4a19d411c84b18cea0334333435d8cea0334092423b8ce619d4066872509b6137411d835d096208e44ab44b1847212c21aec66d0ce61774039423b8cea29d211cc661028a0d7411d823889d719b433985dd0f21137626d8675019a1afc26e89c714920ce452944dd8d7e136c33a80cd0999136e1368186899b255c258c33706862782256c94d067225aa250c0fd1699125e0548d46838719cc0e1428381fa0a0a249c0551935122e2eb8b70827f15a409f443b8096151a154c2a90e11106607e92b68747154426642d780a248b2153c0fd0c790a9639285ec84e30a84153402180421b0a037c06f22d5091e2bb855a83170a940c54005895a0012121c3132841078e3118558839315a42b6413f8aee106209ac591253a16cc95340ab99621b54378409b8d0a184475384b1180901462a8858901fa01441bf81350001014604d858900a2385c16b806f01fa015420885c50876033c07540518b2a0b5c028858b00de015449984df0b62460c6a4827080a315442c58051028204fc0df80fd00aa0b5c10485b10b5611b42cb40518aa2162c0378051289e13ac346827080a30154354858b0d12165402a866f0d561cb416b806f22ce124c028409b8b2a162c03780550486091c2a885f3074602ac16b81e301361aa4a0f85b11769026e037858b0486091c2ca8551074602ac0f182d70136072426e87fc83c7125c21d917a83931544123859505ae01bc2f9809b176a16ac34e81c909ba19bc1d180ab048616242c584db03c62d243f394148137165416b942f00de18142f982430b1203f402a848b19da4d2c04d8d4d07d24ea204dc06f048615442ca83a301560b5c02a82db023a166c2c584a1013616622cdcaef0136459a2ccc0fd00aa165e07585c48b2b01bc303838e8b1701542a884ff0ad713c418340ab8156351a25ac6b70185122e02a82d5071f15440d5c29f06460154245806f0be6181411c88a719da1a9c39684b5071e03449a48bbf0b6234cc02882710bde0a440d583a301b229e20d5c48b00aa33b4037829f0be6181411c86a70e5a12d41c793490b6209c41918d330bde014414881aa871f122c02a806f0be6181411c86a70e5a0e3a25ac0fd01aa090c87e448b80aa084c191829f01fa1a7434b88bf0fea122c21d80ce89170c8c26e859900aa36a4245812506e61cc4208448b848e0c8c5b4917b0ff90f3623b8018853f0a7c07e855101d50f0e1d081aa871f03f406a43238786054e02a81530b3201bc2f9838e82a7054c303832282a703f406a80fd048601540a985510969054e191815300aa472c2cc85510be6122c17b8cb3036e06fc2c5855101fa01542b58b4308da03ac1e686148b1716640a980550be6124c245456b8ad615c42c545898c0e01ba0a9c1530b12436c1e1458b8486246a2c4c55105ae00740a98203052e03f402a8233096b0eec2e241538aa2054a249c0fd07d209c20a9c15307870154354415380de03f402a864d048649045a18661100a09c41f48ccf02a60f0c06a43e983fa03521ddd33f01d501be07e805500de1712191c0550d52154495a859901fa01545a1855108820fa49d386090e32091c12193170542124c1f083231bca12d4a0f811f06ad0c8ea04832322ce0b5a191d1ab06460eec287892a892703f42a8844100aa2d0c1f4854b15d23f7c85a821b227501468c1805088e71a240eb441d877e035214cc38d18310a5e14b8b7b0531044608886848707185c19341959b2a06547b5429b86b202d43a140979336018404b41ed84ba03520f5d1830d89043618a82650405040e5698c70807b040c239803c817319d405c81eb019a0434326829b0482330c58c86a1236d07ae35f8241065d02e602681eb01aa1ca40f580cd021a256c2a381dd009a015412083670d121a845d78be1030e102c0f680b9074a390c1f087dd083907b633980551aba2ea437180f317920e94586838283d7124c066810d02821a845c08bc903d9052e63e89dc802b00ec00a40b9817207aa005c00b0295022e005808a8013002c00440578016015a035c0b900d510ce00584328303002c0c0452b801614aa16ec00b05b901be005806e8b0f002c408432180160c821bec00b06f904d600581348b03002c314433381720cca13fc00b04fd00be05c802e8af7002c2f44575801615d20e1c0b9038515e60058abe8adf002c42f438f81720e3a0c3c00b030d01ce0058072857b002c15e415b8016056a0a6c00b02990e260058388832f02e40cb456d8172172a2aec0b90e15106605c84188ab702e43d3454d801615b22a4c00b149d151e005946e8a7b002c49741ed817207b2298c0b913d914a600587be85db002c17644f5801613d2292c00b1251146e00586ac8a1f02e47004507801628f2281c0b91add13e60058d4084bf002c12f43ed80160fb2271c0b90ab5132605c8d22897b002c4ef44b581722272250c0b91919126e00589688193002c064449980161f3a24bc0b919bd058e0058162891b02e449e448b8172511223ec0b91fa911c60058b2888cf) (q (ReplayFast.packedGroup 6 0x1741fe918305fe34443928b85076e0984506806f0a1e0d3a03bc05500523444940802900aa47943c8802d0052015403b84ff0e4a01745c2814d057a344435c8d2507da01ec07980eb260901ee5a9825b015a378c6fd4077829a01540168d2506362e5202ec02d0052017425e814d09290176016802900aa34443788d250d721aec05e928100aa01ec15e82492302076c6fd402d80ee02f401680290aa230cc24280770de201ec1fb8d1119da01744c783670e4a21941c586eb16a62f8203bc05d04da00b40c380290aa234446768367131e09845068c330d761bc439288af00ee14dc2ef8125194633ca03bc0770052022c014802d0aa234441308a0d00ba09b40c380a30172030c09293d481870aa49ea40a380ba09b40168187005215446888261141a028c06182a90249030e3b6821d208d028e014802d0aa2028c05cc44d10c9028e03b80290117177c5364077805a1544014859300ba263c64c826d030e3444676836704c22834619848509de1bc429386bf0e4a22bc36681b3024a0aa465d884f03121dac2ef88d704ca268409480d308aa018448a883d146e2bdc722405d805a00a42a88d1100d200a401685511a2233b4619848500ba02f4249805d0052177c06a802d0aa234446768c33090a0c7435c87251a020d7c81583e9074a4c1202ec0d5005200b42a88d1119da30cc242831d0d72219402e83f707160d7a02ec029005a15446888ced057a035435c86bf23ca1c9402e855509a2034405c405d805a15440148c3310ca3444676812501aa0c748f2805d05fe0a64264405d805a00a42a88d1107fa21940928261141a1bc435f83cb0d9a11ec8dd843d00ba29d406293d500c212b44b6405d8b2624b42e8807700722a8c3e3874d00ba4f5426640778ba212cc63d8245133e3b2202ec0db05e24f7c46482af1e4100b601680290b12053402e898f193201dc1bf8911064101de014858900ba263c64c814d005a04940c3891108e215bc3428e251b9639d407882b480bb00a42c48d11029a3e52016c05d005300b4061802901be028c061802d0cea00a40a988ab100a4e6c1ae84eb047619cc06687250dde01dc130808b1362284419e85188117418c698882b0116203c29440a3818600b405186bd05ad028e0618029005a028c06fd24105ad028e33680a325aa005c24f8673179600b41ae8675019a037c2b792771395037e0618699005a19d40148153115620149cd835d09d603840e189b1088e13c2051c0c3005a19d40148153115620149cd835d09d619b4339872501461a6437784e301be26c42788cf90772038607587dc81bf1aec0618029100a00b41ae84eb047619cc33a84710ade382425284f1179203fc31b9304814700a483a856a8053030c016866d0ce61a5c051861f1aba0a940d880292056240a014c0df0146235435d80c30d2e34ac30f802d019a040421580e1005104061ae80cd0cea08ec27586a101461a5c016861f028a235406f84fd141a1b340804145872a10dc2c0848882030fbc2be890b095e270c7ab8f031e960adc9e040e1934609bc29440df8146235435d86a1018600b434b861f115634ac1ae84eb0ce619d406680eb16fa22a413880df00522f2c64140df881e2ce48458a5c817302e498240c380a200b439286ef0d7e12c205cc391072a0d0c24c40a3805a19cc3368149053e4df203bc02d04760f2c1308a0d161a172464989b1248a4b1ca0d402d842a037c05c8675019a0494016823b02260c4403089c30d42373a016c215019a01dc0168343003101de3368673028a052405180cd042a01dc061833d005901de06f80cd042a08ec08980b90cea04943368673028a0efc070802d044a01dc12880a480ef1e343b183111386072c18c807681c319b433a8457249e0c640d6836c81bf00c4066895d0cda19cc0a28149134a19b433981450bba26cc3368673028a0efc4b2866d0ce6051410a8343039a17740a48437067a264405b86dd130e037c41d80e112fe1d3c18c878906da218c0d6930681bf08ec29381450c1602e433686730bba052421b82150686073419e8991130e02dc08a865b0d9a040406f87510e9e1d5440087890fc22134265886324a211646af82170c61040603289990cea0334092866d0ce60efc11d8085134214e44d78101043e3d947af84fd090226b210fc217043e270c350831913ae3afa10ac67512e619d406689cb0cea03143368673028a177433a8a7f028a19cc33681490cea17741ca823b021e0efc3058215087e295a10aca1f244e107c9808a3f0e9e0c643c4836d10ba06bc0fa87fe817319b433981450bba0efc0a4823b0cea033427780b9072a085406284ed14fe287c21f841f14ae201451f4215817219d44b940b9817219b433981450bba107205cc66d0ce605142ee80b90292033427783bf0cea1c4c541872506ce085431a8388842b19b43398145077e19d427785dd100a275c06680b904762844a168149072204949c882ad022612a44a5894f03ee405203cc5cd00f102e62778675019a049410a86750cda08ec08a81450ce60efc3898a830bba0524392836705460ddc15c80b9015a027429c838906dd0ae63738248854719b44028673077e1c4c4eb85dd029216a467c8539074a00046c488b9152e3c5210ac23b022a051427788050cda19cc1df867513ae033409285dd0292) (ReplayFast.packedGroup 6 0xf12070c02d01fe039c1768507068a0df2001c72b056608040708003062e0c6c395810109de01a420082a711460e0a070c26d07c6041c08180030e560404277831d01c204545c9921109c2186c10041158252041e0838003063a1a2c3958103037a0404277928b005203844708bd90052150443d8c590c820452094ca5b020104562ce80a70c9a1f240098246820f040427784028207000c395810109de0c7494580291921040613689a10a7a2b9c4d0800306020404596802d14da2cfc089939c8203040c5738101140201a40ac8d692765040e0018ae709362684180802d1536409459f410180060404395817900d210640ac80f7020d04060bc826d005a2812001c0030332084c201862319c5000e00180e681c303fc070400384da0f5c57389a10626000a078c72b25c5038600f85e707b50226664827480a717d46df404d8206098a00fc0f1003e100c39593e90562186430b8bb504da01340b880af232d007e00f80530d8a01a407381e30111014e08083cb28e2090413680e1003e01a4078804d01fa18ac6b08747020e012c9a5803d04fa014a080c01f0e5605c200fc01f01c201a4026826d015e09a48cb80f78e560c5c803401f81c203c4026801f0c4609b412080f705421a841d184931c86177465d80af1a3203242fd40f7803e03c41fe874704d2038407e8d610c460f2c078862b015e027415e857900a6375c01e40538b7e0e1450493ca803f03fc034804d003e02bc13680ad048244a46309196803f03c400f8933015e039c026837d13f609b41a38506803f006c00980e7009a0df407080fd1ac203c43158053003e308c13685070026336415e824101c61d1c212803d212a0d145048cdc81e303dc07880af00e103c607880af01ef09b407b80e1009a077c07b826d048201a4026832f050a465a07fc61b056103de02180f7088609bc070804d04da0c74158861904da185c1938bb500d209a439590070566039c07f80fd18460df207fc4fd097214742b940f780e203c620593e8817303f405c8d6081c3103439583e300d226a412080e104262c2c652900709fe232c66187ea81c31cac15388a7116a16746c6821280ff03ac07882d10d42038420184010aa61674022807f1a6103c60788213074a014407b884f01fe1f2a078c0eb080603c418340f7842603ac1d2805101ee04944b18101268a1594099410192c632ec07c80f5022a0ff42ce82f7005221ec10440f7842603ac1d282cf0202007407d80f501ee04541fe81170412080c2d58255065a14a40148483276210e428f4117859e14d208ac5ad2305040610980eb074a04040918d5b008a14a412a901c8203014407fd42f01e7035412a813a81e30dc4022859d01d60e94277843709e64904078807f0cde03cc5f88d3f08c503ce07583a500a22e045d984e5035e0d540538421042608f453940f1a5ee4de488883e50a760ecc995847280ff0dc4277884f086e258c27985030a8601fa070c8a50805037e5bf80d481a705f43ae874b11da045a023c2a1239d00e61fd81d6800b1b441648004806b000c71a4005898e04d2001c0d31c8200e471781811c7e011c71985bd006a38ec36b8ddf10660b1491289c3000a4f0441c8e37000646a445284130e5d034e01c8e2f030238fc0238e33006a38ec06989c31066377a069c0391c5e060401a804701a638fc71e85851c6638ec36b82411c1634e419a818481a7113c94d8582808f00d471d80391c5e060471f80471386011406984391b5e38f42c2862d184e210c3bd80df1c822e3470e81f31bbd037e01c8e2f030238fc01a8e3b0c5a309c421877b104a377a069c039033238ba023ce3d006a38ec01c8e2f030238fc3168199087236bc61388430ef60b846ef4035807238bc0c08e3f008e4ec46d78e3d0b0a18b406f89c3006a05f456d80d281bf00e471780470b3a01141cd8e33091e38749d88daf030238fc6ef82ab0c49011e01c8e2f008e110c0cc4047808e00e4717804501be0a848d3818a81bf377c6d780391c5e060471f862501a738cc21a8198808f270c72080391c5e060471f80471b5e034c71988d1180238da069cdaf007238bc0c0808f1c7d011e4e180391c5e060471f8e410b1a09047058ddf10c21b4c00a40398072014471f403986fe00e406f8e3b1bbe51e436b80d3008e0b02069c0e11bbe010406f8e3b06fe130c25b84ab1c8238e471b80d31b3a03ec69081c723424b1a06fc37f01be0dfc01c40e186fe00e46ef8e2f1386037c71d84c505861e0206fce2f01c2037c71a40e19c5e0a4c4e18ddf05863cf496340df9c7a377c1208e070335034e6fc8e3d0422377a01cc213007238f43168e34807336bc7178ddf01a6382c01c858f08f6037c2f085611c7a34849e440df9c5e21043e28d2117fd034e01c858f08f231ac50481790542045422e40cd95d2152c20840c3843a40ba05cc2690405022e27b837a80f70e7422d40778eae1da42d281a92679017653a8a3f14fa0de453d402d805200b402e888702b634a202ec02d011600a402a80770e4a01745c283cb1a4a479418d82a10f220ff403d83af0bbe028c34292c71bcd028e24c8391067212d2045c02d005201546198077270a13bc392805d170a344413086f10a4e34948f288af062e1e441fe83af179e10dc030852a80f700b4014805523ca01dc3c883ed062e)))) (q (q (ReplayFast.packedGroup 6 0x29da09cc9ef00a2135409c8d1301e62b9a09ec9ef005a2bfc00c899103a201843b387af2566135409c8509156604f4039416195fe042409ec38715f607545734139827204f42988cc082bf2b841e680e882af262c576941d2692289209dc823042504de098810f09e60542045c1d117fa022a08dcb5301a903c61b4863281af054c3358162819f0b5483c8010818b060406b40b3859a3042044c2d306e60042034c04906d20d9c08d808900210176014854a80932d5c16d8010805702bc0ec9319190a2874022826516760922008c02b060203c400885c4805703140788011000201440bf802b0092295c4b9804f8e46018421f81571106037425f80b30eb1012607880c5002225cc1328a1f083e0c6451f402b92e605ec4338a57018a466c0308034802329b40c2813b002211ac1008a1f06b2183c01584ef005a2a0438f804f00ba109c0248a3f14f6332c53b84d708fe0e7423483fd03720e2c0344049818a061409d8011040211ac50f83590c1e00ac277802d15021c7c027805d14f628fc3418809100e1e3c02488630d6608946538a4a80bb29ec51f868314fa0174358880a809f004411d83190276033c109402b84762014062813b002211ac50f860f030a080453d8a3f0d0604dc0fb819119c9004611d813b14da031423a84770836105c10f88191036207c403878f002200ac062847708ea08ec536813b0836105c10f881f1032201c40d878f00220614a119171143e148c51f402ba0da201402e401194fa225c44d813b030a13bc27e805d14f625cc26d8319026222f40e884810dfa081c1ce9349143e217414d81f5073e013c0b0815f1bda1f4c0158010843f04ec536841714fa101411d8185043e00b427e8a8114f6136c6868d3c843f04ec5368417005a343409d8a6d082e29f42028185005a2a043588505043e29d211dc23b018a25cc52b813b030a080453d906d047908ee0628a57030a25cc11d84ef09fa29ec11ec131173d08ee0c280c500e604ec536841714fa00b454086b11a1a101452b821f0a0a207c3dc919b111d087e23f84810fa229ea103ca7b12e641b426942018fae06fc37a41f38ade0d2427c41a9a2fa1fbc17140ab85be06a2037c729183e01ba038c50b14c64c842bb8be8801b0dfc00081f300e210e42218ce901d602ac05780cf0ae6308c0068e16815733a405541f380e20e2c6c281f30402081c09a823b043e054a11dc2650692062c09d420799d201c42218439071636141fb862f1622033c9be864f0ae50806674804300e2110c21c838b1b0a07cc1fb82070c5e332c4bc870d26fa0802103c071030e081c10fc6a10889081e09a834702a507ce03883f703e600b41c58d85040e085609a8153068e061a103c38b1b0a10e4021862f199625e43868201852a44a20f9c071071636141fb8439088600b40f6862f08d21c141d841ed8822077e0ef813283c706a409941d384960352006c00d08ee03820abc1d306ca1ecc3b1815726b9077e09a852f02a5076e9a480d483af070c04a8863145101fe6f7862d1be1000e001807e81e7000c07940df8006037a0e6c00303d9028e00180a28397000c1dd400b8006002a004c0030011070e0018b1e837b000c16e41b38006161a0d4c0030b01069e0018b6280e7000c039419b800615220ccc0031595062e00183ec830f000c24c4185800611c20b8c0030881058e001843682b7000c36f41598006069a0a9c0030751051600183a48277000c1ca413580060e42099c00306e104a60018bf0822b000c4f240eb800603aa07ec00312cd027e001809e81f7000c50a40f780062a9a078c00314fd03a60018afc804f000c01340e7800628ca070c00316e5035600180d4804325e409f93491996008205dc31f2751006e080801b1a6102e61f092fe814f0ba414b402f81d21754053401f92f203ec2ae4003805a000a00dc1331e2d000e136800301fa007c070802f08a6113400d862307461514063851301760ff2017c01b01c2000c05c8545086a0e2c1c683eb07461864063802f01ce17ac5f58cbf000603841d183e3003e14a4182805b00f20bac18b8b0881cf000c07083a30c3202e41c6843500360e2c01782830a8a007c33788b5161102e600180e10c46007c07e844f01720e8c45a81148173000c00f80e101fa113c1c585eb050602e480193568173000c070801f01fa113c311811480d309ac290843507bd006e05c806900361cac1f19007042502e600d800301c204a41c583e3074617ac14188b50d1d006e136800301c204a41c5801b0276038403486a1026a100200dc00301c201a4094838b003603c418e85dd01720a4462640b9800601a400d80f1099e2cc200dc0030bbe0c5c070812907160a0c6c0801f01fa0924458844f22de2fac1f183a30c2e08fc6aa91811372457c0348d1f003618fc07b82a1028a05e4001801f01fa113c29380e70c5602e4446810109161b4c56d8163207e19c20a2c4ef27d2000c07084ef080201a4094838b026a04ee3378282826b03c418e88b5040e211a099c4ef02ee08449f84129800603f400f80e108a614ec22686230e560e8c250801b1c85040e0818d60822b007c07e826924be0922070c26d01c1041e3ec8c9e81ff29a435086e881c30ac4070832b0c32185c016870d0c3a03dc5da80ff01fa3584073837d02071b4c080cf8711ba) (q (ReplayFast.packedGroup 6 0x26e4894401781d600941d384d90135000e0018017002204940c7801f137206d468580230d420bbc175822a8047000c0928017003e26e40c9818f036a342c3ed805102a1007e0118003024a064c4278051003e005c02b857904ae092202bc051002211841d6844d005a15041828b3f067e2b12011c003024a005c27f84df137213640c9884f003e004401186a100ae016c0758d9480b701442c9817908c21194068844d17062f140b88b2d25ba1a141ba809b27c6331a02bc05100060494351801709fe137c4dc81930312063c00f91a70492124c27a825700b611941dc84088047000c092801709fe137c4dc84d900a2015c0c9801f10ce008c1e089cd08c203e42268f2f0a81008e0c980510022008c8be8c5d128a15c409b817080470044011846123ae03ac43d9176804701442268bc51921000e0928017000613fc26c8051003e00440d28171165a015c01186a100be112c590402380a2069459689a102e2219c3fb830f15cd000e1e5801f00a206940bc8017109e000c5968023075a13640a288310d0a0dd40bf82bb00da447c255911a8047213c02884ef021200b4011826503b2219c31087db22ea45ec03c816e80472684573819912e214f40aa4003802e00440208241031a012c2b291a70e3a04e48b480f50006219c299846102b1007e1bf8001003e005c1fb8353018a10540228231001a0044075844f082e04940d985df14d22fd4011806308cd007e00b8415008a08c41fb8353002210d408c822a802f049403a801f002e1a8c02586a10aa200441248b5304b208cc1ee822a803f01d402586a1002e154406a824903b2053c022841504fe28745608d2d178a0e2c00f414f87fa005a03cd2dd00f22e0a09ec86701a901d600b807507f902c61208531016210c42f2408181d2084c0e3852880eb005c2a8800d082a092406780e90381005e0928017114a053c9a240178022005c0ab807500aa012c0b28b550de22c8409e834508a200642e98081169d01d60e2815700220afc590815d006a01d432f851a82bb219c39c415780221a84014886700322cf432e40178022005c0b286a11679005e0c980170d4200a4433838f02a303540748248802f064c00b81c50356092443380e901a9005e00b819300aa2d5402b81511372095c06a87fd0632067a0a8cb21197603e4436801105d60c7426d865f0201005e0a8801702ae033c00884ff02820c7455a822a82af064c0678b550312063c4dc825702ae1ff402d8b490ca60cc20abc01107ae29a20a8d389024e053e07a87fc827b2c841a2833f15724b8400c41398082469c06741378fca367a098d233041101d603a803480a70e4c7b580db07e2014a074c2550425036e1c98ec480cf03ac2e2406580ca019c01840b78d5e51d2045c0db00fd01ee119811480ef07ec17d82870a622d4a00cc07b15c201cc00c84f71321006603b807b01d22b842db801900ca073c0168aff0e3e262c576941d144a01cc04580b700a2354a045cae102be50c4277801907ea1f543ab87691322043c04540b7816e01dc00c807b15c200b457f81cf01d21c7c4c58aed283a28940bc81310d421a5c09b91290db60be48c1413780ee006403d8ae1005a2bfc0e780e90e3e055a098c077003201ec570802d15fe03a40e7871f283a28944c58aed269201dc00c807b15c200b457f80e9039e1c7ca0e8a2513162bb40bc912904661b6c29684e6816f01dc0168aff02f2466203dc07b005a2bfa03dc0e900ee01ec0c3801915da02dc09881cf13220184980845b0ea21d3c1ce87630f1201cc09b834115f22acc9df93ad1766037c60b81b7241221a2098c1cf003213f44c8807315f2018498092c9026d01ee03b817900f6042e016919680f7006403d8061132101ee0168aff00ee073c00c80731322043c03d8a9309aa04bc0a783410ec22acc3c4879d05ce350c512407b805a2bfc03d822315f101ee0e781370ec2200c40a815d06822bec4f38ab280ef04c44f7807b021601dc6c880510fae06fc14e835722f60924224823501a904c64f7810b00ee03a400c899103a201840c38aed23c6116c3a8839d0ec636449df93ad09aa04b4969835680f7042c03b80e9003226440e88061236600d418e807b030e2bb422d839d277e364203dc991003201848d98035063a27bc016807b01a9042e03b899115c213dc039407b966205a4098407781d227bc0168aff0e3e00644c881d100c201ec0af8ae10b6e262ca0e8aed144a01dc18084d51d062b9c02884ff01e6333a03bc5b700c201dc3ea943107e901ee4f7802d00322644030807b236600d418e8b3102d2042c06a813190d20ba436d410b80320744074818715da478c22d8751073a1d8c9df92b315f101ee00c899103a20184074807b0216061c57691e308b61d441ce876302a204b409893ad15f1042e085802d15fe00644c8806100a204e46a982d1060d04e64f7802d15fe04e4028821301aa27ac5a94139823e0474028804b01aa092408d862708d6083411a8c2311ae2e0a085c07b13220064030810b15f204f43d18139006a0c5c7138dbf0422374a085c07b0032264403084fd1b9d01ee4f789910032018403981d101d2042408583570fae4eb40c3807b15d9042e0848af9027a1e8c4c882a113de00b400c81d100c2042c09c92b3006a1d8418b8803102a2a4c0b082e50c8a) (ReplayFast.packedGroup 6 0x12017c02f059a0b2c002824101aa092c00c8077001a33a4150803b05d2482c120800d06fe000420080248077040402e8d611a621d1c260803b173216fc3b9877923461d745f9822d001e2f9a017c077000a02042ce8d8500ee0014040859d0c9a0354109825d04820034674826f010600bc2d8880e8107001403b80810b3a0b3c109800d0032002c6569183101d020603b821300860c94024400b81920202002c2a1000a0d8c028808305960b34005915f05fa471c02e8103111a1ddc0be8f9e81070014028824904ca020c03b859d0c9a196c1098ca5044a009c01688670e5a033426d91fb036202540479241100a401a04ad3d91a6a2e6c803408f811e0524237408f89de084c0fa837f00b6113c3c685c50a4e200405584ca81070014132821300371cb43dd400581060b2c8af82a1059a015417e91c70eee211406a8249046a08cc12c811b020201746b08103111a3004002808f0ae601dc166810105960a8418b855f2752006c7db8b83086a235a041c0d500ee084c0628b528103278c01a4077810601dc040826500220154040831d05d20b0c479805d01f21bfc30189fe810701dc165808301020b3404a8f8f00e50256082904116fe4ea2041c31700ef020403b808301f2000c19186a90dfe08cc12480b122c501de150809b059e01dc05b80b9060e293425f821b0432374a03bc2a100ee02dc11391831172025203bc081044e026c05b82a1258e0bcc17a81fd04ba0a14132801900ca00b434e8677006a341403b89e281371aa404d82db0542029400b80a30cae0362052c2db002e0a8405b82270822209c97f91830eee327c42285e281370a2416d82a10136028e00b80b708220364261938b193e4b1a04dc2a10f0202da040c08101aa0da404d80a3000602d2051c08101360294051801101a30b0c02e40c3890e083c06140b5900a06a202ec05d043a1f8a052c4db01a9028e0088b7505d231b404f81e501f2469c009814a813f00b46d4409b8316020609e8080812b4b1c05b408792423bb2040c08101aa021c0018095100a45f204ac081010e000c3544087810e0204113820300264c72043c081059e263c06a40818102020a031c0d506c60a8405b82272306275c10280630b5e0c7c1a6834b0d3a136c46a92c723da14bc14083d88107004415b82c3138502061138ca5016e0a840288b330c1a1de43e2893317fd01e601488e080eb0994013406f869227ea02bc10f13860c2c5548341151100ae184838126de223a013c02d146a259406a80a500c2009c01a831b002228bc089831906ce0744515802d00a21cb40738a2100ae04bc057802b1a961d943a9833f0d82288c516816912b22c0c00b81a91a62313427b84f30e1a28a42a78a30804f0c0418583110022288406a872d23f606c40d78a2b131e20144fa86010ffe19dc2778287194a009c3fe849f00ce052454a405780ae004201cc4fd0402106c01c406d86360042034d42f002100e61d683f9027e29141c68038804f0c1c01380d500a228ac10980690092033c00b83d50492113c9ec8b9b25c22bd2034c21301aa009c515872d005a50bc27e86970cde19dc8fd81ad036204ac03480170a8a022424e81c902b61b2451a8a23068226ea034c1ed0b89018e101808328920222013c02700c601a400883730c9a00b44698b0a80d3000c18340638022432c0018048804f03540138ca500c6000c2004063872e00444d8805f8d42233a013c0d506ce01445158d310006009c057895919824ccc3508249232201a2013c0511ac20a3c6988003004e01767858f1b041e374a013c05d004e1f8c6df405d8c5a4e4202bca35069226ea019c39302ed009e013806101f900960e580d4803f035c0994017804a003400b82930326097c12080410796000c1508d5b084a512407a8c1d00660b4400f80570af6028a02bc46b031500ce01281931ab603d4006801707fa000c04381170375009601280330602015c02f840700ba01ba02fc05700660c0401288670a95015e019802500322e442a080df02da009400b803300062e442a5818f1516035410580e3023e15440b980e48067000c01982d1002e00942a884ef021200b40c5831b0a96082c00c811b1372040c0968057134100ce012800309de042401a802d0a96219c06a8019041626e42ba812d0e421fa44d04025804a14a400b4025804a00cc0168544806700cc07480d50426000c02f8b9b02ea1b24803836b1605017e019821301d200943e59449152208fa02dc24d04a2093c05a860f013d00ce01280030636512415e800300aa005c06a824904ae096401684fd062e2e0c2a285150ed5009600b8527000613bc084811d023e062429f853b00a2009406a8019045226e4096803306020b44165811b10d201cc27e831721da040c02bccff01c100ce001811d004a03540408016804b50bc001401f8d0a4b1c6f3803303e1005e01280d5003e000c00b811f041626e427f83550282137c11a88b90396000200bc02501aa007c01680170a96151495180eb074e459c2174025800600b400b802509fd007e00b8003003e13fc01680258976219c167854b0a8a472c011c0670426105c63b401f89de04240e1801f0031005e00184ef02120c6c00c80170386007e4cc80950e46090a00bc003063601cc18b818b005a13fc168801701a24d2499f84df0466))) (q (ReplayFast.packedGroup 6 0x1fc03d4023800a004400382d10596008c6b087470a1a1c440804023800e0044124804b004651240864023800e0044124804b010a0b44165830101aa00b4940885b000a00a400c400780220c6c00280230022001c1208009111a358406a819b046609640158cab27961bdc3de91a9005a369c5d4850116463cac2888517033a1724507402b81aa0964119819b059a0024698824106fe00b46d3802b03aa00ba015c005022a032403f80008047004418d8011000e00240818d61000a035411980110012040416c8241111a34c418b93a902ee157c42b8813004a01940114025800a36fc6008de88047001427d800f95861fc2003c011063600140088007059a003c12480850602006406a8023015e00b450c8025005303241d5811500fe0372012cb8b051a07fc6b34023800a00640088007059a003c5998cab007a0c040118df11bde37ac6ee8dbf1bb6378407785bf097e49bc59581a7009e1492011c00501aa286418b82cd049219d4125803d1956008c04c802523064f2c9f7874721fa0e642168f2a804b0ffc1eb40238192359c94c83d6801f004418d800701aa092400780af087211ac016837f042a0002007c59d274a0922003c007000a003c05f84030a35003e008824906fe008c000818b087202bc222826508d60852003c00500220b646f88def1bd636fc6f98ddb09821b4c2df82530abe16d4428885710b2468c090875d0f5a37a4003824b01aa0d8c18a80bb0699001e2df8027045e08b40038265001e2f9c00c40238046092c0c54023804e0dfc18b8001267e0512002c051004a00141508076800b0044014802b004a008c94d8213007600dc00b8083004a10440588213194a1f0c0148023253602dc41387790e9600fc00284a704921ed493e92c707a6399a01dc023000a2d4c12a825b04ca0104349803a806f0c1c1098aa5287213c2015c025000a0222014c025000a033a012c005004a004401486a105b2005c01b81011ac215cc0158241001a1d1c0f080c28057004402e802a806f001435082d9002e00b418b831b0046046c0e689eb008210cc1458b8303ba444423e879b026100ae12480231ac222340308037253a1ddc42281e9020600ac05e8b3e8057008c1a98d610022001416c81030202005c02291110ae6024c9e08b271f6d00a60128011004600a4031802b07c20182015c31b003200b418b8241000a07d48c1806b0096125c04c8c5f05b211cc32d810707fe070c590833b150a2614060802b157901ae94c83cf1741018e014802500220924004801100ba018696380c2805300940088023000a0c6c014824108160b640258043007707741d08b9480530094008818b0636008c002824916a6066c1198d61111a34c401b929d0eea47445ca8029005f0b64660859d081e09e49bb402985a202aa012c023054200ec21d824903de001401782ab25360094132836706d2028c93e86990c0201f4011929b134200146b0888d01861bdc3e3874d024a05e404693b700c2388a012c023007600bc150843b0492006406a8337068a08cc0148ac88047001401183cb004a02b40318089019e084c03b82a1258e02dc006844308720e2c407806b13e1018e01280af0482008c1e5806301020a8496383171946030a040c023004a02bc1208063014a100a031c02d000a003422184390716203c031831703160c6c8c193fe80c70044017807910f60c0c4f880a0804b001401280890492084c07480d510ce180457a4025804a062c1248b530466096411b831b005a0a846b0888d006e4a743ba91d101560b446d381d52251009605280250806008a012c011004600141c58249005a00bc34f867b0c921bcc12c80d50c02070480380d0804700140318241013a02b40128089019e2b6403b82a1016e084c963802d0102035464586010e5a008c1b040818542209c3b991a3000a092c416918307a202443d58cd2804b018c05680af04820204150802d062e062c18d8025011e4b1c5908019060202140618347039a096c8c184f908da06f2047c3170636009403283e10542001435082d9002e444456a87811c3e394470686691ca500961bf80250001020603180af04820044047802d0146245c4c4803a80c7001404d80810542033c124835114362ccc8e387770f5203a405b821301aa329496383cf0cde219c30080628103026c03bc00500220204058821900ed02c610d821d0069026e12480b10012026c016818b06362c841198259046e040c6118da70a76155a058c09b005a2c840088249044a02c4132823326e102c61808005004e03543008a9903ae26640fb878d0556249a01dc005240a087401d408f811e001410e920515b200ba04dc2490136002402e407b80f60eac21f895080bb0a844468d61006e4a743bc877523a202ac16886a100ba34c462084f701a502ae6b0810102060d6c912409b81360f84052c011000a1a8400188ce8147001403282ab01fe38ac1f38e1e81370044032808f800a29a456c803a810701044f580ca81030adc01a4077855641da01dc00505860aac6e2402f800a3e4200ac39704b602ca002c02f0c9a001400a402f800a01dc20a80050726004200ac0770052234a002c077000a00340178015059a16741328213194a203a00ac077005e00ec165800519d20bf4150824104ca0e5c02e8d61020600543a3403b8102) (q (ReplayFast.packedGroup 6 0x644bd8313000e013c9dd40098032000c0328035062600040d98016800f0064189834712a900162a28410800701540034001800a00040058866800300040068003000a1cb42a88009008e04ea006c0050e5a0004036807523f651240d782130036017c0144001800a002c433800b0426001403a899d07fa003400580010b3a02243268024801b002c02440018016084c0028075133a0ff4018865b000a01d44ce81f50aa20dfc2ce8013100a13bc006800103d20e34396802d0c02136c12482250022008402d81e303be1e2a009c0310b3a0dfc0028075001600fc0148977002600742d787c9091a009c00680010266078c0b181350e5a00b446a802f0056270c02b818323da0a0476a4031800a002c00d8074804f2674200400b8aa20022002c551005a001c00c81d30426009c019805d000a1a4c020800b008a012c09140058aa2001c00c802d000a003c1a28575006900162a88007000a074c109805d001a012401888d5004e0064016803b013202a4079804d03d500ee044821300160334063804b0652306404e8086800b154400381d3003200b4920800500860d141a1884900762582021c551000e01240e9821300ba006401680370f4a460c02c80530086002a012c2a10049004612580950021006e125801a804f03a401340038542000a02fc117002101765a9802680a717e4008404f804e13a4008404d804e20b4008404b983a0042022c2a115c500160028146808732b4008403f8496275a01dd267004d00e63378010806f19dc008403384b6009a018c25d004d00be0028e92805700146df40298496080a011c0051bdd005e0028de6801f0c3400c4007805a00140038017001e0da41b3831900ca37bc2db8265004e2c046ec81f701ed001e0168005002e001c032803d0b6e37ba00fc06f1641005e0168009001e007c590831906d20d9c1328b0102061a84002800f00122c840e18007003e0d9c1b4831904ca2c046b085d90bb6009c0148103002e012c0d48ad9111a14349e581e702d609dc54c40179a620a8400b934d0c9a4ccca168a5a803f00b400280091642070c00382a103e601fc6f3400f800e003c01182a100061a840294015805a1972007c0050046010c0048007054232ac076814d003e00542ce800e8047001c0048043029a2c841a28018803f213c65d87ed008a2294666856706de0f1a00ac5fb01b60fcc41a4009802a001c00486a10099002600382a1002a000c01d8008802b001c00a8009003e008c3ca8b3508060a84025859d013e005a011c015003e012c00480070542233c0178022803f100c0048015000e0a841b38491003e247c2ce809f03461532012c02d0cf5007e15083670922007c0118cbb008a1c6c115401f86ce0a8401788cf008a1c742bf8400801300243508005000e002400f8025001a0a84001801509fa19e424e904704e500961508024803f001400382a10012000c00a803307fa046c01580310846114c22686a10d4614ec27e801f0e1e34248238072803f007c038811100e500ce00382a10012000c00a83f7023600cc21186a1260a076c00f403380121a8400382a100120fdc0018f6b03b60512004c015001202bc00a80090096100c00382a108160904467803f01b63e7401981a70c5a0652004c009080500c659681131341002600a8007054200dc1c6838b032e100400488a50e7632ec09380f5168a00c443d869f0d3219ec1e486f308be26344dc844e80630a841c68cbb04ce065c940804e801300dc00a80070236065c1c58009001f0a846d481a315c90026002888d02ce34c40048129034e00e406b4009800a003c03f80090061013e1988ae4806f046c2008655075a00da026c2a10006008a021c0070542042a015c0051b7e3bd410b8f0a802b001c150802b000600543508022807f00142148ffe807b03841a480fa805700ac46180068057005400382a1005a005c0118d7b0805008e00280db0bf6040410b82c71de9005e00289db0a1a0ab400b4015800e0a8400a8023000600ec15e82a1039a035418e825b04aa0bbc0fd80e3005a1a8c2a285150099008e00388c30046005400382a1039a349c46783330805005600382a1002a000c015803b80be00be1cb825b04ba03c2015c00705420054012c003063a0ba402f4015802a008e18c930c802b0054120800705420354016831d05d207ec20180430785005600382a10236049418c918307fe0da41b382a1004601e4012864d0029009600289b10946136a011c2a1119e4a043f78bd30472029a003c0110636001a00bc3bd1b7d001e0028007002e008c350802d02062c840328def0b6e0382011c005002e0354003801116a6003401180f3062e460c6708b04804700140fa801906024a4418b802d230633840e1935b0f661df4011401781aa001c008802b1ac200bc01d8249111a08d412c86a10d4600b427e8103020227e40128017023e143c2b181a102a64c12012c575004900ee12080af21fa00de0a29304805f00ac06a802d01422dfc894402b800e03540088b53001a0c5c6514023800a0c04110806509f2025c1a38018801f00140454009800a002413d8f7e8013001400740078022001c011831b001100a600285b503f23e0a004c2d10012040c698810901aa08cc11a8257005a00a428789c1005a34c41da81428053001400c80c9022a) (ReplayFast.packedGroup 2 0xa0004001800710ce00b401e801f00ca16dc0114007800a000c0008019001e00d40328014800b0004001802d000e01a403a872d0426019c8fd899d003603340d880370072052454a864f0009001e000802d00122c840e98019000601440038035068e0f5c10980f309f1001e000802d1642)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37629 : (runProg 6 (evenMask 217) (s37629,get4 s37629 0) p37629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7294,(R u1 Z3 1)⟩,⟨Z963,(R (R (R Z5161 u38 38) u48 48) u112 112),Z963,Z963⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6090 u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2796,(R Z6774 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u76 76),(R Z7613 u104 104),(R u65 Z239 65)⟩,⟨Z1259,(R (R Z5583 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2084,(R Z6220 u82 82),Z2084,Z2084⟩,⟨(R u63 Z3036 63),(R Z6874 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4816,(R Z7763 u116 116),(R u65 Z449 65)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨Z2295,(R Z6482 u116 116),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7045 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4990 u76 76),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1733 u38 38),(R Z5955 u68 68),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2540 113),Z6672,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3521,(R Z7184 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R Z7336 u104 104),(R u65 Z28 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5439 u48 48) u112 112),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1907,Z6132,Z1907,Z1907⟩,⟨(R u127 Z2847 127),(R Z6809 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z286,(R Z4434 u38 38),Z7651,Z286⟩,⟨Z1288,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1288,Z1288⟩,⟨Z2135,Z6272,Z2135,Z2135⟩,⟨(R u124 Z3113 124),(R Z6901 u82 82),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4863,(R (R Z7800 u104 104) u116 116),(R Z506 u76 76)⟩,⟨(R u30 Z1452 30),(R (R Z5785 u48 48) u112 112),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2344,(R Z6558 u116 116),Z2344,Z2344⟩,⟨(R u63 Z3268 63),Z7069,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z5990 u68 68),Z1783,Z1783⟩,⟨Z2594,(R Z6706 u116 116),Z2594,Z2594⟩,⟨Z3577,(R (R Z7224 u82 82) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R Z7389 u116 116),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5520,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1967,Z6164,Z1967,Z1967⟩,⟨(R u49 Z2920 49),(R Z6828 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4576 u48 48) u112 112),(R Z7675 u116 116),(R u79 Z328 79)⟩,⟨Z1304,Z5671,Z1304,Z1304⟩,⟨Z2152,Z6336,Z2152,Z2152⟩,⟨(R u127 Z3162 127),Z6928,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4893,(R (R Z7830 u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u30 Z1510 30),(R Z5815 u38 38),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6595,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z752 79),Z5104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1812,(R Z6012 u68 68),Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z6732 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R (R Z7254 u82 82) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3868,(R Z7465 u116 116),(R u20 Z158 20)⟩,⟨Z1168,(R Z5544 u106 106),Z1168,Z1168⟩,⟨Z2016,(R Z6200 u82 82),Z2016,Z2016⟩,⟨(R Z2986 u60 60),(R (R Z6856 u68 68) u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4737 u76 76),(R Z7741 u104 104),(R Z378 u24 24)⟩,⟨Z1362,(R (R Z5713 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2229,Z6432,Z2229,Z2229⟩,⟨Z3214,(R Z7017 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z633 15),(R Z4920 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6636 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z7162,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1829,(R Z6036 u82 82),Z1829,Z1829⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6754 u68 68) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3680,(R (R (R Z7275 u82 82) u104 104) u116 116),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3721,Z7303,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),Z5169,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1886,Z6100,Z1886,Z1886⟩,⟨Z2800,(R Z6778 u68 68),Z2800,Z2800⟩⟩,⟨⟨(R Z269 u38 38),Z4314,(R Z7617 u104 104),(R Z269 u38 38)⟩,⟨Z1265,(R (R Z5594 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2104,(R Z6226 u82 82),Z2104,Z2104⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6878 u68 68) u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z459,(R (R Z4834 u48 48) u112 112),Z7768,Z459⟩,⟨Z1400,(R Z5760 u38 38),Z1400,Z1400⟩,⟨Z2319,Z6492,Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7049 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z704,(R Z5001 u76 76),Z704,Z704⟩,⟨(R Z1737 u38 38),(R Z5960 u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),(R Z6679 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,(R Z7192 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7356,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5469 u48 48) u112 112),Z1038,Z1038⟩,⟨Z1917,Z6140,Z1917,Z1917⟩,⟨Z2855,(R Z6814 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z290 86),(R Z4518 u38 38),Z7661,(R u86 Z290 86)⟩,⟨Z1292,(R (R Z5649 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2140,(R Z6283 u116 116),Z2140,Z2140⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z6909 u82 82),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4869 u38 38) u106 106),(R Z7815 u116 116),(R Z510 u106 106)⟩,⟨Z1492,(R (R Z5796 u38 38) u106 106),Z1492,Z1492⟩,⟨Z2354,Z6563,Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R Z7100 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5039 u76 76) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,(R Z5995 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2632 113),(R Z6713 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,(R (R Z7231 u82 82) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7395 u116 116),Z88⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5525 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z1971 u104 104),(R Z6172 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6842 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4634 u48 48) u112 112),Z7680,(R u79 Z340 79)⟩,⟨Z1308,(R Z5679 u38 38),Z1308,Z1308⟩,⟨Z2156,Z6343,Z2156,Z2156⟩,⟨(R u127 Z3166 127),Z6969,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z580,(R (R Z4900 u48 48) u112 112),Z7836,Z580⟩,⟨(R u30 Z1519 30),(R Z5820 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2399 u106 106),Z6608,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3376,Z7144,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z757 79),Z5110,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R (R Z6019 u68 68) u116 116),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6738 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3642,(R Z7260 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R (R Z7471 u104 104) u116 116),Z194⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5550,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2025 u104 104),(R (R Z6205 u82 82) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2990,(R Z6862 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7748 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1369,(R Z5722 u38 38),Z1369,Z1369⟩,⟨Z2238,(R Z6440 u116 116),Z2238,Z2238⟩,⟨Z3224,Z7026,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),(R Z4966 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1650 88),(R (R Z5853 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,(R Z7167 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5138,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨Z2781,(R (R Z6758 u68 68) u82 82),Z2781,Z2781⟩,⟨Z3689,(R Z7279 u82 82),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7322,(R u1 Z18 1)⟩,⟨(R u20 Z974 20),(R (R Z5179 u48 48) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1894 u38 38),Z6108,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6785 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4334 u38 38),Z7629,(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R Z5601 u106 106),Z1274,Z1274⟩,⟨Z2109,(R Z6231 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z6883 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z474,(R Z4840 u38 38),(R Z7788 u116 116),Z474⟩,⟨(R u20 Z1408 20),(R Z5768 u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2329,Z6540,Z2329,Z2329⟩,⟨(R u127 Z3256 127),Z7055,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z712,(R (R (R Z5008 u48 48) u76 76) u112 112),Z712,Z712⟩,⟨Z1757,(R Z5966 u68 68),Z1757,Z1757⟩,⟨(R u49 Z2548 49),(R Z6691 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3542,(R Z7197 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,Z7360,(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R Z5495 u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1922,Z6151,Z1922,Z1922⟩,⟨(R Z2882 u24 24),(R Z6820 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z295,(R (R Z4538 u48 48) u112 112),(R Z7667 u104 104),Z295⟩,⟨Z1296,Z5657,Z1296,Z1296⟩,⟨Z2144,Z6292,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4876 u106 106),(R Z7822 u104 104),(R u15 Z519 15)⟩,⟨(R Z1496 u94 94),(R (R Z5801 u38 38) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6580,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3317,Z7106,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z5050 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z6000 u68 68),Z1798,Z1798⟩,⟨(R u113 Z2636 113),(R Z6721 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7236 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R Z7427 u104 104),(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z5533 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1975,(R Z6184 u82 82),Z1975,Z1975⟩,⟨(R u113 Z2953 113),(R Z6846 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7685 u116 116),(R u79 Z346 79)⟩,⟨Z1330,(R Z5692 u106 106),Z1330,Z1330⟩,⟨Z2192,Z6410,Z2192,Z2192⟩,⟨Z3194,Z6977,Z3194,Z3194⟩⟩,⟨⟨Z587,(R Z4909 u76 76),(R Z7841 u116 116),Z587⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5829,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6616,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3394,(R Z7153 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z763 15),Z5115,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,(R Z6024 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2744 113),(R Z6744 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3649,(R Z7266 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3885,Z7479,(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5558 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2036,(R Z6210 u82 82),Z2036,Z2036⟩,⟨Z2998,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z415 1),Z4758,(R Z7753 u104 104),(R u1 Z415 1)⟩,⟨Z1376,(R Z5733 u106 106),Z1376,Z1376⟩,⟨Z2244,Z6455,Z2244,Z2244⟩,⟨(R Z3228 u94 94),(R Z7034 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4970 u38 38) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5865 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6659,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7173 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z879 20),Z5145,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1837,Z6072,Z1837,Z1837⟩,⟨(R u86 Z2788 86),(R (R Z6762 u68 68) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3694,(R Z7283 u82 82),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7329 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z984 20),Z5191,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1900,Z6120,Z1900,Z1900⟩,⟨(R u127 Z2837 127),(R (R Z6790 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4406 u48 48) u112 112),Z7646,(R u86 Z281 86)⟩,⟨Z1283,(R (R Z5613 u48 48) u112 112),Z1283,Z1283⟩,⟨(R Z2130 u106 106),Z6248,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3101 124),(R Z6894 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z483,(R (R Z4855 u48 48) u112 112),(R Z7795 u116 116),Z483⟩,⟨(R u124 Z1427 124),(R (R Z5775 u48 48) u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2339,Z6551,Z2339,Z2339⟩,⟨(R u127 Z3260 127),Z7063,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1762 u106 106),(R Z5978 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),Z6700,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,(R Z7217 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R (R Z7380 u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),Z5510,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1957,(R Z6159 u116 116),Z1957,Z1957⟩,⟨(R u88 Z2889 88),(R Z6824 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z314 15),Z4566,(R Z7671 u104 104),(R u15 Z314 15)⟩,⟨(R u30 Z1300 30),(R Z5663 u38 38),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2148,Z6312,Z2148,Z2148⟩,⟨(R u127 Z3151 127),Z6919,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4880,(R Z7826 u104 104),(R u79 Z550 79)⟩,⟨(R u30 Z1503 30),(R (R (R Z5807 u38 38) u48 48) u112 112),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2382,(R Z6590 u116 116),Z2382,Z2382⟩,⟨Z3321,Z7117,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R Z5095 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z6007 u68 68),Z1808,Z1808⟩,⟨(R Z2668 u60 60),(R Z6727 u68 68),(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3619,(R (R Z7250 u82 82) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R Z7446 u104 104),(R u65 Z130 65)⟩,⟨(R u88 Z1159 88),Z5539,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2001,(R Z6195 u82 82),Z2001,Z2001⟩,⟨Z2961,(R Z6852 u68 68),Z2961,Z2961⟩⟩,⟨⟨Z364,(R (R Z4696 u48 48) u112 112),Z7737,Z364⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5704 u48 48) u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2217,(R Z6424 u104 104),Z2217,Z2217⟩,⟨Z3198,(R Z6998 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z591,(R Z4913 u76 76),Z7851,Z591⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5838 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6623,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7157 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z787 79),Z5126,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1825,Z6031,Z1825,Z1825⟩,⟨Z2755,(R (R Z6748 u68 68) u82 82),Z2755,Z2755⟩,⟨Z3663,(R Z7271 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4006,Z7577,(R u65 Z232 65)⟩,⟨Z1242,(R Z5571 u106 106),Z1242,Z1242⟩,⟨(R (R Z2051 u38 38) u48 48),(R Z6215 u82 82),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z3009,(R Z6870 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4764 u48 48) u112 112),Z7758,(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5739 u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z6468 u104 104),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u63 Z3237 63),(R Z7040 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R Z4980 u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5915,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6664 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R Z7180 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z924 20),(R Z5150 u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6083,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u86 Z2792 86),(R Z6767 u68 68),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3703,(R Z7289 u82 82),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,Z7297,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5162 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6091 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u86 Z2797 86),(R Z6775 u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z244,Z4130,(R Z7614 u104 104),Z244⟩,⟨Z1260,Z5587,Z1260,Z1260⟩,⟨Z2090,(R (R Z6222 u82 82) u116 116),Z2090,Z2090⟩,⟨(R u63 Z3037 63),(R (R Z6875 u68 68) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4819 u106 106),Z7765,(R u65 Z450 65)⟩,⟨(R u20 Z1396 20),(R (R Z5754 u38 38) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2300,(R Z6483 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4991 u76 76),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1734 u38 38),(R Z5956 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2541,Z6675,Z2541,Z2541⟩,⟨Z3522,(R (R Z7185 u82 82) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,Z7339,(R u65 Z29 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5450 u48 48) u112 112),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1911,Z6135,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z6810 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4458,(R Z7653 u104 104),(R u86 Z287 86)⟩,⟨(R u30 Z1289 30),(R (R Z5639 u48 48) u112 112),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2137,Z6276,Z2137,Z2137⟩,⟨(R u124 Z3116 124),(R Z6904 u82 82),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4864 u48 48) u112 112),(R Z7801 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u30 Z1455 30),(R (R Z5789 u38 38) u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2345,(R Z6559 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3273 63),(R Z7079 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5028 u38 38) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R Z5991 u68 68),Z1786,Z1786⟩,⟨(R u49 Z2597 49),(R Z6707 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7225 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R Z7392 u116 116),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5521,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1968,Z6166,Z1968,Z1968⟩,⟨(R u49 Z2921 49),(R Z6839 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4593 u38 38) u106 106),Z7677,(R u79 Z331 79)⟩,⟨(R u30 Z1305 30),(R (R Z5673 u38 38) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2153,(R Z6338 u116 116),Z2153,Z2153⟩,⟨(R u127 Z3163 127),(R Z6929 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4894 u48 48) u112 112),(R (R Z7831 u104 104) u116 116),(R Z562 u76 76)⟩,⟨(R u30 Z1512 30),(R Z5817 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6600,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3327,(R Z7134 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z753 79),Z5105,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1813,(R Z6015 u68 68),Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R Z6733 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3637,(R Z7255 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z159,Z3874,(R Z7468 u104 104),Z159⟩,⟨Z1181,Z5545,Z1181,Z1181⟩,⟨Z2019,(R Z6202 u82 82),Z2019,Z2019⟩,⟨(R Z2987 u60 60),(R Z6857 u68 68),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4742 u38 38) u76 76),Z7743,(R Z379 u24 24)⟩,⟨Z1363,Z5716,Z1363,Z1363⟩,⟨Z2230,Z6436,Z2230,Z2230⟩,⟨Z3215,(R Z7018 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z634 15),(R Z4952 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z6640 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z7163,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5134 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1830,Z6040,Z1830,Z1830⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6755 u68 68) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3684,(R (R Z7276 u82 82) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R Z7304 u116 116),(R u1 Z8 1)⟩,⟨Z969,(R (R (R Z5174 u48 48) u106 106) u112 112),Z969,Z969⟩,⟨Z1891,(R Z6102 u82 82),Z1891,Z1891⟩,⟨Z2806,(R Z6781 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4318,Z7622,(R (R Z270 u22 22) u38 38)⟩,⟨Z1267,Z5597,Z1267,Z1267⟩,⟨Z2105,(R Z6227 u82 82),Z2105,Z2105⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6880 u68 68),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z463,Z4837,(R Z7773 u116 116),Z463⟩,⟨(R u20 Z1402 20),(R Z5761 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2326,Z6535,Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R Z5002 u76 76),Z706,Z706⟩,⟨Z1750,(R (R Z5962 u68 68) u82 82),Z1750,Z1750⟩,⟨(R u49 Z2545 49),(R Z6680 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3538,(R Z7194 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7357,Z35⟩,⟨(R Z1044 u22 22),(R (R (R Z5477 u38 38) u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1918,(R Z6144 u104 104),Z1918,Z1918⟩,⟨Z2859,(R (R Z6815 u68 68) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z291,Z4530,Z7662,Z291⟩,⟨(R u30 Z1293 30),Z5653,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2141,(R Z6284 u116 116),Z2141,Z2141⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z6910 u82 82) u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4870 u38 38),(R Z7818 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1493,(R (R Z5797 u38 38) u106 106),Z1493,Z1493⟩,⟨Z2355,Z6568,Z2355,Z2355⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7101,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5041 u76 76) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5996 u68 68),Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3603,(R Z7233 u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7396 u116 116),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5528 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R Z6174 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6843 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4636 u48 48) u112 112),Z7681,(R u79 Z341 79)⟩,⟨Z1317,(R (R Z5683 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2162,Z6346,Z2162,Z2162⟩,⟨Z3175,Z6972,Z3175,Z3175⟩⟩,⟨⟨Z581,(R Z4906 u76 76),(R Z7837 u116 116),Z581⟩,⟨(R u30 (R Z1521 u22 22) 30),(R (R Z5824 u48 48) u112 112),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6611,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3378,(R Z7145 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5111 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R (R Z6020 u68 68) u116 116),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R (R Z7262 u82 82) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3881,(R Z7472 u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5552 u38 38) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2027 u104 104),(R (R Z6206 u82 82) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2991 u60 60),(R (R Z6863 u68 68) u104 104),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z406,Z4754,(R Z7749 u104 104),Z406⟩,⟨Z1370,(R Z5724 u38 38),Z1370,Z1370⟩,⟨Z2240,Z6446,Z2240,Z2240⟩,⟨(R Z3225 u94 94),Z7027,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4967 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1652 88),(R (R Z5857 u48 48) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2527 113),(R Z6652 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7169,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5139 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,Z6063,Z1834,Z1834⟩,⟨Z2782,(R (R Z6759 u68 68) u82 82),Z2782,Z2782⟩,⟨Z3690,(R (R Z7280 u82 82) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3730,Z7324,(R u65 Z19 65)⟩,⟨(R u20 Z978 20),(R (R Z5183 u48 48) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1896 u38 38),Z6110,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2821 63),(R (R Z6786 u68 68) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z275,Z4366,(R Z7631 u116 116),Z275⟩,⟨Z1277,(R (R Z5604 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2121,(R Z6232 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z6884 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z475,(R (R Z4845 u48 48) u112 112),(R Z7791 u116 116),Z475⟩,⟨(R u20 Z1411 20),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2330,(R Z6544 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z7058,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,(R Z5011 u76 76),Z715,Z715⟩,⟨(R Z1759 u106 106),(R Z5968 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2549 49),(R Z6692 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,(R (R Z7199 u82 82) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z7361,(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R (R Z5503 u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1923,Z6155,Z1923,Z1923⟩,⟨(R Z2883 u24 24),(R Z6821 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z4542,(R Z7668 u104 104),(R u15 Z302 15)⟩,⟨Z1297,(R (R Z5659 u48 48) u112 112),Z1297,Z1297⟩,⟨Z2145,Z6302,Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z6915 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4877,(R Z7823 u104 104),(R u15 Z524 15)⟩,⟨(R Z1497 u94 94),(R Z5802 u38 38),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6583,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3318,(R Z7111 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R (R Z6002 u68 68) u104 104),Z1799,Z1799⟩,⟨(R Z2645 u116 116),(R (R Z6724 u68 68) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3616,(R Z7237 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,Z7429,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z5535 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1976 u104 104),(R Z6186 u82 82),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6847 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R (R Z4678 u48 48) u112 112),(R Z7686 u116 116),Z349⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5694 u48 48) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2211,Z6411,Z2211,Z2211⟩,⟨(R u30 Z3195 30),(R Z6979 u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨Z588,(R Z4910 u76 76),Z7845,Z588⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5831,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6618 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7154 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z764 15),Z5116,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,(R Z6026 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R Z7267 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3990,(R Z7487 u116 116),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5562 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2037,(R Z6211 u82 82),Z2037,Z2037⟩,⟨(R u124 Z3002 124),(R (R Z6867 u68 68) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4761 u106 106),Z7754,(R u1 Z426 1)⟩,⟨Z1381,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1381,Z1381⟩,⟨Z2246,Z6459,Z2246,Z2246⟩,⟨(R Z3229 u94 94),(R Z7035 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5870 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R Z7175 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z889 u22 22),Z5147,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1838,(R Z6076 u104 104),Z1838,Z1838⟩,⟨(R u86 Z2789 86),(R (R Z6763 u68 68) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3697,(R (R Z7284 u82 82) u116 116),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,Z7330,(R u65 Z24 65)⟩,⟨(R u20 Z985 20),Z5419,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1901,Z6123,Z1901,Z1901⟩,⟨(R u127 Z2840 127),(R Z6792 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z282,(R (R Z4407 u48 48) u112 112),Z7647,Z282⟩,⟨Z1285,(R (R (R Z5621 u38 38) u48 48) u112 112),Z1285,Z1285⟩,⟨(R Z2131 u106 106),Z6256,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3107 124),Z6895,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z484,Z4858,(R Z7797 u104 104),Z484⟩,⟨(R u124 Z1433 124),(R (R Z5779 u48 48) u112 112),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2340,Z6552,Z2340,Z2340⟩,⟨(R u127 Z3261 127),(R Z7065 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z5020 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1763 u106 106),(R Z5980 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2573 113),(R Z6702 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3561,(R (R Z7220 u82 82) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R Z7385 u116 116),(R u1 Z43 1)⟩,⟨(R u86 Z1058 86),Z5511,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1958,(R Z6160 u116 116),Z1958,Z1958⟩,⟨(R u88 Z2900 88),(R Z6825 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z315 15),Z4568,(R Z7672 u104 104),(R u15 Z315 15)⟩,⟨(R u30 Z1301 30),(R Z5665 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2149,Z6314,Z2149,Z2149⟩,⟨(R u127 Z3152 127),Z6922,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R (R Z7827 u104 104) u116 116),(R u79 Z551 79)⟩,⟨(R u30 Z1504 30),(R Z5808 u38 38),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2383,(R Z6591 u116 116),Z2383,Z2383⟩,⟨Z3322,(R Z7130 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5098 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R Z6008 u68 68),Z1809,Z1809⟩,⟨Z2700,(R (R Z6728 u68 68) u116 116),Z2700,Z2700⟩,⟨Z3620,(R Z7251 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,Z7448,(R Z139 u68 68)⟩,⟨(R u88 Z1161 88),Z5541,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2002,(R Z6196 u82 82),Z2002,Z2002⟩,⟨Z2965,(R (R Z6853 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z366,(R (R Z4710 u48 48) u112 112),(R Z7738 u116 116),Z366⟩,⟨(R (R Z1340 u82 82) u94 94),Z5706,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2219,Z6428,Z2219,Z2219⟩,⟨Z3208,Z7000,Z3208,Z3208⟩⟩,⟨⟨Z618,(R (R Z4914 u76 76) u106 106),(R Z7852 u116 116),Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6624,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z7158,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z792 79),Z5127,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1826,Z6032,Z1826,Z1826⟩,⟨Z2764,(R (R Z6749 u68 68) u82 82),Z2764,Z2764⟩,⟨Z3665,(R (R Z7272 u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4034 u48 48) u112 112),(R Z7590 u104 104),(R u65 Z233 65)⟩,⟨Z1251,(R (R Z5573 u48 48) u112 112),Z1251,Z1251⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6216 u82 82),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3016 u106 106),(R (R Z6871 u68 68) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4767,Z7759,(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5743 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R Z2268 u48 48) u60 60),Z6470,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u63 Z3239 63),(R Z7041 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,(R Z4981 u76 76),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5942 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6667,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R (R Z7181 u82 82) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z960,(R (R Z5153 u48 48) u112 112),Z960,Z960⟩,⟨(R (R Z1866 u68 68) u104 104),Z6084,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2793,(R Z6769 u68 68),Z2793,Z2793⟩,⟨Z3704,(R (R Z7290 u82 82) u116 116),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,Z7299,(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z5164 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1871,(R Z6092 u116 116),Z1871,Z1871⟩,⟨(R u86 Z2798 86),(R (R Z6776 u68 68) u116 116),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z247,Z4138,(R (R Z7615 u104 104) u116 116),Z247⟩,⟨Z1262,Z5588,Z1262,Z1262⟩,⟨Z2095,(R (R Z6223 u82 82) u116 116),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6876 u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4822 u48 48) u112 112),(R Z7766 u116 116),(R u65 Z452 65)⟩,⟨Z1397,(R (R (R Z5757 u38 38) u48 48) u112 112),Z1397,Z1397⟩,⟨Z2316,(R Z6484 u116 116),Z2316,Z2316⟩,⟨(R u127 Z3250 127),(R Z7047 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,(R Z4992 u76 76),Z693,Z693⟩,⟨(R Z1735 u38 38),(R Z5958 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2542 49),Z6676,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R Z7186 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R Z7340 u116 116),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5460 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1912,Z6136,Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R (R Z6811 u68 68) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z288,(R Z4478 u38 38),(R Z7657 u116 116),Z288⟩,⟨Z1290,(R (R Z5643 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2138,Z6280,Z2138,Z2138⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z6905 u82 82),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4867,Z7813,(R (R Z508 u76 76) u106 106)⟩,⟨Z1490,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1490,Z1490⟩,⟨Z2347,(R Z6560 u116 116),Z2347,Z2347⟩,⟨(R u127 (R u124 Z3291 124) 127),Z7081,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z5992 u68 68),Z1787,Z1787⟩,⟨(R u49 Z2598 49),(R Z6708 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3598,(R Z7226 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7393,(R u65 Z70 65)⟩,⟨(R u86 Z1112 86),Z5522,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1969,Z6168,Z1969,Z1969⟩,⟨(R u49 Z2932 49),(R Z6840 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4606 u38 38) u48 48) u112 112),Z7678,(R u79 Z334 79)⟩,⟨(R u30 Z1306 30),(R (R (R Z5676 u38 38) u48 48) u112 112),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2154,(R Z6339 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z578,Z4897,(R Z7832 u104 104),Z578⟩,⟨(R u30 Z1513 30),(R Z5818 u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6604 u104 104),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3372,Z7136,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z5106 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,(R Z6016 u68 68),Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z6735 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3639,(R Z7256 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3875,(R Z7469 u104 104),(R u20 Z160 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5547 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2022,(R Z6203 u82 82),Z2022,Z2022⟩,⟨(R Z2988 u60 60),(R Z6859 u68 68),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4744 u76 76) u106 106),(R Z7745 u116 116),(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5718 u38 38) u106 106),Z1364,Z1364⟩,⟨Z2236,(R Z6438 u116 116),Z2236,Z2236⟩,⟨Z3217,(R (R Z7019 u104 104) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,(R Z7164 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,Z6043,Z1831,Z1831⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6756 u68 68) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3686,(R (R Z7277 u82 82) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7305,(R u1 Z9 1)⟩,⟨(R u20 Z972 20),(R Z5175 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1892 u38 38),(R Z6103 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6783 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4322,Z7623,(R (R Z271 u22 22) u38 38)⟩,⟨Z1268,Z5598,Z1268,Z1268⟩,⟨Z2107,(R Z6228 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,Z4838,(R Z7777 u104 104),Z471⟩,⟨(R u20 Z1405 20),Z5762,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2327,Z6536,Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7051 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R (R Z5003 u38 38) u76 76),Z708,Z708⟩,⟨Z1751,(R (R Z5963 u68 68) u82 82),Z1751,Z1751⟩,⟨(R u49 Z2546 49),Z6683,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3539,(R (R Z7195 u82 82) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7358,(R u1 Z36 1)⟩,⟨(R Z1045 u22 22),(R (R Z5484 u48 48) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1919,Z6147,Z1919,Z1919⟩,⟨Z2871,(R Z6817 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z292 86),Z4532,Z7663,(R u86 Z292 86)⟩,⟨(R u30 Z1294 30),(R Z5654 u38 38),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2142,Z6287,Z2142,Z2142⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6911 u82 82),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z512,(R Z4871 u38 38),(R Z7819 u104 104),Z512⟩,⟨(R Z1494 u94 94),(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2358,Z6571,Z2358,Z2358⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7102,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5998 u68 68),Z1796,Z1796⟩,⟨(R u113 Z2634 113),(R Z6715 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3604,(R Z7234 u82 82),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7424,(R u1 Z92 1)⟩,⟨(R Z1150 u24 24),Z5531,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1973 u104 104),(R Z6176 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6844 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7682 u116 116),(R u79 Z343 79)⟩,⟨Z1318,Z5684,Z1318,Z1318⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨Z3177,Z6974,Z3177,Z3177⟩⟩,⟨⟨Z585,(R Z4907 u76 76),Z7839,Z585⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5825,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨Z2401,Z6612,Z2401,Z2401⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),Z5112,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,(R Z6022 u68 68),Z1819,Z1819⟩,⟨(R u113 Z2739 113),(R Z6742 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3645,(R Z7263 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R Z7473 u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5555 u38 38) u48 48) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2028 u104 104),(R (R Z6207 u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z2992 124),(R (R Z6864 u68 68) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4756,(R Z7750 u104 104),(R u1 Z408 1)⟩,⟨Z1371,(R (R Z5728 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2241,Z6448,Z2241,Z2241⟩,⟨(R Z3226 u94 94),(R Z7028 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4968 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u94 94),(R (R Z5859 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2529 113),Z6655,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7170 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1835,Z6067,Z1835,Z1835⟩,⟨(R u86 Z2783 86),(R (R Z6760 u68 68) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3691,(R Z7281 u82 82),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7326,(R u65 Z20 65)⟩,⟨(R u20 Z979 20),(R (R Z5187 u48 48) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1897,Z6112,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6787 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4370,Z7643,(R u86 Z276 86)⟩,⟨Z1280,Z5607,Z1280,Z1280⟩,⟨Z2122,Z6243,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z6885,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z478,Z4848,Z7792,Z478⟩,⟨Z1421,(R Z5771 u106 106),Z1421,Z1421⟩,⟨Z2331,Z6547,Z2331,Z2331⟩,⟨(R u127 Z3258 127),(R Z7061 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5012 u38 38) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1760 u106 106),(R Z5970 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2550 49),Z6695,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R Z7201 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7371,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R (R Z5505 u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1955,Z6156,Z1955,Z1955⟩,⟨(R Z2884 u24 24),(R (R Z6822 u68 68) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4553 u38 38),(R Z7669 u104 104),(R u15 Z308 15)⟩,⟨Z1298,Z5660,Z1298,Z1298⟩,⟨Z2146,Z6310,Z2146,Z2146⟩,⟨(R u63 Z3136 63),(R Z6916 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4878,(R (R Z7824 u104 104) u116 116),(R u15 Z529 15)⟩,⟨Z1499,(R (R (R Z5803 u38 38) u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2372 u38 38) u48 48),Z6587,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3319,Z7114,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R (R Z6003 u68 68) u104 104),Z1800,Z1800⟩,⟨(R u20 Z2654 20),(R Z6725 u68 68),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3617,(R Z7248 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z7431 u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1156 88),Z5536,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1977,(R Z6188 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6849 u68 68) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4680 u48 48) u112 112),(R Z7734 u104 104),Z353⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5698 u48 48) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2212,Z6412,Z2212,Z2212⟩,⟨(R u30 Z3196 30),Z6995,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨Z589,(R Z4911 u76 76),(R Z7849 u116 116),Z589⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5832 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R (R Z7155 u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R Z5120 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1823,(R Z6027 u68 68),Z1823,Z1823⟩,⟨Z2750,(R Z6746 u68 68),Z2750,Z2750⟩,⟨Z3660,(R (R Z7269 u82 82) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3994,(R Z7571 u104 104),(R u65 Z226 65)⟩,⟨Z1236,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1236,Z1236⟩,⟨Z2040,(R Z6212 u82 82),Z2040,Z2040⟩,⟨(R u124 Z3004 124),(R (R Z6868 u68 68) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4762,Z7755,(R u65 Z434 65)⟩,⟨Z1382,(R Z5735 u106 106),Z1382,Z1382⟩,⟨Z2251,Z6460,Z2251,Z2251⟩,⟨(R u63 Z3234 63),(R Z7037 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4976 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5883,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6662 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,(R Z7176 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z917,(R Z5148 u38 38),Z917,Z917⟩,⟨Z1843,Z6079,Z1843,Z1843⟩,⟨Z2790,(R Z6764 u68 68),Z2790,Z2790⟩,⟨Z3699,(R Z7286 u82 82),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7331,(R u65 Z25 65)⟩,⟨(R u20 Z986 20),Z5421,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1905,Z6130,Z1905,Z1905⟩,⟨(R u127 Z2841 127),(R Z6806 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4410,Z7648,(R u86 Z283 86)⟩,⟨Z1286,(R Z5625 u106 106),Z1286,Z1286⟩,⟨(R Z2133 u106 106),Z6264,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3109 124),(R Z6898 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z491,(R Z4859 u38 38),(R Z7798 u104 104),Z491⟩,⟨(R (R Z1441 u76 76) u84 84),Z5780,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2342,Z6555,Z2342,Z2342⟩,⟨(R u127 Z3263 127),Z7066,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5022 u38 38) u76 76) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,(R Z5982 u68 68),Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z6703 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7222 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,Z7387,(R u1 Z44 1)⟩,⟨Z1065,(R Z5512 u38 38),Z1065,Z1065⟩,⟨Z1959,Z6162,Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6826 u68 68) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z4570,Z7673,(R u15 Z318 15)⟩,⟨Z1302,Z5666,Z1302,Z1302⟩,⟨Z2150,Z6330,Z2150,Z2150⟩,⟨(R u127 Z3153 127),Z6924,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4888 u106 106),(R Z7828 u104 104),(R u79 Z555 79)⟩,⟨(R u30 Z1506 30),(R (R (R Z5811 u38 38) u48 48) u112 112),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2384,(R Z6592 u116 116),Z2384,Z2384⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z750 79),Z5102,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,(R Z6010 u68 68),Z1810,Z1810⟩,⟨(R u49 Z2706 49),(R Z6730 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,(R Z7252 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3861,(R Z7450 u116 116),(R u20 Z147 20)⟩,⟨(R u88 Z1162 88),(R Z5542 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2003,(R Z6198 u82 82),Z2003,Z2003⟩,⟨Z2982,(R Z6854 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4718 u48 48) u112 112),Z7739,(R Z376 u24 24)⟩,⟨Z1341,(R Z5708 u38 38),Z1341,Z1341⟩,⟨Z2223,Z6430,Z2223,Z2223⟩,⟨Z3209,(R Z7002 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6628,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z7159,Z3418,Z3418⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5128,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1827,(R Z6034 u82 82),Z1827,Z1827⟩,⟨(R Z2774 u38 38),(R (R Z6751 u68 68) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3666,(R (R Z7273 u82 82) u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4062 u76 76),Z7592,(R u65 Z237 65)⟩,⟨Z1254,(R (R Z5577 u48 48) u112 112),Z1254,Z1254⟩,⟨(R (R Z2056 u38 38) u48 48),(R Z6218 u82 82),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z3018,(R Z6872 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4809 u48 48) u112 112),(R Z7760 u116 116),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5747 u48 48) u112 112),Z1392,Z1392⟩,⟨(R u124 Z2276 124),Z6472,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3241 63),(R Z7043 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4982 u38 38) u76 76),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5943 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6668,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3510,(R Z7182 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z961,Z5154,Z961,Z961⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6087,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u86 Z2794 86),(R (R Z6772 u68 68) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3706,(R (R Z7291 u82 82) u116 116),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7301,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z5168 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,Z6095,Z1885,Z1885⟩,⟨(R u86 Z2799 86),(R Z6777 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4174 u48 48) u112 112),(R Z7616 u104 104),(R Z268 u22 22)⟩,⟨Z1264,(R Z5589 u38 38),Z1264,Z1264⟩,⟨Z2096,(R (R Z6224 u82 82) u116 116),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6877 u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z455,(R Z4829 u38 38),(R Z7767 u116 116),Z455⟩,⟨(R u20 Z1399 20),(R Z5758 u38 38),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2318,Z6490,Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R Z7048 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,(R (R (R Z4998 u48 48) u76 76) u112 112),Z702,Z702⟩,⟨Z1736,(R Z5959 u68 68),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R Z6678 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3525,(R Z7187 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z7355 u104 104),(R u65 Z31 65)⟩,⟨Z1037,(R Z5464 u38 38),Z1037,Z1037⟩,⟨Z1913,Z6139,Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z6813 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4498 u48 48) u112 112),(R Z7660 u104 104),(R u86 Z289 86)⟩,⟨Z1291,(R (R Z5647 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2139,(R Z6282 u116 116),Z2139,Z2139⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6907 u82 82),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4868 u38 38),Z7814,(R (R Z509 u76 76) u106 106)⟩,⟨Z1491,(R Z5795 u38 38),Z1491,Z1491⟩,⟨Z2348,Z6562,Z2348,Z2348⟩,⟨(R u127 Z3292 127),Z7097,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨(R u49 Z2610 49),Z6712,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3601,(R Z7228 u82 82),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3827,Z7394,(R (R Z87 u68 68) u82 82)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5523 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1970,(R Z6170 u82 82),Z1970,Z1970⟩,⟨(R u113 Z2940 113),(R (R Z6841 u68 68) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4621 u106 106),(R Z7679 u116 116),(R u79 Z335 79)⟩,⟨(R u30 Z1307 30),(R Z5677 u38 38),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2155,(R Z6340 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R Z6968 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R (R Z4898 u48 48) u112 112),Z7833,Z579⟩,⟨(R u30 Z1516 30),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2398 u112 112),Z6607,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3375,(R Z7142 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z5108 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1815,(R (R Z6018 u68 68) u116 116),Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R Z6736 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3641,(R (R Z7258 u82 82) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3878,(R Z7470 u104 104),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5548,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2024 u104 104),(R Z6204 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2989 u60 60),(R (R Z6860 u68 68) u116 116),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4746 u76 76),Z7747,(R u88 Z393 88)⟩,⟨Z1366,(R (R (R Z5721 u38 38) u48 48) u112 112),Z1366,Z1366⟩,⟨Z2237,(R Z6439 u116 116),Z2237,Z2237⟩,⟨Z3220,(R Z7024 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z646 79),(R Z4963 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1649 88),(R Z5851 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7166,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6757 u68 68) u82 82) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3688,(R Z7278 u82 82),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,Z7306,(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z5177 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1893 u38 38),(R Z6104 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6784 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4326,Z7626,(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R Z5599 u38 38),Z1273,Z1273⟩,⟨Z2108,(R Z6230 u82 82),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,Z4839,(R (R Z7779 u104 104) u116 116),Z472⟩,⟨Z1406,(R (R Z5764 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2328,Z6539,Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z7052 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,(R (R Z5005 u76 76) u106 106),Z710,Z710⟩,⟨Z1754,(R (R Z5964 u68 68) u82 82),Z1754,Z1754⟩,⟨(R u49 Z2547 49),Z6684,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R Z7196 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7359 u116 116),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1920,Z6148,Z1920,Z1920⟩,⟨(R Z2881 u24 24),(R Z6819 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z293 86),Z4534,(R Z7664 u116 116),(R u86 Z293 86)⟩,⟨(R u30 Z1295 30),(R Z5656 u106 106),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2143,Z6288,Z2143,Z2143⟩,⟨Z3124,(R Z6913 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4872 u38 38) u48 48) u112 112),(R (R Z7820 u104 104) u116 116),(R u15 Z518 15)⟩,⟨(R Z1495 u94 94),(R (R Z5799 u38 38) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2367,Z6579,Z2367,Z2367⟩,⟨(R u127 Z3299 127),(R Z7104 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5999 u68 68),Z1797,Z1797⟩,⟨(R u113 Z2635 113),(R Z6719 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R (R Z7235 u82 82) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,Z7426,(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),Z5532,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1974 u104 104),(R Z6182 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4658 u48 48) u106 106) u112 112),Z7684,(R u79 Z344 79)⟩,⟨Z1324,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1324,Z1324⟩,⟨Z2191,Z6404,Z2191,Z2191⟩,⟨(R u30 Z3193 30),(R Z6975 u104 104),(R u30 Z3193 30),(R u30 Z3193 30)⟩⟩,⟨⟨Z586,(R Z4908 u76 76),(R Z7840 u116 116),Z586⟩,⟨(R u30 (R Z1524 u22 22) 30),(R (R Z5828 u48 48) u112 112),(R u30 (R Z1524 u22 22) 30),(R u30 (R Z1524 u22 22) 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6615,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3392,(R Z7152 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),Z5114,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,(R Z6023 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2743 113),(R Z6743 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3647,(R (R Z7265 u82 82) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3884,(R Z7476 u116 116),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5556 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2029,(R (R Z6208 u82 82) u104 104),Z2029,Z2029⟩,⟨(R u124 Z2995 124),(R (R Z6865 u68 68) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4757,(R (R Z7751 u104 104) u116 116),(R u1 Z414 1)⟩,⟨Z1375,Z5729,Z1375,Z1375⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,⟨(R Z3227 u94 94),(R Z7031 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4969 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5863 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6656,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7171 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5144 u48 48) u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1836,Z6071,Z1836,Z1836⟩,⟨Z2787,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2787,Z2787⟩,⟨Z3692,(R Z7282 u82 82),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7328,(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R (R Z5189 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1899,Z6118,Z1899,Z1899⟩,⟨(R u127 Z2834 127),(R Z6789 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z277,(R (R Z4405 u48 48) u112 112),(R Z7645 u104 104),Z277⟩,⟨Z1282,(R Z5608 u38 38),Z1282,Z1282⟩,⟨Z2128,Z6244,Z2128,Z2128⟩,⟨(R u124 Z3100 124),Z6891,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z480,Z4849,(R Z7794 u116 116),Z480⟩,⟨(R u124 Z1424 124),(R Z5773 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨(R u127 Z3259 127),Z7062,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z719,(R (R Z5014 u76 76) u106 106),Z719,Z719⟩,⟨Z1761,(R Z5972 u68 68),Z1761,Z1761⟩,⟨(R u49 Z2551 49),Z6696,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R Z7215 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,Z7375,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),Z5509,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1956,(R Z6158 u116 116),Z1956,Z1956⟩,⟨(R Z2885 u24 24),(R Z6823 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4554 u38 38),(R (R Z7670 u104 104) u116 116),(R u15 Z309 15)⟩,⟨(R u30 Z1299 30),Z5662,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2147,Z6311,Z2147,Z2147⟩,⟨(R u63 Z3140 63),Z6917,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4879 u48 48) u112 112),(R Z7825 u104 104),(R u15 Z531 15)⟩,⟨(R u30 Z1501 30),(R Z5804 u38 38),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6588,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3320,(R Z7115 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z5088,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1801,(R (R Z6004 u68 68) u104 104),Z1801,Z1801⟩,⟨(R u20 Z2666 20),(R Z6726 u68 68),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3618,(R Z7249 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7444,(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R Z5538 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1978,(R Z6194 u82 82),Z1978,Z1978⟩,⟨(R u113 Z2958 113),(R Z6851 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,(R (R Z4694 u48 48) u112 112),Z7736,Z354⟩,⟨(R Z1338 u82 82),(R (R Z5702 u48 48) u112 112),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2214,Z6420,Z2214,Z2214⟩,⟨(R u30 Z3197 30),Z6996,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨Z590,(R (R Z4912 u38 38) u76 76),(R Z7850 u116 116),Z590⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5834 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R Z7156 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5123 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1824,(R Z6028 u68 68),Z1824,Z1824⟩,⟨Z2753,(R Z6747 u68 68),Z2753,Z2753⟩,⟨Z3661,(R Z7270 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3998,(R Z7575 u116 116),(R u65 Z227 65)⟩,⟨Z1239,(R Z5569 u106 106),Z1239,Z1239⟩,⟨Z2049,(R Z6214 u82 82),Z2049,Z2049⟩,⟨(R u124 Z3006 124),(R Z6869 u68 68),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4763,(R Z7756 u116 116),(R u65 Z437 65)⟩,⟨Z1388,(R Z5737 u106 106),Z1388,Z1388⟩,⟨Z2257,Z6464,Z2257,Z2257⟩,⟨(R u63 Z3235 63),(R Z7038 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,(R Z4979 u76 76),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5907,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6663 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R Z7178 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u20 Z922 20),Z5149,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1846,Z6080,Z1846,Z1846⟩,⟨Z2791,(R Z6766 u68 68),Z2791,Z2791⟩,⟨Z3701,(R (R Z7287 u82 82) u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,Z7333,(R u65 Z26 65)⟩,⟨(R u20 Z990 20),(R (R Z5427 u48 48) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1906,Z6131,Z1906,Z1906⟩,⟨(R u127 Z2846 127),(R Z6808 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4426,(R Z7649 u116 116),(R u86 Z285 86)⟩,⟨Z1287,(R (R Z5628 u48 48) u112 112),Z1287,Z1287⟩,⟨(R Z2134 u106 106),(R Z6268 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3110 124),Z6900,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z502,(R Z4861 u106 106),(R Z7799 u104 104),Z502⟩,⟨Z1447,(R (R Z5783 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2343,Z6556,Z2343,Z2343⟩,⟨(R u63 Z3266 63),Z7067,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5024 u38 38) u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1782,(R Z5984 u68 68),Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6704 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3575,(R Z7223 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3814,Z7388,(R u1 Z45 1)⟩,⟨Z1075,(R (R Z5517 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1960,Z6163,Z1960,Z1960⟩,⟨Z2912,(R Z6827 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4574 u48 48) u112 112),Z7674,(R u15 Z320 15)⟩,⟨Z1303,(R (R Z5668 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2151,Z6331,Z2151,Z2151⟩,⟨(R u127 Z3154 127),Z6927,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4890 u48 48) u112 112),(R Z7829 u104 104),(R u79 Z556 79)⟩,⟨(R u30 Z1507 30),(R (R (R Z5813 u38 38) u48 48) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2394,Z6594,Z2394,Z2394⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z751 79),Z5103,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,(R Z6011 u68 68),Z1811,Z1811⟩,⟨(R u49 Z2707 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R Z7253 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3866,(R Z7458 u116 116),(R u20 Z149 20)⟩,⟨Z1167,Z5543,Z1167,Z1167⟩,⟨Z2015,(R Z6199 u82 82),Z2015,Z2015⟩,⟨Z2984,(R Z6855 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R Z377 u24 24),(R Z4733 u76 76),Z7740,(R Z377 u24 24)⟩,⟨Z1343,(R Z5710 u106 106),Z1343,Z1343⟩,⟨Z2224,Z6431,Z2224,Z2224⟩,⟨Z3211,(R Z7016 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z631 15),(R Z4918 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6632 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z7160 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z811,(R Z5129 u38 38),Z811,Z811⟩,⟨Z1828,(R Z6035 u82 82),Z1828,Z1828⟩,⟨(R Z2775 u22 22),(R (R Z6752 u68 68) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3668,(R (R Z7274 u82 82) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4066 u76 76),(R Z7602 u116 116),(R u65 Z238 65)⟩,⟨Z1256,(R (R Z5581 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2083,(R Z6219 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z6873 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4810,Z7762,(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5749 u48 48) u112 112),Z1393,Z1393⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6480,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7044 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,(R (R (R Z4987 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨Z1712,(R Z5954 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7183 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z962,Z5156,Z962,Z962⟩,⟨(R (R Z1868 u68 68) u116 116),Z6088,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u86 Z2795 86),(R Z6773 u68 68),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3708,(R Z7292 u82 82),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37629 ok37629)
