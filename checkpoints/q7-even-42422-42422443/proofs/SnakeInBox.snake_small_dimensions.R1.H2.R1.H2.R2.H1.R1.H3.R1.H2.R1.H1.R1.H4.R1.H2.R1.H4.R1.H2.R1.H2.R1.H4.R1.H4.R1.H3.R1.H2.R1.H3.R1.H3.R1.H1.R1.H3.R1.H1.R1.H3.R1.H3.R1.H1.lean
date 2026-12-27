import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297978747454954586128) (lf 57349) (lf 57349)) (node (lf 1515687) (lf 1004393986301149204) (lf 1515687) (lf 1515687)) (node (lf 121509793849485) (lf 846770192460890120) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712114405) (lf 9003001991155533185062) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 136351925076026) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036562610) (lf 860280998456541222) (lf 134153036562610) (lf 134153036562610)) (node (lf 7852466197) (lf 747674506507878412) (lf 7852466197) (lf 7852466197)) (node (lf 139104664395965) (lf 9002983988851651575868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237015) (lf 8855355999663247949896) (lf 1237015) (lf 1237015)) (node (lf 106115557187741) (lf 1098983324787834936) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389369885) (lf 990868890815528972) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 103914654638229) (lf 107758515421192) (lf 103914654638229) (lf 103914654638229)) (node (lf 40136939708425) (lf 115455701016658) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 846767993437601828) (lf 1925227) (lf 1925227)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 945837291984273428) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 990893079265738760) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 909820590197129258) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 136353133035596) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010591510958326464662) (lf 1004421475300212774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 7305658327697637818380) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105535) (lf 990899677141106756) (lf 2105535) (lf 2105535))) (node (node (lf 3825475605) (lf 119860458373196) (lf 3825475605) (lf 3825475605)) (node (lf 1564859) (lf 1004418178778546244) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 8117315071340380995604) (lf 1827031) (lf 1827031)) (lf 3260709)) (node (node (lf 778273) (lf 122610311200776) (lf 778273) (lf 778273)) (node (lf 119310502125765) (lf 122610311299164) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639371844128374860) (lf 945857082320945188) (lf 1639371844128374860) (lf 1639371844128374860)) (lf 3178845))) (node (node (node (lf 4764803079) (lf 7084333436405832597532) (lf 4764803079) (lf 4764803079)) (node (lf 1581231) (lf 105014769303588) (lf 1581231) (lf 1581231)) (node (lf 1513271052682723344) (lf 107759119400968) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 1153058410315284696) (lf 8117414170323392626744) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7600842263877932630150) (lf 7084387493895012302902) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711688377) (lf 945860936517435434) (lf 16711688377) (lf 16711688377)) (node (lf 991321) (lf 7453313345080875483148) (lf 991321) (lf 991321)) (node (lf 8658034753) (lf 990910672257384536) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 131955757547606) (lf 10537361555) (lf 10537361555)) (node (lf 5167980613) (lf 945864779774967878) (lf 5167980613) (lf 5167980613)) (node (lf 860261) (lf 828743702276407316) (lf 860261) (lf 860261)) (lf 3227955)) (node (node (lf 1826967) (lf 860285394758287372) (lf 1826967) (lf 1826967)) (node (lf 129207314784459) (lf 76972793364488) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 1098986069003108388) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245))) (node (node (node (lf 1812045835) (lf 102266258800686) (lf 1812045835) (lf 1812045835)) (node (lf 16308953267) (lf 122609103093796) (lf 16308953267) (lf 16308953267)) (node (lf 1089990970954113170) (lf 990910671452045320) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846250203) (lf 8117540271112959230008) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 1004421476105519154) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 9002893890470824935436) (lf 121510733373595) (lf 121510733373595)) (lf 3293443)) (node (node (lf 51129237020685) (lf 105012755791880) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504854511622) (lf 972888576562495562) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7986798663) (lf 891794097059708948) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 160535408844804) (lf 972882532268441612) (lf 160535408844804) (lf 160535408844804)) (node (lf 5167996997) (lf 101158828146696) (lf 5167996997) (lf 5167996997)) (node (lf 16577880275) (lf 7231889380094826070054) (lf 16577880275) (lf 16577880275)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 8043681215233716191248) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 1004400583371014164) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 972870983906312200) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147447) (lf 7453313361573549899818) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 113262583201856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1004403883113906214) (lf 1499191) (lf 1499191)) (node (lf 7852302357) (lf 846753699786424332) (lf 7852302357) (lf 7852302357)) (node (lf 1153060609606779068) (lf 8117459212916736180292) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 712727) (lf 117661166649416) (lf 712727) (lf 712727)) (node (lf 139100906021021) (lf 105015977771068) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 846758097832935444) (lf 139103053766813) (lf 139103053766813)) (lf 3375389)) (node (node (lf 121508719763613) (lf 122608834625544) (lf 121508719763613) (lf 121508719763613)) (node (lf 57730333745223) (lf 1099000918718709842) (lf 57730333745223) (lf 57730333745223)) (node (lf 876587) (lf 972868784883023908) (lf 876587) (lf 876587)) (lf 3244369))) (node (node (node (lf 2483134469) (lf 136349106503696) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 1004421474092253204) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5302231057) (lf 891816085010481160) (lf 5302231057) (lf 5302231057)) (node (lf 66528306077753) (lf 990885383489945642) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095354028164) (lf 1753174) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 122606687420454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 747674510937079820) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056383) (lf 972886378143219782) (lf 2056383) (lf 2056383))) (node (node (lf 3825475593) (lf 138552156323916) (lf 3825475593) (lf 3825475593)) (node (lf 11806208975238779568160) (lf 990899676537126980) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876647) (lf 7231889370199221420052) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 86441664369572614215221262) (lf 134153237331976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303684) (lf 134153237332072) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211023) (lf 891816085010481188) (lf 7584211023) (lf 7584211023)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 9150404801462079504412) (lf 11208351879) (lf 11208351879)) (node (lf 1974465) (lf 105015708942372) (lf 1974465) (lf 1974465)) (node (lf 7718232147) (lf 990900775847247880) (lf 7718232147) (lf 7718232147)) (node (lf 1153058410315055288) (lf 7748515317645549535288) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10035172900632860393480) (lf 9150422830154240180278) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 990896932791222314) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564376776) (lf 828739304229896204) (lf 14564376776) (lf 14564376776)) (lf 17249050817)) (node (node (lf 12550627475) (lf 136354072559706) (lf 12550627475) (lf 12550627475)) (node (lf 125907571875973) (lf 1004421477447696454) (lf 125907571875973) (lf 125907571875973)) (node (lf 958565) (lf 7453331363877431509012) (lf 958565) (lf 958565)) (lf 3506487)) (node (node (lf 270365) (lf 882810539720867852) (lf 270365) (lf 270365)) (node (lf 129206509461643) (lf 828743699054886920) (lf 129206509461643) (lf 129206509461643)) (node (lf 1056881) (lf 990902974870536228) (lf 1056881) (lf 1056881)) (lf 3285391))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376620322962) (lf 118760074313764) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973368853) (lf 1098999263142838280) (lf 5973368853) (lf 5973368853)) (node (lf 8389615733) (lf 1098979471933636664) (lf 8389615733) (lf 8389615733))) (node (node (lf 14161207443) (lf 131953878499386) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 97863514972210) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675210) (lf 891789699013197836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 85837127537679366701088780) (lf 81370235961352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 111063493050442) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 909808495569223700) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 30239724199943) (lf 1004423672578670604) (lf 30239724199943) (lf 30239724199943)) (node (lf 5167996941) (lf 111055640756232) (lf 5167996941) (lf 5167996941)) (node (lf 16309182643) (lf 8117414160427787976742) (lf 16309182643) (lf 16309182643)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 8043699229632225706000) (lf 1138821) (lf 1138821)) (node (lf 1342130966965346314) (lf 1004410478975811604) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 5302214727) (lf 909824986230177800) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 846770195413827626) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797112474236461060) (lf 138551351017536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93694038668630720082395158) (lf 1004410480183771174) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 945832893064970252) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 909834883848290372) (lf 1007735) (lf 1007735))) (node (node (lf 14429642899) (lf 136352864600136) (lf 14429642899) (lf 14429642899)) (node (lf 16980091037) (lf 891820491177246788) (lf 16980091037) (lf 16980091037)) (node (lf 138553297944732) (lf 945837291111481364) (lf 138553297944732) (lf 138553297944732)) (lf 3522845)) (node (node (lf 121508719730829) (lf 115461539381256) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047028805) (lf 118760074444888) (lf 7047028805) (lf 7047028805)) (node (lf 16846250187) (lf 882798990016725028) (lf 16846250187) (lf 16846250187)) (lf 3162451))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 105013293416468) (lf 11745452175) (lf 11745452175)) (node (lf 7583932489) (lf 990895278289027080) (lf 7583932489) (lf 7583932489)) (node (lf 113643749955258445145505848) (lf 909824988243640370) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956875) (lf 2064508) (lf 9731956875) (lf 9731956875)) (node (lf 8120639543) (lf 860290894329774122) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 765688909446594572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958111) (lf 972888577166475338) (lf 1958111) (lf 1958111))) (node (node (lf 10330573028833030750216) (lf 119860592590926) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 11806492703664705568800) (lf 122608700686404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 9002776801278559600660) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 1564833) (lf 666609717040283660) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063703115) (lf 76968229961736) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16175194343) (lf 990895278289027108) (lf 16175194343) (lf 16175194343)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 112160655638556) (lf 13356032135) (lf 13356032135)) (node (lf 32439284424723) (lf 107764957872164) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512453668972421138) (lf 972888576092618760) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8255332443) (lf 9002893914660080746552) (lf 8255332443) (lf 8255332443))) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 1099000916034355242) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 8117414146134136815628) (lf 1794139) (lf 1794139)) (lf 1157563659344281792)) (node (node (lf 14698373275) (lf 105012756471820) (lf 14698373275) (lf 14698373275)) (node (lf 1026932878649892996) (lf 108858631249990) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 846758100785922068) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 532513) (lf 891789698409218060) (lf 532513) (lf 532513)) (node (lf 1053955576194228362) (lf 909808493555515400) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7852679219) (lf 115455700910116) (lf 7852679219) (lf 7852679219)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 136351656640566) (lf 10403029131) (lf 10403029131)) (node (lf 12685041813) (lf 120952655151140) (lf 12685041813) (lf 12685041813)) (node (lf 7852417093) (lf 6789068428839538032652) (lf 7852417093) (lf 7852417093)) (node (lf 8389566525) (lf 882808888037507132) (lf 8389566525) (lf 8389566525))) (node (node (lf 7748434236364146507923) (lf 112163071557696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 1004411580903374904) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956382669815962) (lf 909804097522712588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 14965571592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865450695) (lf 1099000918181838922) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1108016365720617126) (lf 945837292588253204) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227975)) (node (node (lf 1324114368627269638) (lf 122604942589964) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 761933) (lf 6979616776) (lf 761933) (lf 761933)) (node (lf 8389599349) (lf 882796793409601574) (lf 8389599349) (lf 8389599349)) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 8043708236831480463376) (lf 1204363) (lf 1204363)) (node (lf 128655344124075) (lf 909832138022010900) (lf 128655344124075) (lf 128655344124075)) (node (lf 131405532684431) (lf 891813885987192840) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577781975) (lf 7453376411968333201450) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 136352864600136) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107859607) (lf 1004413778718703654) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 1098955282677268492) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105595) (lf 9002956971651933814852) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 8043744298613848326220) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 909834883244310596) (lf 516155) (lf 516155)) (node (lf 778331) (lf 1098959680723779604) (lf 778331) (lf 778331)) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 118753631862792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159881) (lf 1098997064119607384) (lf 7047159881) (lf 7047159881)) (node (lf 7584178253) (lf 93465468026916) (lf 7584178253) (lf 7584178253)) (lf 3424597))) (node (node (node (lf 107762072780933) (lf 112160655638556) (lf 107762072780933) (lf 107762072780933)) (node (lf 96218744414351) (lf 1098959680724262932) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052682756168) (lf 909834881834975240) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 141303956283609) (lf 7231970454783723536440) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706443) (lf 100067235512366) (lf 13892706443) (lf 13892706443)) (node (lf 1515703) (lf 1004410480452206634) (lf 1515703) (lf 1515703)) (node (lf 5973401673) (lf 801717706465624076) (lf 5973401673) (lf 5973401673)) (node (lf 8658067577) (lf 9002984000946279481426) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 136353267253326) (lf 6107144219) (lf 6107144219)) (node (lf 17248559293) (lf 909835989198389318) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 7305739396888977145876) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 1564827) (lf 122604942032908) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063694858) (lf 891789696731021320) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943791) (lf 945863679390810148) (lf 16040943791) (lf 16040943791)) (lf 3228009))) (node (node (node (lf 4899086345) (lf 131951865233436) (lf 4899086345) (lf 4899086345)) (node (lf 1378164161762451474) (lf 108858027065380) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 133055538446547) (lf 972892974139195400) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980599003) (lf 7969939296925250109496) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648923) (lf 909832140035276850) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825607806998102042) (lf 7748515293456293724172) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3219847)) (node (node (lf 33537051025421) (lf 107764958093380) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504854519879) (lf 1099000917913403462) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1892455) (lf 8117450179329202356244) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 12953329809) (lf 1004413776973873164) (lf 12953329809) (lf 12953329809)) (node (lf 5167996997) (lf 81370839941128) (lf 5167996997) (lf 5167996997)) (node (lf 16577896691) (lf 1098997064119549988) (lf 16577896691) (lf 16577896691)) (lf 3187075))) (node (node (node (lf 13624270987) (lf 113262180548666) (lf 13624270987) (lf 13624270987)) (node (lf 16443220153) (lf 14966128676) (lf 16443220153) (lf 16443220153)) (node (lf 7852499033) (lf 7969660049559096819724) (lf 7852499033) (lf 7852499033)) (node (lf 139105067245789) (lf 909830485801779260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 172037) (lf 119859653066816) (lf 172037) (lf 172037)) (node (lf 1423205656265465914) (lf 1004421476508172344) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6241869853) (lf 9002956940865608237068) (lf 6241869853) (lf 6241869853)) (lf 3293453)) (node (node (lf 103914386186381) (lf 105015306240008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575865442438) (lf 990907379560972370) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282160193960349040712) (lf 9002983966861419020308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162443)) (node (node (lf 15503581351) (lf 105013292859412) (lf 15503581351) (lf 15503581351)) (node (lf 5167947789) (lf 91266444738568) (lf 5167947789) (lf 5167947789)) (node (lf 16712114419) (lf 9002956955159259398182) (lf 16712114419) (lf 16712114419)) (lf 112159850332176))))) (node (node (node (node (node (lf 90117) (lf 102264245534736) (lf 90117) (lf 90117)) (node (lf 1507494) (lf 860280997248581652) (lf 1507494) (lf 1507494)) (node (lf 121509793800333) (lf 882798990016725000) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549861) (lf 1098969576328986662) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 138550948364346) (lf 1155085) (lf 1155085)) (node (lf 134152768077972) (lf 860285396503117862) (lf 134152768077972) (lf 134152768077972)) (node (lf 7852499013) (lf 765688905285795852) (lf 7852499013) (lf 7852499013)) (node (lf 1153060609606975708) (lf 990895279094595644) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188435) (lf 113263120072776) (lf 188435) (lf 188435)) (node (lf 139101174472891) (lf 882810542942093372) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788972978204) (lf 9003001976861882023948) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3490073)) (node (node (lf 121506840682645) (lf 122608700391432) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973286983) (lf 122609640210514) (lf 5973286983) (lf 5973286983)) (node (lf 909419) (lf 891803990382395428) (lf 909419) (lf 909419)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 119856431841296) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 1004418175557320724) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 101162049536008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 945849387216158762) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7526974222789667537028) (lf 138552156323916) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 990896932522786854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 7748380185467472363532) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056439) (lf 9003002007648207601732) (lf 2056439) (lf 2056439))) (node (node (lf 3825377289) (lf 8855419052257054507084) (lf 3825377289) (lf 3825377289)) (node (lf 1564855) (lf 972885278027612228) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 9002758786880050085908) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 221207) (lf 12818645000) (lf 221207) (lf 221207)) (node (lf 118760746303684) (lf 1098999268176199772) (lf 118760746303684) (lf 118760746303684)) (node (lf 1639378441600843852) (lf 972878680487821348) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3195229))) (node (node (node (lf 2617368583) (lf 7084369465202851627036) (lf 2617368583) (lf 2617368583)) (node (lf 1433745) (lf 122606955348004) (lf 1433745) (lf 1433745)) (node (lf 1513271052548505616) (lf 1098986069003108360) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 1153058410315284664) (lf 846777891995222072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 7527109351664846848054) (lf 1187857) (lf 1187857)) (node (lf 2039993) (lf 1004418177033715754) (lf 2039993) (lf 2039993)) (node (lf 8120901705) (lf 7748461250260765179916) (lf 8120901705) (lf 8120901705)) (node (lf 8657969217) (lf 9003002018643323879512) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 136353804124246) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512800755716) (lf 1004418178912763974) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852597349) (lf 9002839851673342902292) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 1564815) (lf 860288693293219852) (lf 1564815) (lf 1564815)) (node (lf 120410282221707) (lf 1098955282677071880) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 909835981346619428) (lf 1974385) (lf 1974385)) (lf 3244397))) (node (node (node (lf 2885787659) (lf 105564793733166) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 115461539381284) (lf 12550824083) (lf 12550824083)) (node (lf 6241853523) (lf 118754235842568) (lf 6241853523) (lf 6241853523)) (node (lf 16846250171) (lf 972878681561825336) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 990896933328093234) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 7453376395475658784780) (lf 138003407855819) (lf 138003407855819)) (lf 3318163)) (node (node (lf 51131384569877) (lf 76972189384712) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 1004421477716131914) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798631) (lf 9002902902068126203924) (lf 7986798631) (lf 7986798631)) (lf 3178821)) (node (node (lf 160535408844804) (lf 972854491702034444) (lf 160535408844804) (lf 160535408844804)) (node (lf 42336231399437) (lf 103358119837704) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 7969759143044550311974) (lf 16577880243) (lf 16577880243)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 109960827043856) (lf 155659) (lf 155659)) (node (lf 1342104577880973322) (lf 860288693830090772) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 120960038027404) (lf 990885382684229640) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986667575) (lf 7969822195638356869162) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797105876965343236) (lf 1572928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772796967) (lf 860290894061338662) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711205956) (lf 882782497342259212) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1139548161054572732) (lf 891820485338775620) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3691175955) (lf 119860189937736) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 103361073111100) (lf 12953559197) (lf 12953559197)) (node (lf 139103053652125) (lf 882786895388770324) (lf 139103053652125) (lf 139103053652125)) (lf 3391773)) (node (node (lf 103914386137229) (lf 111063492804616) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 990910678095855704) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 91266444738596) (lf 7181262891) (lf 7181262891)) (lf 3260753))) (node (node (node (lf 4630618117) (lf 138548129792016) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 990896931314827284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948873) (lf 909830483788398600) (lf 7583948873) (lf 7583948873)) (node (lf 66528305946681) (lf 1098971775352242218) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 918820095555379332) (lf 1785946) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 1098983323579875366) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 9002758782482003574796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023663) (lf 990900776652734534) (lf 2023663) (lf 2023663))) (node (node (lf 5973155849) (lf 8043744299713359953998) (lf 5973155849) (lf 5973155849)) (node (lf 11806492703664705601592) (lf 1004423676336767044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 7969759133148945661972) (lf 942183) (lf 942183)) (lf 3162411)) (node (node (lf 1319067) (lf 134148203995144) (lf 1319067) (lf 1319067)) (node (lf 14497161414) (lf 134148204068959) (lf 14497161414) (lf 14497161414)) (node (lf 7584210991) (lf 909830483788398628) (lf 7584210991) (lf 7584210991)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (node (lf 1974417) (lf 122607894986788) (lf 1974417) (lf 1974417)) (node (lf 6107586579) (lf 108858631045128) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410180837560) (lf 7969876246530466807864) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731956877) (lf 9297996782744185028662) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487963) (lf 1004423674591936554) (lf 33539064487963) (lf 33539064487963)) (node (lf 16644776150) (lf 9002839847275296391180) (lf 16644776150) (lf 16644776150)) (lf 17249018097)) (node (node (lf 14698111123) (lf 138553095848026) (lf 14698111123) (lf 14698111123)) (node (lf 125907840311429) (lf 990900776048754758) (lf 125907840311429) (lf 125907840311429)) (node (lf 827461) (lf 7748479269057321205780) (lf 827461) (lf 827461)) (lf 3277113)) (node (node (lf 2214830097) (lf 882782499154460684) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 846758097832804360) (lf 129207314768011) (lf 129207314768011)) (node (lf 17181843694) (lf 111057654333476) (lf 17181843694) (lf 17181843694)) (lf 3482023))) (node (node (node (lf 5033385995) (lf 109963377180726) (lf 5033385995) (lf 5033385995)) (node (lf 12685090995) (lf 118753631862820) (lf 12685090995) (lf 12685090995)) (node (lf 6241804357) (lf 134148204068872) (lf 6241804357) (lf 6241804357)) (node (lf 8389615677) (lf 7305793462074738245692) (lf 8389615677) (lf 8389615677))) (node (node (lf 12013756563) (lf 136351925076026) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 1098983324385181746) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8191345281055680184474) (lf 9002902897670079692812) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227913)) (node (node (lf 85837127663781805736280084) (lf 122605478772744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 111057654505546) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 9002920916466635718676) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 56628540203047) (lf 76972793782284) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241755205) (lf 115454224138248) (lf 6241755205) (lf 6241755205)) (node (lf 9224480056519836713138) (lf 846767996390572070) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7895909104260166680592)))) (node (node (node (node (lf 1204357) (lf 112159850332176) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 891817739512496148) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 97863514603528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 7305793452179133595690) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 112163608428616) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407855638) (lf 891817740720455718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 972854491231846412) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007711) (lf 7969939303522319876164) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 138551887888456) (lf 12282159239) (lf 12282159239)) (node (lf 1135012671898730652) (lf 891820484734795844) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135028616763637916) (lf 972858889278357524) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 115455096930312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899512329) (lf 118754235899992) (lf 4899512329) (lf 4899512329)) (node (lf 16846250155) (lf 891806189405683748) (lf 16846250155) (lf 16846250155)) (lf 3227987))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 81370840555540) (lf 16040452267) (lf 16040452267)) (node (lf 5167980561) (lf 103361072824328) (lf 5167980561) (lf 5167980561)) (node (lf 136905775554777) (lf 8117540267814424346674) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956871) (lf 136355548954736) (lf 9731956871) (lf 9731956871)) (node (lf 8120705081) (lf 1004406082405629994) (lf 8120705081) (lf 8120705081)) (node (lf 1777753) (lf 7305712370893166362636) (lf 1777753) (lf 1777753)) (node (lf 1958079) (lf 990902975675990090) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 8855419053356566134862) (lf 1269787) (lf 1269787)) (node (lf 12953559225) (lf 1098986074036666436) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 801722104512135188) (lf 1925349) (lf 1925349)) (lf 3408175)) (node (node (lf 1826977) (lf 1004384090159480844) (lf 1826977) (lf 1826977)) (node (lf 12175256455500821782538) (lf 828739301008310280) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175194319) (lf 103361072824356) (lf 16175194319) (lf 16175194319)) (lf 3342691))) (node (node (node (lf 891803995751956615) (lf 113260167282716) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 63225878470707) (lf 107758515421220) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361377491) (lf 990902974870536200) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255266907) (lf 7969885253729721565240) (lf 8255266907) (lf 8255266907))) (node (node (lf 1812111379) (lf 112162400469046) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 882810542271004722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 846753702739410956) (lf 51133398278219) (lf 51133398278219)) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 105013293342740) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357748953220) (lf 122608834904134) (lf 125357748953220) (lf 125357748953220)) (node (lf 6778560549) (lf 7305793440084505690132) (lf 6778560549) (lf 6778560549)) (lf 3277117)) (node (node (lf 4362346513) (lf 1004411577950584844) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173263995018) (lf 945837291111350280) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7986896947) (lf 1098993765584617508) (lf 7986896947) (lf 7986896947)) (lf 3449251))) (node (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (node (lf 16443220147) (lf 122610311200804) (lf 16443220147) (lf 16443220147)) (node (lf 5570600981) (lf 6936642381429482881036) (lf 5570600981) (lf 5570600981)) (node (lf 68727329235005) (lf 9002893916859104002108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 8855355995265201438784) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 945860937456959544) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 9002920912068589207564) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 86322065875085) (lf 105014500835336) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583378350214) (lf 972892981051457618) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642313) (lf 9002956945263654748180) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)) (node (node (lf 1324114369164140550) (lf 1098983321835044876) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 6241755149) (lf 134148203511816) (lf 6241755149) (lf 6241755149)) (node (lf 8389566565) (lf 9002893904764476096550) (lf 8389566565) (lf 8389566565)) (lf 100065222246416)))) (node (node (node (node (lf 80273610948740) (lf 113259361976336) (lf 80273610948740) (lf 80273610948740)) (node (lf 128654538793098) (lf 909808494965243924) (lf 128654538793098) (lf 128654538793098)) (node (lf 1071978770998051014) (lf 909828284765110280) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 8117459198623085019178) (lf 16577781943) (lf 16577781943))) (node (node (lf 112709673787525) (lf 117661435084876) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 945860936248999974) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 6567788564747913576460) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105591) (lf 8117540277710028996676) (lf 2105591) (lf 2105591))) (node (node (lf 1543675913) (lf 117661435084876) (lf 1543675913) (lf 1543675913)) (node (lf 516151) (lf 1004413780731969604) (lf 516151) (lf 516151)) (node (lf 778327) (lf 6936723450620822208532) (lf 778327) (lf 778327)) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 122610042732552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973286921) (lf 1099000919121363032) (lf 5973286921) (lf 5973286921)) (node (lf 8389533773) (lf 972875381952888868) (lf 8389533773) (lf 8389533773)) (lf 3424599))) (node (node (node (lf 1105927) (lf 1277980) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 1099000914557960212) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513252360850833424) (lf 945863679390810120) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 141303956283577) (lf 7305757431078695960632) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222791) (lf 9150422825756193669166) (lf 11745222791) (lf 11745222791)) (node (lf 16711622839) (lf 891817740988891178) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 6936804511016068513804) (lf 8120901719) (lf 8120901719)) (node (lf 8658067569) (lf 990907373722501202) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 138552290541646) (lf 3959644179) (lf 3959644179)) (node (lf 12953526433) (lf 909835982755938374) (lf 12953526433) (lf 12953526433)) (node (lf 1990891) (lf 7453313349478921994260) (lf 1990891) (lf 1990891)) (lf 3522863)) (node (node (lf 1826971) (lf 860278797688422412) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 945832893064773640) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 972885277557686308) (lf 16040911055) (lf 16040911055)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 136349911810076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1378164162030886930) (lf 122608834625572) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 119861130453138) (lf 990907372917112840) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980598971) (lf 8117513249515194957880) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (node (lf 138001394393267) (lf 945860937054306354) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 7969876222341210996748) (lf 121510733439179) (lf 121510733439179)) (lf 3227907)) (node (node (lf 33537319477269) (lf 118760074371160) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664488512367419398) (lf 945866978798223434) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7047274567) (lf 882786897804951572) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 105563922071696) (lf 945860934504169484) (lf 105563922071696) (lf 105563922071696)) (node (lf 630859) (lf 1098959680723648520) (lf 630859) (lf 630859)) (node (lf 16846332147) (lf 120953259130916) (lf 16846332147) (lf 16846332147)) (lf 3219847))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (node (lf 16443187349) (lf 134153237332004) (lf 16443187349) (lf 16443187349)) (node (lf 6241853461) (lf 8117234002149041668108) (lf 6241853461) (lf 6241853461)) (node (lf 139105067049149) (lf 945859282820808764) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312403) (lf 131954281152576) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114716) (lf 1004423675531460664) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725718605853) (lf 8117540246923703418892) (lf 68725718605853) (lf 68725718605853)) (lf 3326221)) (node (node (lf 121506572230797) (lf 122607894986760) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 990907373118521426) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 990873288862040084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195211)) (node (node (lf 12282290311) (lf 81370236092436) (lf 12282290311) (lf 12282290311)) (node (lf 6241755149) (lf 1098969576328445960) (lf 6241755149) (lf 6241755149)) (node (lf 16980549875) (lf 8117540261217354580006) (lf 16980549875) (lf 16980549875)) (lf 1179664))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 1004396185324437524) (lf 1400875) (lf 1400875)) (node (lf 120960038027460) (lf 891806189405683720) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863588) (lf 7231952432688632627242) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 109964048269376) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036513428) (lf 1004400584578973734) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241689621) (lf 801717702841630732) (lf 6241689621) (lf 6241689621)) (node (lf 1153060609606975676) (lf 1098981670956892220) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 188423) (lf 8855365006862502707272) (lf 188423) (lf 188423)) (node (lf 12685107357) (lf 972882535489667132) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766861) (lf 1098955282677825548) (lf 139103053766861) (lf 139103053766861)) (lf 3162395)) (node (node (lf 103914654638221) (lf 108864469516296) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047028807) (lf 1098993770618060882) (lf 7047028807) (lf 7047028807)) (node (lf 1007723) (lf 909818389160312868) (lf 1007723) (lf 1007723)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 8855419019271705673744) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 972882532805312532) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231113) (lf 1098979471933243400) (lf 5302231113) (lf 5302231113)) (node (lf 70926621122665) (lf 8117540263416377835562) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 918813498284261508) (lf 1687630) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925142) (lf 1004423674323501094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7969741114352389636108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056431) (lf 1098986069003403332) (lf 2056431) (lf 2056431))) (node (node (lf 5972860937) (lf 131955086458956) (lf 5972860937) (lf 5972860937)) (node (lf 1564847) (lf 1004421477313478724) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 6789167512429386874900) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 778267) (lf 6980100104) (lf 778267) (lf 778267)) (node (lf 118760746303684) (lf 1098999263142862940) (lf 118760746303684) (lf 118760746303684)) (node (lf 1639378441198141516) (lf 101162049536036) (lf 1639378441198141516) (lf 1639378441198141516)) (lf 3277149))) (node (node (node (lf 2617434119) (lf 7527091322972686172188) (lf 2617434119) (lf 2617434119)) (node (lf 1974447) (lf 105015306240036) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 909835981346619400) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 9002857885863061717048) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140973577) (lf 102266795671606) (lf 1140973577) (lf 1140973577)) (node (lf 16711688377) (lf 972882534281707562) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 7969822179145682452492) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050873) (lf 1098997064119681112) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 138552827412566) (lf 12550643867) (lf 12550643867)) (node (lf 125907840344261) (lf 972886383981690950) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 7231970434992514236436) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 1826959) (lf 1004403881369075724) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 81366276538376) (lf 129207314800843) (lf 129207314800843)) (node (lf 925807) (lf 990900775847247908) (lf 925807) (lf 925807)) (lf 3309933))) (node (node (node (lf 5033271307) (lf 1425454) (lf 5033271307) (lf 5033271307)) (node (lf 16308986035) (lf 115455096930340) (lf 16308986035) (lf 16308986035)) (node (lf 5973368901) (lf 1098997064119549960) (lf 5973368901) (lf 5973368901)) (node (lf 16846119099) (lf 9002983986652628320312) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 1004423675128807474) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 7969885229540465754124) (lf 120410684874907) (lf 120410684874907)) (lf 3326211)) (node (node (lf 51131384569869) (lf 122604941836296) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486189767) (lf 990902975072010314) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912794663) (lf 7969903248337021779988) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 160535408844804) (lf 1004421473555382284) (lf 160535408844804) (lf 160535408844804)) (node (lf 6241755211) (lf 107756703219720) (lf 6241755211) (lf 6241755211)) (node (lf 16846315731) (lf 765703203097755686) (lf 16846315731) (lf 16846315731)) (lf 3441023)))) (node (node (node (node (lf 1161938600137375748) (lf 7600977371862391160848) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1342130966965370923) (lf 882810540257738772) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120960037978252) (lf 93465468026888) (lf 120960037978252) (lf 120960037978252)) (node (lf 16712130803) (lf 8117396148228301717546) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474236461066) (lf 131954281152576) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 30239992635415) (lf 882810541465698342) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672228290580) (lf 891789696731217932) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1153060609204125884) (lf 9002902928456405270596) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 5838921751) (lf 8855419050058031251528) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 122608163815484) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944780) (lf 891794094777729044) (lf 138553297944780) (lf 138553297944780)) (lf 3440925)) (node (node (lf 121506572181645) (lf 111057050353672) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 990910671653404760) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 828755793682972708) (lf 16040943819) (lf 16040943819)) (lf 3293521))) (node (node (node (lf 2483200005) (lf 9298275985030361579536) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 990873288258060308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302198289) (lf 945859281344233480) (lf 5302198289) (lf 5302198289)) (node (lf 66527500640313) (lf 846774593460338738) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 1966192) (lf 3154255887) (lf 3154255887)) (node (lf 4362543159) (lf 1099000915765919782) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 7305676342096147333132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023647) (lf 1098987168515031110) (lf 2023647) (lf 2023647))) (node (node (lf 10330573015638220111880) (lf 117661569302606) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 96718788228421268288241696) (lf 107764958167108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 8117333085738890510356) (lf 942187) (lf 942187)) (lf 3244331)) (node (node (lf 1319063) (lf 134155384815624) (lf 1319063) (lf 1319063)) (node (lf 14497161412) (lf 134155384815720) (lf 14497161412) (lf 14497161412)) (node (lf 7449731119) (lf 945859281344233508) (lf 7449731119) (lf 7449731119)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (node (lf 131954281660560) (lf 105015977410596) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 1098987168514752520) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615707) (lf 8117450199120411656248) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715085) (lf 7527136373262611120182) (lf 10805715085) (lf 10805715085)) (node (lf 67624059232307) (lf 105014769811498) (lf 67624059232307) (lf 67624059232307)) (node (lf 136354006221000) (lf 7231970430594467725324) (lf 136354006221000) (lf 136354006221000)) (lf 17249018049)) (node (node (lf 12550627467) (lf 136355548954736) (lf 12550627467) (lf 12550627467)) (node (lf 125358017413317) (lf 1004423676470984774) (lf 125358017413317) (lf 125358017413317)) (node (lf 827429) (lf 7969840197942238478356) (lf 827429) (lf 827429)) (lf 3391803)) (node (node (lf 4362346525) (lf 1004410478438940684) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398221003) (lf 882786895388639240) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1990771) (lf 972892974139195428) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 5033517067) (lf 1490998) (lf 5033517067) (lf 5033517067)) (node (lf 12416606357) (lf 122610042732580) (lf 12416606357) (lf 12416606357)) (node (lf 7852499027) (lf 666609713080860684) (lf 7852499027) (lf 7852499027)) (node (lf 8658067517) (lf 7969876248729490063420) (lf 8658067517) (lf 8658067517))) (node (node (lf 14161240211) (lf 138550948364346) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 882810542673657912) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 7969903243938975268876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 12818087944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023109831) (lf 122609103339594) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 7969939277134040809492) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 56628003266567) (lf 105012756545548) (lf 56628003266567) (lf 56628003266567)) (node (lf 630853) (lf 118753161674760) (lf 630853) (lf 630853)) (node (lf 2007157) (lf 7748515307749944885286) (lf 2007157) (lf 2007157)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1138823) (lf 8855355968876922372112) (lf 1138823) (lf 1138823)) (node (lf 129205167022219) (lf 891794096455729172) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813078204559) (lf 846777889042399240) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 7453367404769078444074) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787531) (lf 1638472) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 1004411579695415334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 990868890009763852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974943) (lf 8117513256112264724548) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 113263388508236) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1004411581708681284) (lf 1564735) (lf 1564735)) (node (lf 138553297830044) (lf 990873288056274964) (lf 138553297830044) (lf 138553297830044)) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 122609640030216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 48933166948361) (lf 122610042863704) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 909820588183601188) (lf 15772246187) (lf 15772246187)) (lf 3277139))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 122605479460884) (lf 11745419407) (lf 11745419407)) (node (lf 7583932433) (lf 1098981670956531720) (lf 7583932433) (lf 7583932433)) (node (lf 136905775554745) (lf 972875383026942002) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (node (lf 1405189058732695606) (lf 882810541734133802) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120901719) (lf 7969795157547918180364) (lf 8120901719) (lf 8120901719)) (node (lf 9445859000902036996286) (lf 1098989367538286666) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 9298140911126400680014) (lf 1946378251) (lf 1946378251)) (node (lf 141300197728441) (lf 1098986069003329604) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 6936804515414115024916) (lf 1990885) (lf 1990885)) (lf 3440943)) (node (node (lf 1269911) (lf 105012755988492) (lf 1269911) (lf 1269911)) (node (lf 12175328513094859710474) (lf 846753699786227720) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16175194287) (lf 1098981670956531748) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 1140924423) (lf 117658213859356) (lf 1140924423) (lf 1140924423)) (node (lf 1378133375436873746) (lf 122608700391460) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 120410953375891) (lf 111057654333448) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 891813888269008952) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 113261912113206) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 891817741525762098) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 9002857861673805905932) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 1286173) (lf 12818571300) (lf 1286173) (lf 1286173)) (node (lf 125358017388676) (lf 1098987173548294214) (lf 125358017388676) (lf 125358017388676)) (node (lf 16443547845) (lf 7748515297854340235284) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 10805813393) (lf 909832137485139980) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 972858889278226440) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8255332403) (lf 990910671452045348) (lf 8255332403) (lf 8255332403)) (lf 3506553))) (node (node (node (lf 13624254603) (lf 109963645616186) (lf 13624254603) (lf 13624254603)) (node (lf 16443138197) (lf 12818645028) (lf 16443138197) (lf 16443138197)) (node (lf 7852417045) (lf 7231790286609372577804) (lf 7852417045) (lf 7852417045)) (node (lf 8389369917) (lf 891816087292264508) (lf 8389369917) (lf 8389369917))) (node (node (lf 172051) (lf 113262583201856) (lf 172051) (lf 172051)) (node (lf 68723839311901) (lf 1004418177973239864) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869901) (lf 7969939272735994298380) (lf 6241869901) (lf 6241869901)) (lf 3244301)) (node (node (lf 103914386186389) (lf 122606686879752) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177416278150) (lf 972892974609006674) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108807751488355205487820872) (lf 8117540251321749930004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293511)) (node (node (lf 12282355879) (lf 1098955282677751820) (lf 12282355879) (lf 12282355879)) (node (lf 630797) (lf 765703198936973320) (lf 630797) (lf 630797)) (node (lf 13724936103172250681444) (lf 7969903258232626429990) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 8855364976076177129488) (lf 1089541) (lf 1089541)) (node (lf 128655344099466) (lf 1004413777510744084) (lf 128655344099466) (lf 128655344099466)) (node (lf 999912930287337614) (lf 945857082320945160) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 891806191687614506) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 119860458373196) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 1004418176765280294) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 6936723446222775697420) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105583) (lf 972885278631592004) (lf 2105583) (lf 2105583))) (node (node (lf 3825393673) (lf 8855401037858544992332) (lf 3825393673) (lf 3825393673)) (node (lf 516143) (lf 945863686705791044) (lf 516143) (lf 516143)) (node (lf 778319) (lf 7231871355800711905300) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 8117414157133615890572) (lf 120959097602056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028745) (lf 120959097700444) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594113032268) (lf 846777889042399268) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3490135))) (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 105014500835364) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716463577138528272) (lf 972885277557686280) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 136905641107641) (lf 7748479288848530505784) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 13892706439) (lf 9297996778346138517550) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 1004411579963850794) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901705) (lf 7231952416195958210572) (lf 8120901705) (lf 8120901705)) (node (lf 8658067521) (lf 9003002015344788996178) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 119861129461846) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 1004413780866187334) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 133056612319460) (lf 7969822183543728963604) (lf 133056612319460) (lf 133056612319460)) (lf 3162419)) (node (node (lf 1237135) (lf 1004393985764278284) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 972854491231649800) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 990899676335603748) (lf 16040911023) (lf 16040911023)) (lf 3342697))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 111063492804644) (lf 12550856883) (lf 12550856883)) (node (lf 133055269986450) (lf 115455700910088) (lf 133055269986450) (lf 133055269986450)) (node (lf 16846315739) (lf 945857083797553208) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 972882534818578482) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439131) (lf 8117450174931155845132) (lf 121510733439131) (lf 121510733439131)) (lf 3252619)) (node (node (lf 51129505521677) (lf 12818645087) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736546106405347334) (lf 1004418179181199434) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274535) (lf 9002893894868871446548) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 19596091396) (lf 945832893937762316) (lf 19596091396) (lf 19596091396)) (node (lf 5167996941) (lf 91262015537160) (lf 5167996941) (lf 5167996941)) (node (lf 16443662547) (lf 1098999263142838308) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 13624369291) (lf 1523770) (lf 13624369291) (lf 13624369291)) (node (lf 16443220117) (lf 134148203995172) (lf 16443220117) (lf 16443220117)) (node (lf 7852466245) (lf 666609717644263436) (lf 7852466245) (lf 7852466245)) (node (lf 141304224719069) (lf 8117540273311982485564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312389) (lf 138551351017536) (lf 10537312389) (lf 10537312389)) (node (lf 1423205656265465884) (lf 105015709335608) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8389369933) (lf 972854492306014220) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 121508719730843) (lf 105015977410568) (lf 121508719730843) (lf 121508719730843)) (node (lf 4899528773) (lf 1004423677276291154) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044872) (lf 9003001981259928535060) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3244363)) (node (node (lf 15503646887) (lf 122605478903828) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 801734195516096520) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028069) (lf 972868785957175334) (lf 139104933028069) (lf 139104933028069)) (lf 136349106503696))))) (node (node (node (node (node (lf 90119) (lf 7527172381168909221904) (lf 90119) (lf 90119)) (node (lf 32438747488267) (lf 860285395295158292) (lf 32438747488267) (lf 32438747488267)) (node (lf 990904631520952460) (lf 909820588183601160) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 7305739408983605051434) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 112163071557696) (lf 15944059559941) (lf 15944059559941)) (node (lf 134153036562580) (lf 860288695038050342) (lf 134153036562580) (lf 134153036562580)) (node (lf 7852498965) (lf 828739301008506892) (lf 7852498965) (lf 7852498965)) (node (lf 9445872513900345000124) (lf 7969885260326791331908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 450583) (lf 8043744296414825070664) (lf 450583) (lf 450583)) (node (lf 16980091067) (lf 103361072848956) (lf 16980091067) (lf 16980091067)) (node (lf 121510733389981) (lf 828743699055018004) (lf 121510733389981) (lf 121510733389981)) (lf 3277083)) (node (node (lf 121506840682637) (lf 108858027065352) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528713) (lf 1098993765584724050) (lf 4899528713) (lf 4899528713)) (node (lf 876619) (lf 945847186716147748) (lf 876619) (lf 876619)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 131951059927056) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 972858889748545556) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583948877) (lf 882808885621522440) (lf 7583948877) (lf 7583948877)) (node (lf 66528306077785) (lf 972870984980430890) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 918820095555379338) (lf 138552290541646) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361651826838) (lf 105014501376038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 8117315066942334484492) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056415) (lf 8117477228414757322822) (lf 2056415) (lf 2056415))) (node (node (lf 5973155861) (lf 136353133035596) (lf 5973155861) (lf 5973155861)) (node (lf 1581121) (lf 990899682979577924) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 6936741465019331723284) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 778263) (lf 14966128648) (lf 778263) (lf 778263)) (node (lf 13490503876) (lf 1099000919389798492) (lf 13490503876) (lf 13490503876)) (node (lf 1639378441600794700) (lf 882808885621522468) (lf 1639378441600794700) (lf 1639378441600794700)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (node (lf 1581201) (lf 122607492284452) (lf 1581201) (lf 1581201)) (node (lf 6107619411) (lf 972886377069330440) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 7453367412465659838520) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 8855274924974350483510) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 972870984376451114) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 8117396131735627300876) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249050865) (lf 1098999263142936668) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 131956025983066) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342661) (lf 972886377539240006) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7305757411287486660628) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 8191210140627507527822) (lf 860290892316508172) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 765693303332175880) (lf 120410416439435) (lf 120410416439435)) (node (lf 925801) (lf 108858631045156) (lf 925801) (lf 925801)) (lf 3342701))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (node (lf 133602945163411) (lf 122609640030244) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852466259) (lf 120953259130888) (lf 7852466259) (lf 7852466259)) (node (lf 2072701) (lf 9003002001051137835064) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 119859250413626) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 105015306682418) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 8117459182130410602508) (lf 138003407855771) (lf 138003407855771)) (lf 3178761)) (node (node (lf 85835946946058649289785356) (lf 105013292728328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 1004423676739420234) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 8117477200926966628372) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 1368103) (lf 990868890211549196) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 108856349065224) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315699) (lf 7969840207837843128358) (lf 16846315699) (lf 16846315699)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 7896125277042280857616) (lf 1106053) (lf 1106053)) (node (lf 1342130966160039946) (lf 882786897200971796) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1695823) (lf 882803388063301640) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 828755796904312874) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474035109892) (lf 136352327729216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633258023) (lf 882796792805621798) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308436063285182484) (lf 909804095509135372) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1056863) (lf 7969903274725300846660) (lf 1056863) (lf 1056863))) (node (node (lf 12282159251) (lf 131954818023496) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472861) (lf 1098981670956818492) (lf 139101174472861) (lf 139101174472861)) (node (lf 121510666272924) (lf 909808493555646484) (lf 121510666272924) (lf 121510666272924)) (lf 3490077)) (node (node (lf 121508719730837) (lf 122609103093768) (lf 121508719730837) (lf 121508719730837)) (node (lf 5973286981) (lf 1004423677678944344) (lf 5973286981) (lf 5973286981)) (node (lf 16040943787) (lf 846770192460890148) (lf 16040943787) (lf 16040943787)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 95667980976156) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1004423673115541524) (lf 11745452199) (lf 11745452199)) (node (lf 7583948817) (lf 972880879511109640) (lf 7583948817) (lf 7583948817)) (node (lf 113643749955258445950812216) (lf 882803390479368242) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 2031736) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 860285396771553322) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 7969759128750899150860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023615) (lf 945866979402203210) (lf 2023615) (lf 2023615))) (node (node (lf 10330573028833030750228) (lf 8855401038958056620110) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 11806492703664705601568) (lf 107759119622212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1594336947366314084) (lf 765693307493105684) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3309867)) (node (node (lf 1319055) (lf 860268902083624972) (lf 1319055) (lf 1319055)) (node (lf 58829174300683) (lf 666609712007053320) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 972880879511109668) (lf 16175194347) (lf 16175194347)) (lf 3228003))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 103360468844580) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 945866977925742600) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 882806689014251576) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662170764) (lf 9150449851752004452406) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 1098983323848310826) (lf 32439015923739) (lf 32439015923739)) (node (lf 16644776136) (lf 7969840193544191967244) (lf 16644776136) (lf 16644776136)) (lf 17248952513)) (node (node (lf 14698111115) (lf 138554572243056) (lf 14698111115) (lf 14698111115)) (node (lf 112163609419908) (lf 108864469794886) (lf 112163609419908) (lf 112163609419908)) (node (lf 7852564549) (lf 8117414150532183326740) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 270353) (lf 891817738975625228) (lf 270353) (lf 270353)) (node (lf 981897982156300426) (lf 891794094777597960) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7852679251) (lf 990907372917112868) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 120959097602084) (lf 16443187379) (lf 16443187379)) (node (lf 6241804309) (lf 6124985642184786214924) (lf 6241804309) (lf 6241804309)) (node (lf 8389566557) (lf 8117450201319434911804) (lf 8389566557) (lf 8389566557))) (node (node (lf 14161436819) (lf 109964048269376) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1004410481391730744) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029609626) (lf 8117477196528920117260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 85837127663780156267462668) (lf 6375637000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393151111) (lf 1098989367538212938) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 8117513229723985657876) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 56628540137479) (lf 76972794044428) (lf 56628540137479) (lf 56628540137479)) (node (lf 5167947789) (lf 120952453365768) (lf 5167947789) (lf 5167947789)) (node (lf 8121131123) (lf 7969876236634862157862) (lf 8121131123) (lf 8121131123)) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 7896134284241535614992) (lf 1204359) (lf 1204359)) (node (lf 102266259726474) (lf 1004411578487455764) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532717199) (lf 882806686598234120) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 882798992432857130) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093899) (lf 131954818023496) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107957911) (lf 909832139229970470) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 76972793561100) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138689183988937637950) (lf 945863680867319876) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 9298086866831360507980) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 909834889686761540) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 81370840072212) (lf 1826911) (lf 1826911)) (lf 3473695)) (node (node (lf 8117414157133615939732) (lf 118760074313736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729259970569) (lf 1098997069152944216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498567338) (lf 972870983906312228) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391829))) (node (node (node (lf 13221666949) (lf 109961632350236) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 1098983322371915796) (lf 16040452263) (lf 16040452263)) (node (lf 7583899665) (lf 891820483057057800) (lf 7583899665) (lf 7583899665)) (node (lf 136905775325369) (lf 990889781536456754) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745222795) (lf 138555109113976) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 882798991828877354) (lf 12953526455) (lf 12953526455)) (node (lf 729175) (lf 8117369110137863028748) (lf 729175) (lf 729175)) (node (lf 2105473) (lf 8117540285406610391122) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 131955220676686) (lf 3959660571) (lf 3959660571)) (node (lf 12953559201) (lf 1099000917779185732) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 7231952420594004721684) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 1269903) (lf 76972189581324) (lf 1269903) (lf 1269903)) (node (lf 12175328519691929477130) (lf 882782497342062600) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16040943823) (lf 909834881834975268) (lf 16040943823) (lf 16040943823)) (lf 3211625))) (node (node (node (lf 4899020805) (lf 119857237147676) (lf 4899020805) (lf 4899020805)) (node (lf 1378164162030911539) (lf 108864469516324) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 133605092909203) (lf 1098989367538040840) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 7969903268128231079992) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 8855364996966898057270) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 1004411580500721714) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 7453367388276404027404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 33537051025429) (lf 105014501302310) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 1098987168514957382) (lf 1630279) (lf 1630279)) (node (lf 16376438980) (lf 7969876226739257507860) (lf 16376438980) (lf 16376438980)) (lf 3375425)) (node (node (lf 12953329821) (lf 909804096918732812) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 990873288056143880) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 118754235842596) (lf 7718199347) (lf 7718199347)) (lf 3539321))) (node (node (node (lf 11476787339) (lf 112162668904506) (lf 11476787339) (lf 11476787339)) (node (lf 12685090965) (lf 6980100132) (lf 12685090965) (lf 12685090965)) (node (lf 6241853509) (lf 7748299120674179547148) (lf 6241853509) (lf 6241853509)) (node (lf 114852675792889672658288700) (lf 8117477222917199183932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 237589) (lf 117660629778496) (lf 237589) (lf 237589)) (node (lf 1423172670715281436) (lf 972882535221231672) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8389369947) (lf 945832894541742092) (lf 8389369947) (lf 8389369947)) (lf 3260685)) (node (node (lf 121506572230805) (lf 105014769303560) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575462789254) (lf 1004421478253002834) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282196226605860044900) (lf 972858890352525332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3342663)) (node (node (lf 11745419399) (lf 1099000914021089292) (lf 11745419399) (lf 11745419399)) (node (lf 6241755205) (lf 972868784883023880) (lf 6241755205) (lf 6241755205)) (node (lf 139104933028083) (lf 909818391173873702) (lf 139104933028083) (lf 139104933028083)) (lf 109960827043856)))) (node (node (node (node (lf 872488965) (lf 8043744265628499492880) (lf 872488965) (lf 872488965)) (node (lf 1053944579064422538) (lf 945860935041040404) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071978770998050958) (lf 972878680487821320) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 7969903260431649685546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112710479093893) (lf 1671244) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 972882534013272102) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 7231871351402665394188) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105567) (lf 9002983993249698086980) (lf 2105567) (lf 2105567))) (node (node (lf 2214764553) (lf 9150548943038434689100) (lf 2214764553) (lf 2214764553)) (node (lf 1581247) (lf 945863680263340100) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 7748380189865518874644) (lf 1827035) (lf 1827035)) (lf 3227941)) (node (node (lf 270363) (lf 120952655151112) (lf 270363) (lf 270363)) (node (lf 57730333745161) (lf 120953259155548) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639378441600843876) (lf 882806686598234148) (lf 1639378441600843876) (lf 1639378441600843876)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 122606686879780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052682756112) (lf 990899676335603720) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 141303956054201) (lf 7969840217733447778360) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892968591) (lf 109962840309806) (lf 13892968591) (lf 13892968591)) (node (lf 1581241) (lf 909832139498405930) (lf 1581241) (lf 1581241)) (node (lf 729161) (lf 7305739392490930634764) (lf 729161) (lf 729161)) (node (lf 8658034801) (lf 1098993765584797778) (lf 8658034801) (lf 8658034801))) (node (node (lf 85232590957988797898440714) (lf 8855419057754612645974) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 945864786217418822) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 8117396136133673811988) (lf 1876069) (lf 1876069)) (lf 3195187)) (node (node (lf 1564823) (lf 860280996711710732) (lf 1564823) (lf 1564823)) (node (lf 113813212455051) (lf 990868890009567240) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 107759119400996) (lf 16040714415) (lf 16040714415)) (lf 3178861))) (node (node (node (lf 1006739467) (lf 100067235512366) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 111057050353700) (lf 12282388627) (lf 12282388627)) (node (lf 133055538421906) (lf 1098993765584617480) (lf 133055538421906) (lf 133055538421906)) (node (lf 16846315707) (lf 9002956965054864048184) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 105565599039546) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 972875382422962226) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 882782499758440460) (lf 138003542139083) (lf 138003542139083)) (lf 3285391)) (node (node (lf 33537050976269) (lf 134153237332063) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504451858438) (lf 972888583004946506) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927719) (lf 8117459186528457113620) (lf 7449927719) (lf 7449927719)) (lf 3522881)) (node (node (lf 19596607525) (lf 1004418175020449804) (lf 19596607525) (lf 19596607525)) (node (lf 51132458688581) (lf 93461307228168) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662515) (lf 134148204068900) (lf 16443662515) (lf 16443662515)) (lf 3539325))) (node (node (node (lf 13624500363) (lf 131953878499386) (lf 13624500363) (lf 13624500363)) (node (lf 103366442500244) (lf 134155384815652) (lf 103366442500244) (lf 103366442500244)) (node (lf 5973254165) (lf 9002677717688710758412) (lf 5973254165) (lf 5973254165)) (node (lf 141304224522429) (lf 972880880585080892) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85771907383428) (lf 112163608428616) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 122607895380024) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 9002983962463372509196) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 88521223348365) (lf 107764957872136) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259987013) (lf 115461539561554) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 1098959680724336660) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260747)) (node (node (lf 1035927981531652230) (lf 860278798225293332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 828755793682972680) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582645) (lf 9002983976757023670310) (lf 16980582645) (lf 16980582645)) (lf 8043564121643404345360))))))
set_option maxRecDepth 524288 in
private def p31337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13b628f84ec89d7147c27544ef8a3e13ba785c5211e153c7e1918f1e9f7300dc77447018fa61c023cec7a90f391d1e3e987469be701240e34d1f9a3e37ca2b6c56d0c851956028856f06f102ee32d865504d102de05d80b700353a4e7d985ca9bdb37b4233848108fa35526f6cded08ea11c46ab4ded9ada12247494d1f9f72347c2448dec9f7311d42388d1c9f6f0734177813702d53a5623a8e949f6b122423a8e968e231d843884f958cb60b926decf951b72342c2378dbc9f6716c42d7853c8fa31f4c3e84fb198662f040af8bd89f5f3ebc7d8816302ca2eba7d8cbd702be2efa7d7cbcb176a05846184fad9aba3a7c2348e989f5735f475184731d793ea634d86a30d053e9e2f48fa8907f3e9c41f4df98a4218641b484ae9be7348c6fc84731be53ea6077845c9f4f223c17788809f4b00cc2d34de99a42329c0af8de89e1f00d478742e786420b9a7d1c3fd06a93b36766844712853e86072845e9f3f14842654f9d8a3e148422c4f9b8ada15a435a4f9981ca11727cbc65b05cd316662c8c5b08d2318262cc47b08de31627cacf951a2211ac68a4f95890a11cc6e747798d8e1de27c9c6c906793e463dd86ed8f4e1bb27c7c0ad04590ba619082e89f1b0c8432d82e89f1705140cc4f898b2a01fc10e4f878a8a15ea2dcc5bd0b7214f27c2c06304213e0e7c18e9d071a3a1a7c1c39707023aa27c0c4c3121112e625d84b912213dfe7bf812b024a31c27bfccc5024631e27bec58900c63da4108872b0de134965ff8d25024a382a7bdc6a30d321922776c58b1dda3de603682108ed31e9c3b44f7798b631a42388c3e9eeb3dd4243846f18bd3dd662d847518d13dce36486889ee316ac18e80ad04553dbe35e832c9edb0d0c2cd85789ed70fb42a5834283cb008c0f24f6980c63cf27b3c5490ce216927b2c54d0b12018c79c820f0e561c6a7b1ce610d8a1ad27b0c5230a420de27afc12b024a34da39ec7d90e793d7644f859b11613d6e05a80ce9eb315342a48dc09eaf03bc230429386360a4a7aac64b0ec93d46012834284cf006c770826705493d1603a83ce9e6b1484771801b0282071a398c7e30e613c5e0d881c3019d1c2e3ee870a9cc3195c32a853c815716342e040a7814e00440554e5380ea0f4220fc523017e107a69ec07507a51f0e019872700351de62d786b4833b147c19086650d69066e0cd81ab03391ba62a381e28dc71594023835e8dbb078436cc05b0e3a192e3ed86e887bf398c1018c1f1b463d1429f83df03c21c7c36e87c30dea1b6472b8f171cca192c705806d0dc6199c33786711cc238fc3bc8cc507d23cea3bcc40303221452371c5870dab171c2cf464b983e368c7a2853f07be078438f86dd0f861bd438d86d50ef21b6472b85871e2e39942998ef9045e331410d806507d23cfc729808f076e1694730834502aa1344333851287bf307c6d18f450a7e078c60f8e4b072e3c5c7a286d91cae399429f87230dc61da41a183e307be12246628e611a7a00cc0c68f3501fd191e325869b0c8d3d160118da29e431b1c34146d99e8a307c78b8e650a7e14cc7908e4b1b463d441e88f47198a00d40f185c7183e0e742998f4507a2103c1e98f171cca1c7436c87871eaa0fc473084db1cb211d469e818d01513d5621e8f53818602927a3c40f03c21c7436c8787073a0fd47a34f5187ae0ff4730866f0b8e3d3e0f08f4d8a4e3d2e795871e9e933bec2ce4f47818e171c21e4f219e2e3c827a2cc1f00ea331400f805d0a7e368c7a1c1e11e831c7c36e86f51e793cfe33783fb0b493cf600f83f51e77031c0454e538b0e0f6c7294f398052079279bc5870b413cd678b8e6501ca11c472c4f338b121682798c0a102e605fc0e34f2f86861694796c7671e571f3c3e14f298b8e15e278bcf171b46155472580310a7e078a793c7bf0b413c963b486e31e471c8c0f04f178e461b8c3b48da30aaa392c018853f1e2e0fb41a14f178aaa3c5c7254f21867e155a78fc61d022e0a9278ec7790daa3c6e38d81e09e33171c2d04f178722398a729ce630a7e14c402e85c71ca6168477583b49ca70054207841106ea394a78ac7790fb21c6a789c18d01fd3c4629a8f0f88060d52786c55103c93c2e30e811709593c263bc87d90de13c1e01a83509e0b05841fd80909e0704c4780c6311ddf1c0c3d487d48b4f01cc05045a387b63bba293c5a70a4e168a77fc58707ca169277ec59500fe0f4277dc5290af13be60398ef3845e086a393c0e101be071a346cef30e4d107e2df841e8d171a2c34c868c9ddf000c7774ef78a46107a3bac7a70ee93bd63ec87788edb1b543b64ef38fb21ed26cac5890b0e3652395c7d90e5538563b7877a8f2b16242c38e148dbf1b7c3ca400180023bc62ad835c8f6f1b643db476f8db21dba777c58707693bb61da87810e5d3bae3bc87d90f7d1ca63ed87289dd315541aa47818dc61e02773c7d90e4d1d063a0872d8f9e1cb2772c55d0af53b8e088811500353b86089810f00353b7e32c814709d90cbe18b832e9dbb08e410b4edb835a06d40cc4ed9835e06dc0cc4ed7890611ac72f4ed59daa39b41cc8e709dab0e4c1c88c329da710ac48a4ed18862109c4814ecf809201340e34ecd929212d449e4ec9806a3b22765cecb1d9a007c0118c6c9d9b3b2c5e28029175d3b2e0108027005a2ec2764c3ff06a9) (ReplayFast.packedGroup 6 0x172c2e383f511e51cee8408a3d154e151c114802d03c21c7c79583d71e310b3611480f3036206e418f82ed059a26ec0c9815f10690b36166906515050b361668aab0c4b09bc10146238aaa3c3a166c2ed045203cc2f68285212211d454d4229947a2a9c2a3895706420c54192831f13fe080c155827704f609b45458aab1506077c39087532132189c311862511820b341648a8120ca218c10c89bb0b0208a439d48c186420c8c18f88c105ee0a5408381c90e931d24381812ea133080c1619098a1371c843d985f4a1330c7c447509787da169284ac5dd0c09422e2e8908b1505424e06b80d515362a0c848c3210646423e07785e904d1423601a8354a1170c8419185cd0b9e09a40778a9aa10316248408a80a1133cac2cf507d83ba41ee83e808a8e83000c00282110e82096a39dca3d1f761c7c795854d0b3e168433883d707f241ec55542298b5608a439d8696a0cb0c8418f887320ca421e190832520ed42164478871855a21c2841c063011d420619083250b02161c10f807f152d41fe1648f858b123e1283ec6f50e3d41ee7dc8a8ca0f3171c2bf507780e6085a83ac5290aed41ce2488499152641c61c6855b00820d7a837c37f0ab63e1a836c5cb20d70c9418f824ca0d312647cc5067804625ca832c2c91501418e2ee8fa0a0a712ec82950618e8a1d5a82fc90f120610bc40545e788ae12c22f1c5e70bc5417601681dca0b706d42785059813a07540cc505782a21994276464f816202cc00d42d3826e193c16950558c360aa2829c1090c0e1252828c24f0bda0a12827c66f1d054136822801a9f033b8400d825f05491f0e03987c29ebb3d7445642958562041c3048294897312e47c08942a097058c0b28c78a093045c0e35047822e12c2822c0ed01d2071a821c321028a071a802c0bd0b664012820c14505d140fe0a383c109dd3ff602c8ffca07b07d411f500d843616dc8064829929a20a42178938a07716fc05f84209f5b02e47d6503983ae0c3c15f8f92a06f10c44884ff786123fda81ac3110d1140c68188828a06705147cb5031929a10d44934f7183a63dc43618731205f1d5c198502d807e07ca3a7c74f02d540ae08b84aea0530f0c0a784eea04f0eec812c6990d3a13bc811c1b71ded1d3e387874ea0431c04383501f9f9a19da80ec0330141406e0db84eea0331edc3d550178efa1b6a80ac7b70ec9404e0ea8f5aa02301fc10d500f8e021d6c198500d8b2a3bda805c56b06ed3f1632c8fc4a0131b1c3f1500786ce1072802c3670841400e35285ca82d303dc0b45001865e05b4387875c9e6b026479a4fff8282050c00d4ffd820e04c27fdc14703313fe62ee8f989fef05147c64ff58d361a8c3444ff38b4a3fc637d87c69fdf185435a45e38bc61ad27f6c5ad04553e2e0eb8f8a9fd715ec7f4c7b70e393f9e33182e89fcb04dc177816c9fc708147b84fe18aaa0d4a7efc1471f893f760ea809d1eb53f6e3db87c09fb300d41a74fd78e4a1daa7eac66509e13f4e305810d092d3f4601980a29f9f05442774fcd8e221f7a2dac5b50b953bb6776812c9f97051c2774fc98ade0dda7e3c1b7019d3f161dd84ee9f8715347e0cfbb1f7f3d2c2d24fad877e02027c7c3bb083d3dbe1b1841c9edb03dc0b54f3f839a3cc6361832e9e0b01d40544eed8e161bfa766c7030eb9135e22384d697e716b411647e9881a10241dd85108fcf06a43d847e58b6610823f1c5b30b951f861b184ae8fbb2f1423a8bf28fb715047b647d98a9e3c6a3e9c0331e61099e19182668f9f130476646dd80461b723e6cded1f591f2e0138f048f93152479f47798cae1de23d4c06d1dd91e9e18e8f8e8f3f0c5c7b74761805a3c32198c317066108ae18e822a852b0c6c14a422d863a08b2113c31d044d0a4618d829084530c74114432d862e0cb2195c31706550ca618b83288ebf1d843af47518ec21d4239dc7610e7506a63d481a88e1f1ea438747558f521e7a37ec7a90df91c0e3d48702801b1d5400647258eaa1c9237dc7550df51bbe3aa86ee8e871d543a146e18f4e1b823c6c7a70f191be63d386f88e6f1f2c39b47998fa61e623cdc7d30f351e5e3ee87968e9b1f743a647ad8fc61eb2382c7e30e091d163f187448dcb1f2437247b38f921f323d2c7c90f491d4e3e487528e971f243a547898f9e1e223bec7cf0ef91bd63e786f48f0f1f6c3c347198fb21c6209fc7d9027d1b4e3ec86d28f231f643c846978fd21a5a3d8c7e70d2d1ebe3f286968f5b1f8434b452f8f5e14ba3d5c7ad0a5d1c663d5852e8e2f1ecc29747158f6214ba0d4c71903511c4e38b81a88e0f1c540d447058e2606a209fc705027d1b96383813e801b1b9400646e18dc2003236dc6db00191b5e36b800c8da71b4c0064fbd806e0d52169c31905a50b5618c82d489b3146426c44d78a32135a24ac51b0929125e28d84969da710c47694f9586423e527c9c31f1f253e5e1908f969ef3162c7bc4f578bd23d5a7ddc54d1e713c4601a8f109dbf142476f423f864a08fa211c523084513a628f84e8883b148c20e441b8a46106a210c52308410a8e19182a2854f0c8c15342a986460aa2175c32105d50b9619082e485c70c841714edd80ee3b72258c521096112be29084ae895b148425642a186460a82152c323054912a629084a889571484255433d863e0cf2278c51f09e1)) (q (ReplayFast.packedGroup 6 0x2bf45b483e11e4b3c947a850a580e6087a57eca3d169e0e04020803106460c9457e81e1001e1c6c0ff876d21492bf603a8a3d169e0e0402080310402078457e87230dda1da402d8f510186048c1fb80a3146206345ce50a58a6e1564729840f06b94276031808a9de33bc484e897f213e262c54f90a50b1225da852d09f131642842e685d72131428e3db8578a13300c451e8323064a26144c8837f03c21c8c3b4834307ee0fe44ce909912c1428601890a115361c5a850ca3d0ab6261284fc3e1006228f40f087230ed20d0c1bf8984a13b25b4778ca3d1de22c4452b9067872e00c483381e09de328f435986a1071a3bc452885cb074e171c1f689008b5300942ad838d00820f842c383430ec61d943b685a90e31426626d807508be0f4c00b853703fd41ce012838d20cf1c8c3b48f6a9de3156c1c6804100462bae374871b0e461c743b686ed0f6e2abe778805b085e15e2551c05b0af2030c2e1824c953f0c841928a978b2a01fc10f45a98f6e3bc41af85d70baa174c2bc857b0b52414c35f879d0f61203e1148a3d06420c8c192880f0a6214fc29985350aaa07fc01d8015002e087c1348a97153e0dec5518b5517522bac53d8acf0ab6008c2c481e10e361db438c835f0bae124422e8b8495470dec190832304d20c9410f906715aa29145738aaf0ab6008c2c481e10e361db438c835f0b9e2a8a833c321064a087c35981c320ce41cc53a8acd0046162421081e307a21c6c5b48ef5082201b41ed83b4a0e717441bd8321064a087c2ad90990eda1c648398ef1081e161c1e88abea1330dec3da8f28a103008c37450738ab6282a833c321064a087c35981c3169e295c55d85c70046162421086e907a21c7c59c8f2b205f0f6c2d04a9f8452203c19283230a6207fc007834e952f26a44c289a312da25dc4bc85890ab6174438c871b03bd2a367f485789417162438c480f901e08a454f89a3147a26140e186b308420c84191832506aa25b40078011003a00d40ff86e912c214dc38d83d1043e3bd44c58977082201944ddc58b0769247e011802113f120460098354901f08a451e86b303860c8c1928421101e0d54007801103fe14dc1e8480f845228f40e186b30842203c2488a9f0d520c840dc8323064a0d5400780110026007401b803503fe3c5c29b8539043e09a422e8a8d09e22a5c4dd8b3f018e111c40847458e8a40ba407c91f153e08a451e81bf0d520c8435981c303720c8c357832506aa0d3400780110026007401b803503fe108478b85370a720f4410f8269151a203c25884c508be13bc100828304fe1a0430249bb818e1044406480f818e203a48fc229147a247c5c88b45071a156c020835f0eee1c941aa8a69003a1ba248fca9f0d5e08a451e81bf095e049409589bb09820b0c48f49bb8d421abc3248a0b123e3ee44dd4a9f953e08a27f5c5471fd61ba2555c76f0dad2a9e2a88ba89547124422e8ada953f28f419086b303860c8c192842106aa003c0088013003a00dc01a81ff0a6e14e410f83d104d22a341ee8a9794322ce455f898b14ba2b64031804101aa2a2c82e4a8d93da26bc4e789c113aa25844da89bf01aa010403686e915171b843914a3d86460c944ffc56f00a207fa4ddc9bb13fe2e5c3148b9093ff18b43158ba893772bdc57e8627160123ce29b801503fd08a64798aa307e208a44ff8a9f151a2a9c51e906707ae2a7c54688f3154628f455589bb07fe2a5c54590658a9a07847a58efe951723cc551822913fe19bc5454aaba10228f42a688f3154608a44ff8fbb0e3e3cac2d287c9151719d45454a9f91e62a8c1f5906495371c940f148f3947a2a6c5468553006207843918769153e23ca545ca8b04fa2aaa54fca9b151a41cc11489ff07de0f644dd8a97006606347824a9ba0e608a44ff86b3038600dc7dc8fbd155614cc1a7909907ea0f6c4dd8a971ca634f421084db07422a6c2338a9ea13308a44ff9073154f2a9c2e390811f7a14fc51e90938b421f1c39281dea0e728f41eb9073151a0ff42018a971376153484080291f760194845c71b0e461c7c77a86f91e560ed4045842f0b4141ce1eb9065947a154c01881e10e461da4479c8f306852a4e31084ce950f01944b9c7230df2023a166c55b06b108a61148aab12e64204299848715460b34553871f1e5611d454d8a3d0aa2171c2d083d707ea0f6c4dd8a971503136c69e497384522aac2438aa309122a3416687230dda120454f8a3d005a3c3c4dd897315020d341bd83a115260104541c0c700b52a061148aab09122a344b9848715463c3c4dd82cd0e461be41fe8a9712af019479e422984522a7c092897284532a9c4ab863d147a09e4545905d0e361db4391876912e62a1c38f8f2b0e7a09bc54190930452419454d85d704b60bc451e854721022a0454687190ab6169454983d707420d32832d07309952a0651e802d15012a1e51e802d0aaa2a9c5468a81872e3daa4abca87024625ca479c391154d1cee0c88312859b28f401682cd147a151c55342cd83c628f2114c2cd151608a45558279040508a639d8aa3090e08a239dc73b147a2a9c2a38229005a078438d88f31556422c2408957153e2a3401a8403069e0e848408a930ab61c624abc8f31556122411448f3859a2a2c39d88c183220c8418f88358d020c4a39dc9bb154e1acc350831f0e76) (ReplayFast.packedGroup 6 0xbc06a82290592162478986050a6214cc53a855d0e86175c5318a8114ba0f840368f790f521cbc20787690dc20d0c01d804706f60dd452b4a8188022a023a1c25b0e861c5a789c5dd08e6298a5bfc3ed16fe16042c490c496ff152c0178f2f08e60dec5bf8a62906720cc5264b7f899a12641be8a5696731b04467c62f0fae1d7c19848c98d820cc2419c321210e290416480f7106521262cc8a510e76292413b8279108b27e42448a7a8e7726d4422873b06420c7c42489f9090a2dfa424c321063e062c1894845948a08a41458321064629348438a410592219a39dcb39148a08a414582ab06420c8c18f873b149a09fc14088450bfe298c46488cf08d60bbc537818d10912116522827f050217fc422473b9e26298c18890cb04fa1cea865c2ab0506432601990c781ca03fa789c47108d629ec3408a6e96732914114828b05660c8c18f8868919b11c42418a6314de039478948cb86420c7c18948c794822ce4461c5330a761812422c6a90d4206e407285dd08be211453784ef153e2904461827d0d11230e190832304fa293433a82c9119521162ee80e508be0c8435986a10646063426d8a5d04fa0f8452688450a0a18142998b3914ea172c52085c70592231a422c32106460c7c42288cd05de230a39dc2ab13f212242428a7b14de1cec340827ea18b2ce4520473b85560c8418f873b04fd430e24c8376a13314ac12c4599a12216645288a63218629ec13a9098a18716648488a6308e22942860c3d701512dfe39d8a6e96f315745964af39dce07c22cccafd16f22bcc2cc8a31212211cc5bf50b98026006405250ad802a0292852c0130032028a5c2c013003202a25bcc59916592bce2cc8af3165908260f582090e312bce13a909115e6276c23889f295e7038c13a909115e52ce6190832521492bce0198af3006611c42418f1316f12bce5c2846b1e262e8a551c47115e51666114855d154600c459c89790b9a1ba438d87230e3a1c643b487b7045215741c883430b3215e259ccaa321222ce450f8471146e09bc7a0c229169f079c1014b39954612248488473170a09bc579812313212a8e0ef897f0e3a1edc39186ed04521574192831f007e008c1ce8aa295d70e441a14aaf873a2aba51ecf4b0b4126160208f40845342e45a78547215a08a41acc1e10e3a1edc4e7422995d60d644c283ff215a42e45a7854707ae08a451e8b390b8e161c85ac5a115372a6c3e34985a15a42e45a7854703c21c743db8985139f156c2e390b4930b42e48568b4f0a8e08a40f087230df21bb451e8985139e0e7479e80c7000e016a85fc08f09f63bfa85ac3850af1429e2ad838d0082171c588c05b1f2215e2575d0ad214e25fc5a78229147a2c442ad90b90a8e0e340208aeaa14f42b485c8b4f0a8e078485c8b4f0a8e0d641eb8229147a1c8c3b490a7068542b685c8023005200c45a78359045228f44bf8961130a0e141ff800113153d06208835c969f268c85f8b4f165a42b43b5872503ca42e25a7c7411e8242fc1148a3d169e268c85c802306b20f5c1ff8b69082242d4566806d076a3c7485c50bf8a9a42e2856d0b900460d641eb90ac9e8327b44d190bf16d201947a090c0a15b42b41a150c1a17215340f250bfa17227b42a689a300462a7c56681e1217b018c7a04e158df23cf23a0c5890b0e2b3454f8b688b470b243a040018822168c70a8000a0db1acc350906c93ab26fc54f89d4a177156c2bc50b986b20f5c53a8229147a295c85a8a41216f162485950b591e608a2859c5410ab60e142e385791fb61682858ce15076942be0078352955f01042ad8aaea15b08a451e839707022d3a855c02d123e259a854c5dd08b942863378f2ea13f19d48324fd783c63f5c1a15073831602a2837c53b043d419e0318065156a2a7c58b4f258eea1c52778c7650f6e0ac47c34b3f85620acc43448f386420c8c192880f843223cc10b4359901e0d6457ecafd0a8e15145284afd965a154c53a4359901e0d6411447078e8e1c1a56ac3971f0d2aee0c780fe8aef1edc2bb497986420c8c4aac0e304d11f66777812e8b5300c43ec81e286b30d6451e85a916222cb4528855b12fe0e3401181e30e3a1edc2bd862904022bb22d4c359147a25e42e88ad50b52295c8338a3d213e42844c58589153e2aea3ecc71d0f6e41ba2d4cad50ba21f644b6802512aa0dfc2ad83150b52297454f8a410b121c643b18f6a95ab28f457e497986b225e4573909108e22dfa4bcca3d12f22b548488471167d25e64bc90910fb211c453147d980620dfc2ad81e30fb21c8c38e87690f6e0d0c83785790bde2d562cc871886b328f419083231de23c94854897906b2005c13485df16662d544d48a7b004a284e83981e286b325e41908323064a07fc29c826901c60d645998a0d04de2bb4091897e86b30c84191832503fe14e413480e3212228f41ac8b3f08e6284a1acc32106460c940ff853904d2038c00c85590a6e42441ac8a63213311cc4fc435980621ba438d87230e3a41cc3b687690f6e427c1a18579131616641e890990e32103c224835892f328f45698ad5148a00c4374907312f142a651e90a916220e344bf50a9947a429e1bf839713093c965968ba915ce424413a8b7f08e628c2778ca3d1de22cb457ecb4f14ea00c44d1838115fa27b41fc8f2495fb28f45a783810062))) (q (q (ReplayFast.packedGroup 6 0x3cac51b852d148b0fd478c4a379f761c743db871f1e561c6c3c880d7135e315c1e984d108a212441bb89cf189922ee0078011003a112c23a8843146e11d429f8c990a66078438e87b70a6222ec5224a498586133a522c1e10e361db439186ed0e3a1edc5578ceb06ee124438f8f2b0f22035c22884d107a626bc6794a37801e004400e844b08ea210c1fa839d112528c61fa80c70121210e29985311bbe34144218c6a945701941f4808a9087003c7dd871b0f223b9c06b801d0022210c701803f0da6018c0328e2b1d6a0f4c2688a2b044207c4295856508a23ab424883769457004410d48438402048c734444b8a66112c6bf8d1717b231f47dd871b0e461bb437c89571ad20f4c2688c7d0f22173c29888429407133c4ed89bf8d961ad2421c0c71e7a001c005805b08a20e1c24883771ac1112e2258bc517b62ebc7dd871f0e3a3cac3db85c70a7e0fd429385a10be241d2225c5330a7e14c44df844b108634646b58f4707a1210e299853f1406343c1e983d109a2103c2e78531146228ac3df88430f8928c620787b50f76210e3b687910df2254c68683770922210c2284a2b8a7e0fd41ce85c70a4e17c42bf4a1f8a1a051c28a4a198a1a1454503c14709e1280e0f087230df2280c0038f3c9407078439186ed073a2a0a4edc4cf0c221322225c9db08963bd43df89ae88970fa42c3806510920edc207844708960dd4686855b071a0104555835e93b701947a149bf8a7e31b463f84670dd231e438e87b7073a171c549857e935f161c2e3902e930b157401f81f0909301942c3884892a7156c1c6804106b925462ad838d1309233632d8684918f157481648c18ab60e342bd48bb8a5621ee1ce8f2890930fa41da484380163cf2420c6a30d3620d6301868490671874823464d8052008c5db421f81ba096c32681e0840f2704103827d138d081e13d80310aa6078438d872b0e7a081c4ea8ef51dce08a44e1828b043e0964296852b0b9a175c0f989db000e3e8426883e1076d087e114800903e615744f6420784520b24103821e905f17743edc4db1f41087e12b82550a5a002c108420784f60a2c4e1415b8e5e16640ad821f15a6283401680d5040e1f6c38d8afd03c51f6e1148ee70e7a096429581f3007e25fa3a1c5510ba2078c12c864d8e7a1c6a103c9c90b322b4c114828b15da081c3268487164e064419280f7105d081e2cc8ad304520a2c57689c9210e2ad406a872f005a07a413c8b330aa217440f1871b0e7a096c10386d28c9b09e4599421f82b61cbc2cc82290062154c10f89c1135e03543a1864d13851d0e244827913e51b5638287568c9b0a2c0f1871b1dce1cf412c852b03e600fc4b0421f843e193436a848514611b5610f864d14622e7424488c1175119363a186d51456064432646d589061b5451b4743890a1224326819117461b5613c8f408c9b154c01881e30e3e3cac326466d839a4002326c31f06420c4c33385890da9087e8438321063e280c242848915922b3c0c888348417154c01881e082b71cbc0ad8b03138e082c8438ab0841700c42a981e30e3a1edc38f8f2b0e461da41148589212e2c242ae87db072e25f20adc72f0b3206c40dc820b139227044d781930062154c0f0871b0e461c8438f87250ed23cac13f82850c9a1cf406a825b0b9a14b412a872b12a208a4190832502b626fc4ea83e10baa0d0c2d0866708fe278431e86050a66087c4f6805d0ae61b4c0f488ba8c9b03541918325063e0b244df89d50cda175417888410c9a210a336c2c913aa0bcc2ea464d84a613622eac3e10b0e169226cc22906420c940f581e90e2e1b4c2c0805d043d082e3978599041628340168ad312b209fc2a681e30e361c8438f872b0e7a3cac26c815b8ea60aac06a8229062a0b242c4815b04b6095410682110cda19ac2e9828d044a088c03487b10352072432644d9a10e2ad20adc0d504520c541648589041a084412d82f905f609542cf8225044601a42e985d50d86056c14687e6841700c42a9827f050a078c391871f0ed23cac1058a07118e11cc242847f15b62b8c56e85dd0c7a1364419860489b314cc5408ae710922b62105c0310aa6078c38f8f2b0e421d4c38d873d0e561c94466874305921364106820b0a5a1b96005825a89b30b242c484d90422002c12a44d9845207ac147828d044608941648953062a1624108871700d2175426c859f05f20bec36181cd0fcd136616486e505ee1af411481eb051e08941648f791432254c19083150b1219d433582110e2e28ac3d880690bae1d5450f84d909b621ea372c321063e0bd4439464d85921d4c17b81d10d7a0cc43ae875703521eb406d80690c9a1b92466c0310aa6078c38e87b70e421d4c38d873d0e5617b41558229062a035423f88c70592095412d828d051e14b4295820d0422088c03488cd0cda03dc17b81d106621d6c3ae87010fa206a4098862f12ba0e5c2bd48cd81ee0bea463c0310aa6078c38f8f2b0e461da4843847f090a11cc2a98ac115922b142ee863d118e181433390970b02161c5408abe918f154c018853315022b3455f884987c22baa419c6670f53162484b4743a10e280a39dc75f0fad1cbe2cc8a51136a1cec424872f13f2292413d8a7b00662332397ca4d149229140d881b901e60a1441981970e5e11fc534472f8c7a2dfc33388c70a96) (ReplayFast.packedGroup 6 0x6cc0dd819915321c8c7dd4a99a05e1be43b48a9907ae0ff45758ab8953340bc28f8523079e0f3402e8533011e3ef41fc8ab8946b10445d649178a8224741f3c9af08221efc77a884887c70f8c51a83e90b0e245c07c854115b61ac434f83e70cce16943e286f91456172c06389f087cf0f9c07c8541122e28d403283e90a3e14440aa808f0df61f1c4d74a178a3e1c8c38f86f9142d28d648b80f90a8229840f080f9131e1c743db8a3514f3150443d4a3f872e3d4250bcf2b011e1694500c1551fd927c62a08521131e265403285870b8e26bc3df8ef5076e111c4a049178052007c4b84905831e147c800480d872e3bc2000c38500011e062ae85788e2b0dec264444f8aba156c226ca3f0caa296a1f1c0f9143a113c2268a110a8a00ac1f1837f06861d8c3b6841112a625aa36bc51f122e1a04286444d81f22024358869f0a42147c29183dd08220e1436b85cb0a82161c2e38849120a24cc497877b1dea1e041a287b70f7e1c542ba859d0b9a11342f786210cce3e743028d728daf25ac04181c50366148c06380cf1019113e50e80f9142e1b5c29185210caa28044b5803f003e20645118065101215042c3844f0f6a21ea227c6d3089e1c6244ec5c70b3920961cb896a8daf25ac04180f90d62071434f81b30a3e033c2e580c70b8e20921f3c3e7113a28bc50e8a3b0dae120c50848098a42148c2ae855b1402195450b46d7947603e436b847914511b5e36b8a2309a6020c0e281b30a3e27c44b580cf073a20224f8c083038a06cc28f85230742285c4b580cf208d1b5e03285210a3e3e7422d853901a2005c7b0896b142e007c20880410dae1dbc4a9489d87ce020c0e281b30a4622744f88adb14f22a6455483a1019e2a845a189950822031c40d4aa187ce22744f88a7915322aa42368aa0955314842644aa1810607140d983a116b2033c3f689ac95332b6c54c846308f22e2254cca99173520260638808953311b45bb4a7995b62d742368b70946b1484291855d0ab62a6432a8b3c93e322741f389f115b628d42418b88946b22741f3846b13e32b6c59b846d1641269e29085230aba156c54886551629022653c8088924714842918aa10caa2d2248ec5210a462ab432a8b58913b2d9c4f88adb16fa03e4358869f0a42147c1f485cb0b8e248c223891c8f9f1484291855d0ab6101e552865516990f9e04180f9134e28d455483e71656101c1f18acf16fa148428f889d088e226a1f3caa907ce2b2457f854500560e441a187cf0ecd2c3628f84f912412bfe1f38acf0a3e2c84269889c9593020c2034aa9959e2d745b3846b16351f3e3be86f50f9d28d67dc89f18106102a4d3cacf145e287451184d3126b147c45547eb8a8e3ce23e7cf2b00ca161c1db8065217d1ebe3e887ae81f31fac5ca80f9159e2e0c3e7846317411f3e3f58b9501f224d45988555159e2e0c29085230c4627c47918b6d146a00dc1a9837b0f9e055440b8b530caa2aa44d3803f003e031c5188a7996fe016a40bc4930822205a3e7c5210a3e14442ff87ce946b1fac5ca80f9159e2e0c2348a34922f188c0d981bb0a3e3ee456448178a42148c49647eb81f224d45988555159e2e0c0e28521036613241d08a79134e2d4c51a80370fd62e843118fa313e2033c5b687ed818e104440b47eb926a2cc407c8a79146a3ee41eb852109920e845a98aff161a15545678b830d4e1a7c27987eb1d921a245b686750822245a3f5c4f301f2269c57f8b0d159e2e0c0e28521036606ec28f89f10332033c06381650fd6111c3f64aff81f22bfc13e8a3495ff29e45ca8125134d29e607c85210996269c31e812315fd24d653c8553006203e45678b8308d62e8449a81e10e461da41a183d717453d1e2008f44975b011c2b2835c926b14841bd8f4709922e5248bc51f0a4624d448b84d307fe2db207ccfc701f22cc240cc5210a3e116c7ce80170a723d8207ccbad0a42147c40c8a3501f211d4240848701ea2e0c5ca8ba11f3a116c26485351e22004c1d08fa313e22d4c4d38b6d0082019420886db0efa212240ccbad038a14840d98adb170611b42338ba1172a132484583a113e2033c5a989a7018e205c2088f2316d9205e290851f0a46205c22388189f8f3f1c5d64ad98d3e1ab41558ad89f8f12242388fc71469422e353869f0a3e100c286850f03221a1283ac58707ca134c1d85047818e104440c502f8a3e148c03f859507a93c8e1fe8f22a0031a042884fed8cce14427e4c01501413f1e56d8b829e8f0e544d34f4386221a125d1c51f0a1a143c353869f17462cc47918b6d07d227c40c886230d093c8e28f8523079e0f34008853306a92e8e5d183e116d93c66290851f1ead3c4e34482790d0539a615282a704c2380e0fe853c99e702bc7f64bc38d4e1a7c0c78fb90d092e8e28f85231e8a0fe44f84b7f8dea1baa573c5210a3e24f2571cb95073a266a56dc5210a3e2b0256cc6431f3d2b3e2ee8f9c9593064c2874ac181ca116a55fc6210995274e3108f9e937b274c32a89bc956319940a882e8955701447e44a93860e3e5a541c6cb0c91298e80a857894bb06ac7e34a5780ca161c8454a4d8df23c8a51bc66f1e9d22ee365864110871aac2e547dd8b2a0f4a1acc54106b1112e01a8037003a004400785310a7e14cc2aa834b0692112c23a884311761f745e18fbb0e3e)) (q (ReplayFast.packedGroup 6 0x24740f289b8923b150455081e514c1245e2aa8acf06e6147c2918995075e0f8c4b28f0f15422a6c4d0898f0b8e104426989328b5316a448b83730a8a00941d783e3142626e248bc9650f9f0ebc1f145a986e616a41d785450a4214bc56d87cf14cd16a61b983af08d614bc2d4851f006229cc7cf818d0bfe14422d4c46b06fe15142278917123a1c642a285d704ea16a4523491d8a3e1c6c3b181e3068629cc1eb8a9c922f15142c08587157229842d4c9d30b5121ee290851f1f3a116c29a801306a51fb6311908a8893171c2088936875f0ebc56784490a8e0dcc29087ed08fe11cc3e78b768fdb0ebc1f3cacf089200b42a383e706e62c842348b2503c6274c38e87b70a8e113c1c2857a875f112401683e706e6113c290851f0a461fb459b84751642116c7ce80d10032173429d83d516360ebc4c147ed8892151c1b98521091211fc5cd87cf957e16a21d7c5470082078c38d876d0da61c641d7895288930f9c2248a55089b122453f444988922b3c533444987ce0dcc2398469164a0d5c29083a709910f9e22485350aaa3e741f38a7f08ea299a1f3c373089214d47ce8555123a422c79183e708ea2dc448b89f687cf151c4ef83e716b911260798373038a14840d9851f0a461f3c7878f231d961124567845b00260d5454d83d7019e21ec3f689b9089a298243dc0f31d9625c44b2898f135a151c52b876088933c8c358869f089226544b28475135a1b5c1eb85cb13e111260798ecb1e4607140d987ed137229842248a668fdb01041c68547089e049407a81e30e361c7436987b70af618847cf8b6300ca27923e7c7ed10f624743e7846f132a048c4b58af48f9f1fb448e896b0f9d247648e8ba708ea2df248ec48708de2e2243dc5210a3e148c567845b1f3a006429d83d5123a121c53f89ad10f62dc248eca7313422d9c43dc4112102254c3bac7750e451fb63f68acf10f62e9c2408b8e90f7121c23d8b9a8fdb1fb440ec47b08de2dda3f6cb7d08d22e3a3e7cafb02462682230c5cb089b031c20885c71039112606787ec86e70dcc290852308990dce1b983e3137a14bc2a38975089e148428f852315b62624230865508922c541cb846b142e2d32224c3e3137a14bc56d89890a4614842a384610caa24744ba8023089e0cfc55087cf167a134c2c38ae710f6112480c491d923a11b42388b4d21162c52230c52f15b6262454a8461123a119c2388923152229161d08aa888c314bc56d898907c626f40198975089e147c2308a91072e11ac5528a17831a143c1eb8a4488c32a542aa8f0f06a62a941d0846312450dce4ba80230a8e14842918ab3124611844c4847508e611bc48e87cf0caa2a441d08555215e0dca3e7cb15169a1b5c3118f2307ae26f459e81e100ca161c50b446188c2148428f8f57159e116c7ce87cf123a005c29c84870e8612247b08b4d05122c5454a8f1103fe26f4110822f1eca2af2230c0d701aa11844c485e90f9d2ace0928974951b2a340f144618a42147c06880d708c22622542c18b2039269e01681e28f9f14842918a84889f156c2ae85590f9e248c55989a715862a54100844e9587148429183a106e12ace2ad855d158612242398ab312392b0e2ad855d0f9e248c227852f15b625ac4c4847112392ace567898895371ac434f85ca95131d9c504cf2b0b391f3e2ad855d1412247456787cf131211944d34a098ab615742338481151226223e7c55b0aba2b3c4c4846908c60f8c3e786231379113e2ad855d089e248c50483e3137a2a6c4c4846308ca119c3e789a70c46247254ec18d0a1d2a6e5048a8995b614ba542cad70caa2a12504c44f0ab615744918127141126262908523153a19545a149758a42148c4c4865512e9113e2ad844f0a423e7c2648621151200c401189a707422622544c37b0a4a078c38e87b720f128ee34f85210d5a190c2654a098a42148c5788655151126f629085231379113e2908523089d2816039821a936709d4297496b8c7a3e7a412c6ef0eed20261ec8b668a5f03e44fe854707c626cc28f8523140a25ac51d852f143a3d1455083d708022844517839100624282297c96b1476282450280f913fa151c40483e3136614bc7958a9b104a28448458a2f0cde0f9444e4a9b93fa25ac07c8547140a202451d8a090f561edc1ed85c7153615d24b5c9fd07c626cc07c8ab315861ba4011896a9587171c2a3880915192ace4128ab30aaa284255cc51f0a4601d41ea4a058b0e162450e902f14092ace1bd882514222ab601a83529543147c29183ff1e892a6e2978f2b0be21672504c5210a3e173c2e88a231eae2822522cf51202a21ea1c4c38906fe2c92505c5411415290e0978ecd065921fe00c801101fd0f8e43f83e301f240bc52185890a8229143e286f91ed225c254cd0151f0d241601f86dc90ff21fc07c85890a8e29140148547153521fe1f1902f01f21ac4353869f0376281454c8aad120a0ba455985cb0b8e20f443f82f30a4e3d2c7dd4905a05e00a407c8a99155a24145658aa10a8e1ac434f85cb0b8e3d3c28f84fb128d24168178adb120a2b0c5688ac907fa11c455c4ac98a3e143a556c51f07ae0fec2878aca954300a42a3851f0a462a8254cc0290a8e40bc28f852302aa2a640c78acb07f62a860f087230e3e1be4795808f00ba0f542c08a449533055401485470106) (q (ReplayFast.packedGroup 6 0x109c4294ffd8d823ff28a9c0b300a545465f68c51187a45262a691489d53013489a4c479d520e741c28c469d53318c1c38ea8a29f27c47c0514d8ace0dc28a0c5312281452e0288a16a2930f847eb514793e2099a8a2c1c91099450e47d88f5084e23c28a0c5330b8144fe2a58ef0a09b1acc35886ab00a6413425851358d661a94358869d22693aae75583811d4144f6038806f038d44ee01a80a0a273163c10d513780f6071a89acf9b03fd44ce0b980a8a2630974549912f836a0a92896c00f002a02a2895c62918c544a601991278152006407f51238562448a3cfc2b309821e7a892c58f043140462c790108f3b1e743ae47d98fb218c2891c6b90392130407b85f122354486352869d0d093b7e18282651dbd447e2fd85eaa23b114c2f5432d8a7214ec2e041a38392068c196479f81ee074417a85010f3e068e3ad875d0e021c3c0d1511b820e18248704b8385ca2e0c1735119829a086a7e6c5011f99445e26088aea22b0514182825d05cd444e2c78a048347068c0974f438d4a1a747a151118d661ac40bb80fd0c9e071a887c5010e9f0b4c17981370e9d1b6601186d92101205e2dd8816a21b0994173510b8d661ac439380fe94870ab4521510982a20c4a883c4c1097e2262048c5730121441601980fea2071a7435582c30bf2190a880c4ad095204541ba50ff910a0ab44355085967e421287ec5e90a7943ee01e805aa1f305ec05450f784c20a92048c2af012143d677184aea1e7051c22f50f18182071a869c4af21a612a2877c077043543b627881b509613f3633b8fcd02d543ae44a90e9914a109444f50e785ea20ea7cec2c31f3943960a3850709dd438e2848fcaa1c31f6431742d785ae086286fc4450961437612e8f1e892b045c154410d821a125286dc8af056221b286cc2bd0c8520960209071104a016a86bc69d0d560b1432150d5888e1252869c11108bd434612e8a928527041c14950cf893213c2866c4ef09d2052c22e44978c0e125a865c655074d43162ad8fea9f0701047c190baa17f1c9c08c50af885623d2850c2e1038d427630482b10c61425e1b185c0a0434084097509381d6071a777c42b114904c60988eef0c5d422e08b82a695e72bcc38d4fd780623f5a844d0890e3d41e667e83f91d39417e822845ea08f00a4526909c9e2b00a4526808c833f3c541db417185ae0a0a0b7c16f033e05c241ac6a50d3a20d20d1c1a302d540fe201834e9f8f01c47e3502b89822532780c6091e022d3280cc03f1de140562ae89850d1b1a342bc4ffd865a1cec3184c4d989a31ac1bf8c429fdb013c25083769fcb356c4d98d7e9fbf117c2584fc9801e3f227e3c17901413f1644c82b311093e7634e86ab0c02190a7c8c02117c93e1e0c880a69f073e4402d4f61803202827aac1f5054d3d3e31e84ce81231824318408d8122000c0464f2f84da064a778c02500b63d547a84edf828a0b9a745c4011ca51ebe3d78630989708ec2e04c3780e602925e1c1d503252e8e1c88f6a974317445cac0d504b5298e5318342971f03541c44b8380f6086a5bfc54d2125087e2eb821e94af0f6c52b4b6d8a963cba564c6151591081e2cc8206935f15344d74b5380520d62518c01f14612d360e78ffc922f130448b4b498a162f0a4e7c541139d17562a585d4967b15044d74ae78aa62b9a4f8c11313e12c3627f8b0c8c9b00c432645e78c2a179a169c2f305a52cc6283903e962b14147e24aff8a0e3f7a57dc0b50fc92bae28f8ede95cf00c41a14a3f8a8a28fa570c03507fe3c1256bc063041f16241074ad189b60f4a564cee300360dac2574ac3877e02e420e4abf8c3a40aa149c60905252a46548905e957b051c2764ab98d561a942f58fb2952b197454a4ab39f06311c1be8c3c954b06d40d68194952b051c229850709d92a46548842d086e24da548c81b0856209a1eac58d07a9291e283845e942f159c1ba4a138096071a4fbc9f7104e10c440949f7886e10cc49249f183f60a9a4ecc1d50166071a4d9c483091235ea4bac9b313b225d41c28c4093b327644d9c393136527664ba8c36937b0e1c6e349b3873a0e1c745497587220df46254207840e27224a1c523016a071a499c1d1025d24be28d8942922f12dc4a148178b6e14f2408c5df0c091f3e039821c8b531b14320444983ae0cf21f3c1cd1fc90ebe22d853510210e262e88258800300041f383890f9e27921c4c3e7159e11242d4837307ce0e241d780f307c627a4791881713b10ebe1d7852e8b53118c1f38acf08931f3c4ef43e787122b3c1f383730c461122249c5552119112655086b10d3e148429185cb08922df45b385c70822124c49744498d621a7c2e5852308c611245ae43e78712188c5508acf00020dcc28f852316c62e3c5bb84d31536171c2088932871300041b9844f0a3e148c1c483e70a8a0ebc1f1852f15b6245c2d489e514da2ddc57080310bae25d438c8763068626261eb83e11e8a2d8a4bac5810b0e2ae45b145a980020dcc1c485210b52247625b8908922f0ebc4d943e7875e0f9a2d4c37306ae0e8a1f3c001164a0dcc2978adb1642124c1b9838906ae14841d4890883cb062c7d240018b52079452a83730a3e148c1f383e3139a0d640008b1b15723d142c083d721650f9e2d483e683cb0ebc1f189170a820dcc4e787b50f7a1db439289530822) (ReplayFast.packedGroup 6 0x227441290710006008c01087711a1e1df41db489d8dd6008c0108d0c8dd7150402d86eb1e5622725b6d111181a304c5ec8c5516da2fc2888d017212e008c0108d16a12f016c373864b0eda1c741af835b0a4a078c2088dcaa02f39540918d6096db01b41db80d5005a405a099c6b30d62132c77181c70266442c267837b09660f5c33386ab0ace0dac1d08499212e02ac00d8581080a45bc8b084f322220bb4340914511f62db48a791350b8e45548a68ea51f6a356a8aacbd91f6a31aa8a6d13f007e347a5b6c2011eb2171c5b64f598a963d625b6cb6d188236fc4828df096db2db47eb8bf096db00945b651459da2467c3ae870f02da20ea888c27f0d4a1a7434285ed05720804888914511f6171c6198deb1ce200fc89f51459da245fc45751119da220fc8bf888aa20302440658243049616dc1b1841d07fe45f2867c54b004a3d4489f876b008200fc39281e31b053cc630185568917122c4424f1389321322768c1d122891376352869d0d0a20d426e48718d4a1a747894091a322024241bced1121e2494212c425126d122e41b82ef10e9024604881b7035e06f4065848b06223b640c980fb2221122e048824b016a091c8a18091036e02c435282432272433c798848b10a2216c4384f318d4a1a7434482ed1e61122e04881b7016202d435282432272433c1259101222e46042455101a2aa2162867c30705d140de158911a8123091c04882ed0622222c798cf31113e13fc41d4f319076445c0d188ae90ef13044934871a22e122e27988af034620ea048c0910d4a1a7434286890916075406781d50496090c35986b10c460264049817b038e21c477184cb074a013c8ae48718b6e45f2245c6a50d3a1a142fd88350496091c24588172285122e45784c10915216e17788768917092c352869d0d0a090c41a8f3110b6091c048917909ba122c1d683ab06aa003c8ae448b8d3a1a9434484f30d0a20d428788710bda22b426e903710a21aac2568445075a0cfc24550498a9a411a81bd15523020fd46674f3190b61a9434e8685106a17ec0488817048e090c12588af22f22974352869d0d0a132c25981d1106a1a24287887109e617b435588ad1e620cfc1d084b1088a40dc245d181233e1d6c3cc848a9e6312cc265917f0d4a1aac701858d219e0e9a476d037115921c63558ab11e620544549913904de0054476485b8d4a1a7434286890a1e13cc2fd85ed106a02441258243048e020c06691130c462ac440b83ad03a21aac265904910e21d74387885aa09312cc456903723021b0435986b10cda233c099904910d940de8aa885091db44d410148478d661ac422dd04508b5024688388950d4a1a7404886890d06180c2fd8279099e0d341018ab3102e452a048d0eb0122092c12388ed108e4632476c1d5019d211e123824b099e1aac423834d106a0bb48cf903711da0ae415983de91db1d6c3e888ec908f0244123824b09e645e44a185b70d4a1a7435586850aae0bb4734919f0eb61f4481b8847034703dc0d14f438d56159c880914c8123092c12182470d661a94358869d019a02448a08f071e8617b4267910723460c4404c80930d1205ec0e38ee31dc245348ba914303a2469646888cf1221468e8a08f07225a285c8d0c97511293d0e8a08f0701061a9434e86ab1e861a14341912d05da0c1c2798a1712ea450c8cf875d0e1e0f9e42783e711c1024604889438c0613762fd88168123033412582470d4a1a747a186850d060bb418391a1231a441c26785bb0d661aac8cf875b0eba1f4438784f3225a020c04884dd06ee10745708ab311291376785811709ba250a8d0c69d0d4a1a0c7a1850ea33f074443886c1065d0246048885aa0bf1acc358905ea33b35bc2388d58a337154c80c511f8d4a1aac88f51998d860cc28cbc5531fad46561a0892491b70ab446d519381c603fa768ced31da223fa8c8c69d0d560b0c8c2518f8ad214f2857c3931c2d3e5647d90af11dd099618382651f29463647d88f1086223ba8c5d1811075462635986a50d621a741838f9504ca14f47cd8202a30f049469a51858bfe190a8c1c5ff0c894606177887ca2ff21b4467c6c10c120ab4467517d874e0eb484b84caa23339a47cbc1ad037a033c04a809b1dc139a615c8e689c070ae408b908b21ee380a7cacf9522323e5a8bdccfd073a2ef28b5c6b30d621aac771904d038e12b42b380ed0b8245ac00d41a38d820acc0d15179835a06f40674f31857244c2438c1d122f20aac4389131107e3cc44a65037929a40dc493517986621b0c459515b854a06b406748c5a2b60eb2048c6c1108e0f9c46288e1012223a2423c6c1108e213c048885891db1b044368895012222b2425c8ed05e20bd442548ed91da0bbc42e516f8d4a05248b082ea91d712cc8b7485b90b60f9c47550978ace425a8bbc58d0a7945d625f8ab28dab041c36a4047808e07ca7b6c5011ed945ce6fc853ca2e317ec142516fa1ea12e2754c429126d37ce35986b11d5237cc0ff516d81de117a897c25d225e0b9a7fec609055e3ff28b5c0bd1dc645a61b78052a2cf0d9c02951658b122dfa8b1c2610bd543b635286ab21d93cbe0a28f2f05cd458635986b101ce424a46fc4cf07bd213642688df05e623f2148c1070521457e24c83a6a2bb159c1bc515b86c6132a8acc0b50839455e36088faa2ab))))) (q (q (q (ReplayFast.packedGroup 6 0x396672c8e6508e2392a829c6111e130d8c3f081bd0841181e5158f09109112ee08486070d820cc43ad87010f361f44499905308ea18ba24bc1090976125a864c363075540ce12680bf0b7e40ca85bc30b08913b3676691989faf1b247eb50b386c640ea857c5271fe2023284bc3052081422e29b853b08be005c1ba505f8ad61ad2826c46b09063afa819c41f1f1208fa80bc1d3065d312e6258ea4a023177c1344ff3806e0d3a7ebc2c523093f3e2e5824c8003000407c4a8b807e213654581dc9097212c42642f5922623bc17a884e8ad3163c2b44f81831a43227a1c6bf22ad3c7630b90f685270ac41494edf8cbe3b7a782c65921c53bc630e908a8bcf04442f34b318cc22cc2769c30920653af62a68f1c99830fd41ed8cc09d5b159c29e4cd787da0fd41ed8cd69d0f0fb41fa8cbc9c8f0f6c7234e1f831a44a270cc4011e09216e443885b10712afe1b18abe9c131f346f6847f08ca35ca212ced30849381e23a8cd898973afc2398d7e90e3312c4388d18989711c42448d108ad315a46254df78b0e16247044df38a8e0e3402086dc9bc33d946044dcf884e24e26e0cc1f073a398a6dcd18b1115365e2ff84ce9b2b0e5c1c08eac937701b44dd4d918aa224126b7c46908f63af2695c48108f2119c6b74ce5890611ac62f4bfd861a3e4a5facdcf1a2a11d46ee46d5815e1b52559c28723260a02475c6850c461a2246bc8d7179a2f4c2388bda91af235c244847318bd235e6218475187521c62398dd2906b0fb489f46eb9b72342c23a8dc089cb180c27245c18d4a1a74342883509cb17ec7d9432d8b6e34f48ac42659ab60e4c5ec41338266300c1c88c0c82670e7485740ab815630cc1c88c2681570e741c98e7081230cb404886a50d3a02ac34188710c0617ec101856922ee102a055c24b04860cb404881330d56139452e80ab068e0d141fe85c1040215a41d5826500a244d47c080b1010117062e081330dd6445a423c1231a5517060488133065a090c12584e501560d141eb80c306f6199c1d585670dce2fd4132c58f0432099429e40ab874a02ac20444e582661bac88384e50ad2080404885050496090c196813307ae199c06188d707fa45e442386e7156645642e085810b1e36444758d0f1f8201046724ab38d5601445559135095a43dc5fe48d789ca0cb404881330cce3cc446b8ab30dce090c1eb80c30d5610242c690112232364489a803b1a1e3bc46dd48d791ae452a272c1330dd6441c1258243065a024409983d70cce030c27283fd108e1b9c5fa91390b1e08640088307106a0d4a5facd9117ea23ae64988eb1b2d2fd66c18bf49b232ef44758c089b0700fc6874bf59bc6411c65248478cce311c8bd85670dce23ac423858f0432170418384dc91d7411c6c1801f17d9211e6cb8c451c3d13961eb80c3081202ac80889750dce13943268bf519251b9e2a685411bad139627286e71b063022055c56711ae02aa11dc23b22711bae34e86ab0586460a196c0910136025404e813307ae030c35582430496032c066832d1b2a36442b4914f1be644d4885803b002e01441d588eb0dd645d479888470b1a02ac1dd918902a5365634e86ab2305364606180910266025404d82430496032c066832d0405343e2a686dc993f344c0918da2942f104c0554847a2a244fc3cacd570246392a196d11307ae0b0c10088710a0a100c2008f31075a441c3ca8847065a285a423c8710a0a137413588468f2b311c8a890cf1d0e3a743ca90b2942f285c7a1801708bd211e2db916b102e211c88f4c458b0e3f025fecfa122da0f52099d19102652fd65fa802b003e2f925facd831b262f7c6c8838109c92d4e2f4916c91af104c204489d805a2f32412c54d03c51bae1ff8353083a4502373cbb71fae2ec2272d0cf09ca360c6f089051b21139664f890519150f5613f8681050504ce04884cf026645e4121824b099612441bd824707ae199c06186ab09ca0d1c1a283a10962209405880b3016a44e4327845501ca03bc1ea86eb229e44d446b86e68dd7080476586ea904b2974121824b048e02441eb866701861aac06781d5218e20945a9841d08162274196850522da117c8ad8a93002e449489a88d78a82311468790b717fa2fd46038bff0516171c20888d69a1f2ee46028bcf004e360a622cc451a1a41c2622c5411a1e007c6c18c451c0d360e2c480631fe6022a687ccbf188b171c5b6c8fb056625325a9c6a50d3a16347d186830bf6463c101489d8496090c12380c30d561074205832d0a0a117c8b6801722b644d4373c6e7210a308a373d0170082227400f805b0dce1db4371835b082237da44ecc7d02463322412c3d70cce08044388ecb0a0a0ff420e832d08be006489c86eb913a1504375882506b22d4c6ca90b286b30d645d84825977231145f346eb8a8220945b68c451b2a360c01f86ea988b411c7dd8a571c312db66468905194122765b6889d181a2fc48248bc096db371c70e904919d12276020909689cb45f42c684088267090c1258091099e132c12380c3013a025406580cd0136440435986b109963b8c0e3832d2216444c0418491099e0dec1eb86670d4a1aac099904d09620e9c100856920be11542728403229e17042688fcf04d2006c2c0803b16da2274622855b06be34363b687b5139d31166248bcf17ce31140169064913b) (ReplayFast.packedGroup 6 0x3c4c389992186264a49bc5310a6a261c53283bb126d29961b889990932264a49bc99916de264a3d0c39d089611b43b983fd133d1dce1bd834e8697155c299853f091e1e841a585c70ee645847a9893714be2a045328b3b031a11d44fd4b3ba2c22b8452f4a1583222b8249bc34b126e42042e39161069600d429f851d0e361c8c38e876d0f1a1edc16684410afe030c3138ba5167628545b04f538b8e45848028937006a14745388b6500ea4204391878d1ea611028b6c5c70a3a10e48a2878ea2c314741ed895f0872437e3c3877aa00b171c28e83f10cde10e43c3878d0f821eec4eec59d0a5229e249bc5c70a3a0f5c1ff84390f0a1e3c77a872512be420452f47738f42123c2ab85c7069614743b9893707ae100c1ff84390f0a3bd44af847916c924de24785570f421dcc49b86270966401468689dd1221401628e851b125a24bc745c5b31ca71b2c2e549dd891e155c3d0877309660d2c29989dc9a1b1b2c308864093bb14741d583631ca624541ed898c926f1e8425985c70a3a146c4878941219224da3b9c9dd1332171c1a585330a3a1dcc1eb83ff08721e1477a895f13191dce2e380350ee60b344c38a1587420d3a3b9c0350a3a146428d87730ee21b7c3c4843907e20f6c4cf898d069e01d47458a81200a264c00d85cf01a211424eec5c713ba343416649dd9332261c1d0890e8f4b1e343dd857e8eeb005c07f45038eea42021a5c5c7069614fc28187a50a3a10e43c786fb02aa1e2c5a58a3112dd1e961fa878ba1be26da281c50311fe14cc1fa83f107b6279c4eb834f0022112c56889dc8a070d2c0aa851d07ae0d1421c8b0b0f161e9450a85191696140c4f34a158a3229c4281c66f0a050d2e29a851d0a3245844db85c707ea10e43c2878b0eda3bd43d282cd0766296452f834b22da23fc1fe8a7108da19bc2818a6502c211e450a89faa2db0e844b78a6b024a119c4fd90c714c90d2e1a4834b11fd458629a853f1696171c8b080130896258c4ee845d21021c6c38e876d0f6e0b342bf89d10c4e12644f151618b8e147486f834f07ae10e43c787252102258a86fc9630046209438d871d0eda1edc166857f13a2189c1d089e2969714742e383f508722d2c3c747a18f4227bc53b8fbb07ea1474391878d0876031c4d24b4b8e4a3eea585c5190a0e242a3d1ca571f751e862ab853f091e1e841eb840307fe2e7c5b5866f12be3bd43df8efe8f43155c01a8533091e146486f815522c22c2c5cf866f0f46140c02e80750f422dac77a914c961706445a58b0b0ce224a23d1c51d0a3219bc28187a30f0e3d4c21d516187e20f6c5cf8b6b150206348abcb8108ea28ca86fc557006a147428c80a900ba01d45b5858707b60ee43bd878721be10ea70cca0f00663862871c5c7165d43064d580a308ea43023edc48108ce283c3ed8b1ea1bf030c05350c18066283a3bac77505992eae0638980974b01d40524b998a3a0fb45d24b6f893211625abcf8114352d2e28c850912410ece28e851907652cd60c6901c94fb174412b4a3989b62dac1ec8f5116de1d8a1adc35b16a128568348a6a93eb0e744c049ab831a1e6623a8a0e8eef120c2448b4b1f022852247c799091e0fb459a448f891e1e641eb83f51fb227d2247c9ab1756123c51c812517322d5c3bb8a7c8f332eac2478a390f321e3c3928a7d0a82269a838c06f00ea3bda4afc51d0a32257a3ccc7990a3a2e962e38438970f157453c42cd8a3a146c16643b380ca0eca247c48f17552dbe28e85191dea257e2c383b0891f123c5b790c10a3a14642c383b11dea1efc59e448fa1c62cd401b848f07fa3fcc8b68a7d0e3a3eec8b089f4891f43048718b35006e14745d2848f1fe60d541bd85351756171c21c87850eda2d5c5cc895f1f42118c5c34b578a360e844d5907116ad257e5d2851d173224544928463200a0f1c5c380e50035123e5d290e3166a00dc28e851b091e0f0c1e083bb125a3b8c4af8b9908c62e1c2298b0f12060e645d54b0f868a45ca4afd0c121c62cd428e851b1756171c4af837b074210e44d58b570f0a1db4838495f8a3a240c3ccd1571355123e5d290e3166a00dc079895f0a3a146428b81a10d1e146c49e8931077e3b8c8b784b31756171c4a385b30b961a6c36386cf129623e42808675065e215c587875b02ea06043cc81c7091e105486f516f806e2e642318b8701ca3e8429a8ac906a545b61bd90c10a3a1e1c21c85c7175543061ed8b6f07ea27d403a90c1031a0fc45d2515b8f121ee2860d0e3166a00dc86050e394fa26ac8ab83ed21c6030c063915b13e945ae0199160a1c7147457390e3087543de28e90f6a2c3063470c515ba2ae465c1eb83eb014e06345d25157873a2eaa09dc72b00d2084409d86d2a2ab175c12c51518c5a0e7c2bf514d8b0e0eda8a5c01f00b51dde3bb91458e4a4202406c55d0ec62034773902c8b3f19c42a4859ea28317dc2fe8816a27f0c8c30986b49e03130c78047dd80fe1f72888c0512221447e188868aa23318443214ecf9d9e07fa709ce131c2e0e3460151118ade0dd23a8c619095d0b563a882d4a20317942f086b4a1ef2b9c21c90e38f121d9a5f9c5db0bb21ad257cc0fb01fa02da472c94505e22392057c0af17e52bde57c8af7038d433e307860d0a792d360e982ad201e2d32732d00f025d0b0636682c1216d)) (q (ReplayFast.packedGroup 6 0x10cc49f8afb103d0d6e28e851b123624b448484310866250457d882082d3136c1a5834d02d10d461f683f5163e272c23a8a0f0066442a0b4c2cd091e04b65c08471165d01f602a851b1236015428e851b00fa137c096892d1212104c0b48351086225021a8c34b0a2e131c86789be82d30b344ae412d8a6e0f141b8407d80aa146428d8907086210cc49f824b103d0156166834b02d2140c02a807d079a0f4c0088079025a0d44597412d8a320d8c3f289210a1a10844a384350122208a03ec055059a17ba02ac50302d21c2c37f807d07a610041eb848f0a9e0b3428e85190a3604b41c98f5114ba242c3b1882306c21db402a835a825b1464281870b0dfe06d425982cd091e06840d3868f087e1264076845f091204b438187d50f0a13144a48789213a0aac78e88d88f0b1464485837d130d1c2e281834b091e147428c8517035a06bc0d889310e161ddc210849f06c20db424484711442060c3c247898d2a06840d3868f1e051e162888f63099d1dde355841309611c2e281851d0a3224c40d78499084216cc4a3870b1242143c21a81d510451c2e281851d0a3224c40d784990842123c38584c50eee242a385c6a50d3a14644a485f11296142c3428091061a076a37fc5030a3a1464498843f09321bfc0e186b308411bfe281843f16a6127424c816909e612cc166848f0a32145c0d081a7038e01e456884890eee242c26289490be2252c2858a9310ae239c37f812f05560ac478f88d88dff1a5428c81a503421a3c37f87030e161f540b58fb70c620bb447c82ab1f251dde1be8393130d10fe166843f091d140e24782cd0a06136c21f470d86f6133a281c2cd0a0617be1fe8b2e8a07136c166834b091e1094597444180660fd44e544259f7a455a0b4c5910b1a10e426d83c1078a11041fa83ed09e60d2c28e851702d21314481834d084a2564501416989660b34247851d0a2e06940d081a70d1e24e42f8893b15d6214c07b81690e1a1c043e8812f213a0acc46a88f50646187436486b48883147448a443f88e22e0221cc51911550b3624787770f160b34220850308720f5c1ed83f51632272c03a85ef087e2c7a3b8c5190a3624f22f7c49909b62b4429d8458887f1ddc4d584751c3110e62818441059a1e2c24787770a32146c21f89cb0bde2c6421c87850f221dc458f85cf08a226ac23a80d1220a283a3b8c49914c910e63bb85c70a3a27d421c45ef8eee171c4fa9160887f140c24787770b8e14742f78b1912be1dec3c38bab087d17be281848f0eee171c28e85ef08721e3c3c686fb0f7626047b48ab70b2a01fc53c855d1de62a3a2f7c503091e1ddc4fa450388820b343c5848f0a860d2c1d08f0f069a0d4c1eb83fd003a00dc28185ef073a26344b4896f14ae1d822f7c5c722c22d2c52f450392c626dc1ce916c88830b343c5834b08820e8428183d707e20fd478389e68a071104281899f073a1f6a281c2cd0f160e84247834b0a060e748b6848706a600dc4fd4503859a1e2c1d0834b091e121c1a9803712d111062478777165227d424783f10cde171c2a1851d08721e1c3c687c10f763d22166c48f0eee171c28e84410a0617bc5948b1307e20b343b7c7a1087117be2e3850308820d2c28e857508721e143b68a4f130e45b452c457587ae0fc41fa8355006a279a220c4410a070e141ce89868883123c3bb834b08822c4c2818b4b14b111062e39161091e1ddc2a1834b0a3a156c16687710eda1dbc3c487b5087211042ba83d707ea030c2f78503163e2c644e58075218117be2a185031632272c54085810bde1eaa281cf0f0a051e2e24787770f1629c44c987a508da11e45ba4a719646119c58f49938f16264c1ce83991331264e2e3834b091e45844c98b7516c20ff47de8475144d264e2e391610696123c240846714422d6c1fe8fbc8f4b2e342338b7a8f17123c2e385430a3a264c1cc86270f161e9421c47dba2da29c23c5c5c713260e648b0848f0eee0fc41fa878b16322ca44e58a810a761f6a3c5c3f507ae171c4c98399091e150c1a58abb0f160d3255dc3d7069642324c9c48f0eee0d2c591899307e20fd45c68f0f13c5264e4cc839d22da29aa3bbc5c70a860e441f68b9922c211f43c287870eda1d9452784891ed63d4424184710056258c36f899908e23d443bb899309063d4424c899f14cb146428d840109b624623bbc4710eee2d02527c3850599275e1dd892c93a328b42408b8c935f11e42438a26926f0eac1a6450392c6274428189b68f431e243b846df93ae2d945ab8b5a8773147428c806d0b160ee21b0c51d0a32146c49e836312610d2e247855706961b7c1b0877397260e6c4d243618dbe0dec29a83610ee62e04225834e8ee70dec1a78013134a11741c3849916a10d8636f8a770a6a14fc28e851b07ae1dcc1ff83fd13de2e7c014846d0cde2e047dd871b0e461c7c3b686f91e56169429384870a5210dc519808b20d2001c1b08b508ee70f5c5b5895f0f063bd439287bf0ee62e7c3bfc66f1dfd1dce2018fbb13dd1b7e1bd853f070a0e741cc85c70f4224dc225846d0ee60f5c4c685cf0a32146c4af8a650f061dfc33887250dbe114423a800501a220945388a4f157627ea49bc96f126e0f5c4c6895f1dea1efc4d74a658b0e257c775859c926f14c453247a187320e741c2837b0a621e8449b8a65869e) (ReplayFast.packedGroup 6 0x242c22084ab097a12b405a861110460dc44a444418a3201541a0851b127a147449884a906c20b34355869d0c82110225ec51900aa0d0428d893d0a3a24c4254836112160db41b782cd06963bdc25584ad0c2a14f41de8921086210cc4a3824b104512ae28c851b127a1474498836d06c2242c28b81bf094e3d8c28144a9895612a40de86ab08410dbe28c834100aa0d2c247836f1295110628c89491216130c5c9437185623c021b7c5190a3624f42f889490c2212a41b0890b097e2dd42388475164601f4513435b80aa0b345c9838f165d0d0602a834b091e147428c851b127a24c41ad890b08820dbc1b684a30a9e0d040e180b50172208c21b894706e2004c22f85190a2e12f488086cb12910dc628c851b127a145c00d84570a7a1de44a585f11a1a25221a0c54f0a32146c49e844109460d6c48580550696123c1b889210862251c31883411f420d345918481141d18c628c89211216145c2f284bd069a25241a086cb0f150dc628e85191262153c77b835b00aa0b341a58371091d12f628c85170be212f44a5895b0d8e44021b8c37117260ff42f5c47d165d153e28c851b127a1104251835b12160154166869d0a321904281cb93097a2522220c51906b6242c02a84bf168e0e1c4cc435b8a321474498836100aa146c49e834b091e0d6c4908441128e10d441180b508421aac1969179095d11061b0851d0a3224c428d893d0b661f9420d9053037a01e41e989490fc216442f8869b12963ea434283110a1d0d6e28c851d12620d8428d893d15860d6c771834707490d6e3a887e10d56185420d8057877a14f202ac2cd091e147428c851b0966015402b893d12620d6c24c841b22b2107434e85b3104606bc4a38437121613144a485f10a06252c47c830d057e0cf21adc0550a3a146402b89310a3624f4166834b091e0d441b08169970211c423a816886a3106c20e86ab025b06f4258405780aa0b34247805706a20d6c096841b083a1a940db84f086b7015c02a854f0836015402b854f069616cc1ad87850a3611044a0454f86a20dec166848f07422cbc4d2854f090628e45cf44418a3645642f988210a0a10d448d435b80ae0d2c247851b0f0a251440b85f1220624ba1a8c05700aa0d2c28d85eb06a211041ad878512890d6e02b80550bd60d44220834b0c6217cc282878506b518c678983508883146c77b841b036e02d424c8821128a24242198b1512350d462f5805700aa0d2c318870b00ae01542f586310dfe0f741a5848f0d4a106450384f1035611044898505069a0d4447f444180aa1a942788a0700ae17ac31886ff06de0f7422084370e1a14143c4882a8e1b16cc28a809113ed110602a86a509e2052c0a780570b6617ac31886ff06de0f741a5848f129e006c282834d124a46542208799163d18c61ee851b128a242432c850509e2246c0db84311dee16cc4a045eb899201541a580570e16015402b873b0dfe127c0b5834b03421a945038631109e238440b85eb049e03dc88746318696015c02a863109e61cec0b586ff093e1a94503870d0cce1454278836f086e1d3c3c4c14b029e06ac3c4801a8e1b16cc35281a111d21c3442c474f8d4a06843f788030e1b205c2f580f70e191cee1a5805500ae132424c84530dbf205c20d463187ba3c4c2f9c41b083a1a9480d43dd89d213ac352902280af0b341a5848f0a3a146c49683dd127617c449c84c506e2147428d892d091e0f7449d85f11272131448182cd00ae12642f7851d0a3624b424783dd127617c449c84c5059a0d2c1a68353006e141c42980f71465015e279851d0a3624b424783dd127617c449c84c5120617cc02a84b3069618c4283885301ee05ac47180571e1e0d4c01b89b1003a286c3d189fa82d705447ea4057834a06840d382f302d6015c77646318a3a146c496848f07ba24ec2f88939098a0154166834b122a10961a6874e87bb147402a82cd0696123c78286590c62141448a873b09e210940a5851d10a61b7c07b8b19141e0f7407f803313951cee28e848f06960b3402a86310a0a245478288530e761b7c07b8b19141e0f747c089ca8f17256435a46318a3a3c14429865909de06ac28d851d125a12cc07b8371098a24e431882ab05662ff447a478981363d6a3c2c453102d015e1c9805716320f6c4af878314a61dc639288248e9f2dac1ec8b2e8e770154166834b06aa00d44f783dd16d51b7e1f5847107de0f6424486de8e1b093c3a7470b88363bdc24c836d036e1c0e32e84f08dff43b420d465d8cba198429e43cd8b663bda02ac055059a123c5cf83cd09062cba1e6c055059a2e7c1e6834b091e0d54243803714650f3628e851b079a0eec49686ff079a0eec02a82cd0696123c28e8371098a24e237fc3cd07760154166834b091e0dc45cf851d0be2120c23684870dfe24ea318c6950342069c34787d8879b01541668b9f0a320f344a4848f0c62242c2f8848308da121c4a586ff965e2e045198347223e431a318c3cd0e1917be5a8837d165d140e34a81a10d1e0acc318873b233110fe05a8420879b01543b882cd0696123c2628371973e120c2438169965e28cc03ec03706a5015628c851b00aa01f449e851d0a36275a03ec2cd0696123c03e816909b604b421283a6825b0e84096416980aa1dc203ec0550a3a146428d807d02d2246449589070862))) (q (q (ReplayFast.packedGroup 6 0x13cc27e891b07762bfc20d84050816197401a836506a50d0628d88a8834f0d040de80b50696069c28c882312920df41f5890a86fb184426287e0834f130428c834b07e6242c1b180550bda1a5428c81a1034e1a3c20988d90562438407b88cf06fa215a209c83316a60ae478f43f386960d0428c80b510460fae21b87e3128d0f7602a8b8d07d60fcc59189e307071554764434b86960d041c183dd0826106c1e286190386145c02a8bf3016a106429e84a900a9106602a83b10772172c20bc8ff101610d448744138d46128c1b043dd816a070c0de85170d6a0f741b6841506c619741b785cb13ee23fa1eec4b109c6106a1d9c391232d0dc602a85550b8e0dc4597438386960eec20d8363068206dc58a83d70386145c02a8bf30706441c30284cf0aaa0dc4591438386960eec20d83410386145c02a8bf30c221ad4330836d07650d2e1a081bd00aa1aac2dd85b7083212c42ee83b30d560d040de8419096201542ee84af036e0d2c58a86050aaa0e9c267434b8d560d040de8419096201542ee8417016a16cc2db85bb00aa27dc1a5835b882623fa1a5c36f102d0d0602a85ed03421a3c1a584b308a20e0c1a0835b098a0d8c20e87e507760f1449383dd0bba104e254853c87bb20cc46982b1223603dc4288aeb1eb90d6e1a08383069601542128499093e0d6c77b83bb11fe0ec41ee8b2f0b96171c49243dd8a2e0e445c0895d08d61ad426f8b9e86b70d2c26783830d4a0d2c1a084250932104c0b583dd140e16dc228805509ba14141ad85f90a050d6e34781a1034a1a4c02a85ed06b6244c427854f11c117ae46d88fa86b701543008ead06b60e444fa44dda2821452212c055083a10841dd88ff076210921a0c34b09ba13141a044dd8bd60e0c1a584cf06c61074210805509ba1ddc2ee84db102e155424744dd8cb201540da849d09da1a0426e45eb86820d8c3f283d71eb9123e1f8863086830f5c1c1834b00aa0ec41a085ef0c66123c28b83f10bd61ad426f863187da2ca2247c05507ae0ec42d984130772123c48745ef899e0d2a2f5c3ed12b112f628084bc8a9f140417984bda03e3db21d8c55506990e0e1c183b11dee10741b184bc8a07155429e44bd8b6616dc02a85191216251c7568431086e155449088230812101404e8f310a210ec61c1805507620d8c2108817095315541d344518b760db4210442588260ee62f78391070a2c4a1d8c34b0706133c02a851912160ec4210836d0b96251c2188921077a0ece300853c8763180440b4383869601542f686950a3206840d3868f0bba0e0c2fc84ce870712cc262836312921f94419894711b20ac4870862f01ee1f5c42b875f23320df647c82bf216d0d6e02a85dd0bbe14d42e6835b07ae10921adc5190a362dac5748b8101ba11443c9877d12bd0d2e02a85190a360d2c1ad85b70b6616fc1be85cd0bbe177425483630826242c4a38431097e2d845ba8adf01ba11443c9877d07720ecc5638a0513c50df635585b700aa434c1b1841306fa1554756437d8b66146440b836f08820dc4871890c86b70d2c02a85190a2e3bdc210838306c60db41ad844112150d6e2aa805706990d2e1ad8ef708420eec1b1837d06950e0e5f985dd07610d2e210836d1dee0f1402a8517070614f41a583b18bb206fc25643838bba14f21bec0550aaa172c1be8b23165e0e642e3890e86fb0fb41c188fe86b701542d9835b0aaa0ec41dd841306fa0e8c48784ab91fe123e1f690e286b701541ad85dd102d0ec602a855506de0dc458c8b23165e0e642e3916086e30e0c1b8895f16d6297c2e390f687070e441c78b9286e33bd43b1877b0f0e2e645738a7686df01542aa834086b71aac1b884a88697197435a8ef70c2a0dba1a0c3db07da2c62166c69d0d363c220b4c53906da0e0a02ac055059a123c1d88503091e0d2c02a8341095612f40b482cd06b62e4c2408a3286b7153c01b80e506aa0d6c2f9836700361974814435b806e0d6a281c48f059a140c02a82cd1725153e1dd8355006e26bc4e884db0a9e120423a8b748a9f289c2338a20897b12ac0b4805506ca0eaa255c51d06960b3402a84ab097a123c5c989a516d611e45cf8f0f13de031c00f86068a07119c5c044c38296006a25ec4ab0a3a146c496816906820154166834b091e2e4c1d5846706d60da45c0845508a6136c29e83cb003600dc4d789d0895701541d68168876317ac5c9435b8a0e431a0b4c51d02d2240c02a82cd0ee505a61a080550696123c28b868f02d212ac229835b102e0e0c251836d0cba14f41e2841f1dee22fc0db81c3016a13bc35a880b0762243c21a88ff16162c5448985f112221b3447782f5202e1d5c2cb87311fc50ec628b87790d96244c2f889108707205c20d8421078a06f43a8853c86b705a41a084ab08a601541a5835b06fa0d341dd86de86fb0e0c591837d168d0e0e1c1838f16250d6e0b483410956114c1a5836d06de12ac1b681690682114c02a834b0a3a14641ad834d06a60f5c00e853d0b0212f41cd8b61076229aa25ec51d0a3226344b783b19d7a0ec2255c055059a2e4c28d890907360b344d2444188822c8c1c9899888830e6c1c7898086e31a94209905b095905a6166834b02d2123a1b7c3c50a790d860db841509e10d0602a82cd0696147428c868f0a360d0449e89311e1623641b784a906c2) (ReplayFast.packedGroup 6 0x178e29d845e8af714847f745758bc609a22b1c58707b616922a7c54f090e11ec6ec454f9bba12046ea451d836a0b9a28dc65f2219146632d8f728a2f142c88f44e3842e01dc89b42578ba20b2412b44dd8bfe191a26cc2bd0c261922104c54d0411130e5a98832897b074480744ab81ba4552247c54703bd10e63148cea840f081c4da4413a17e071a12cc6a30961094e5a9906305010946232847d19f1082601487a2821f0c8c0879093039b184c15241679ffe064a06cc02903ba1c6c3958ad7044616242a6871f1e561cf47738725208e3ccc0e586bb01b207cc02284390e2d0366295856304b21ec406c81a881af1af435c82b4801312ac528895904520c541918325063e035c569820910be21a400489c902b6421c0798ab505920b3c1118b0304fa062c59988310aa217440e681df02ce1c6c384873d0e0a036412c400994a200a40ee871b1dce09440048209091e08a2128ca510052419c129420981ae2b4c2558a51045209441458aed04122c0c13b8a0d02b600b48338a5104a712f411442098956094c1288a5106420c9418f82c9156a421c10c89c90b02104c2a68fbb00523f0438d872505e2136443140d7895629441148321064a0c7c2cc802901ae2834136827112f209d45768b030b9a14ec59982190aa2077455a871b0e421ecc26184dd0412218a26ec2f1055e17d2261c323063e21a41788b3f0be9035e1918321211e2c7452885990052419c11480d7097b2a2c4bf44ab94a208a41908323064a12ac25e8a0d02b600b4833886103d2077438d86d301aa035c569908f163912f62558321063e21cc15684ab04520c94190886103d212f48338a510052077438d86d302160c7c43980f315da0b0c13d8b2d11022ccc0e886c10c4e399225ec321095608a452886a90d4227242cc8ad305162bb457e897f004609dc581821f163a09ec7c08b33164e1a1c339888289570c841918866891f2de40f944398ba61f9a212c02702be023a20bc54d147a3eea209c3211f12421c58b83e91391101e2c485a487731574145857b0f6a3b9c39e81f3001209621b7cff121050d2e1a58a7286b71bbc3de8a78869703e41ad8b2b1342420438f8f2b06962a8459e8b6686b70d2c1ad851f0a460f5c7a28808869726844f4836f174e15441a58b670052078439186f9205e3da45654371818e411a1a5c36f174e15444f4806506e200a40f0871b0da60d2c1f1436f86de0dc62908523007e0104203436f93d20fd44f4836f16ce40bc5658063159e2df41b8834b01ba0ee4517436f93d201941b8834b06dd0ee613a8ae486e300a436d86f51e750dbe1f189e886b7465c1c989a08697035c06a8ae51e322df21a0c3ff006a028a0d3c54721023fa446041a595e607820a7c14f0985068601b80fe82d31a64801405580aa1474452405580aa069434781a70d3210e41ad8341059a05a42aa842506961b1c36788ef034240941b784f311fe2bfc204884f05ea020c33641a180aa05a41a5835b084a069c1a082cd0d9e23bc3658555087217b40d083bb11fe123c26d8f0b220e46921a5c35b02d2109402a8555034e0d041668439121e0d2c1dd84aa86970d6c0b48425034e0d04166890f06de0dc20b4c35b034e0d04166843906961a740b48413077214f41e28ef7016a27dc20b43b9834e0d2c1dc805488270d6c0d38341059a10e41a5869d0d32015481383bb15fe19f477b8605077206dc05a86cd0826253c48984371055104e1ad81a706820b3425e869900aa17b434981a503421a3c20980f304ea09f47e682e71095104e1ad81a706820b3420984bd909e216421b87ee88270d6c0d38341059a01542f68693034a068434784bd01ee0bd4513839914650ee636586c70c090d6e21c81a70d3a1a6402a863906b60eec20d83610932132a1adc055034e18e4259843906961a7434d85ed0342146c209891b124e137424c841b078a0d6c30286c911e2233c70188d286b7069c34e851b0826246c26e84990872106c1e28055069614c42aa83b906b5137602a81a70d361a7431c812c882701540d3863908720d2c34e869b082619f4302836f09b604b626784cb06c604b2209c48f08260152220cf1f07bb2d4c785434b869601542ee8535034e1a7434d85190a3624f4096836312160f7425681bd1dee110425f89988883146402c844110463b248bc43dd869614640d3869b0d3a01542ee851b127a1374096434b80aa17740d3869d0d321a6c28d836107760d2c2768abd036a138c28b84ad07ba215427f8b7b08d211945168fb91651145e27181a70d321a7402a85dd06c20eec1a584ed036e10841f5848e89c7069c34c869d00aa17741b083bb069613b40da81b708421a6c28d891b09ba12b21f5c3a107610d2e0d380550cfa1a6434e85dd06c20eec34981a10d1e146c271851507d6251429a869d0bda1b3c47b8edf11ca0d2a1b0c41b06c23bda1f5c51b12820fac4a244e3834e01542ee869d0d321a6c096836306c23bdc1e383bb09ba12b47718055076219f428a84e30d961104281c90f1226166c47f44e38bba441c07e8b75164611cc51344dd8c721372096c12d084113761b184ce89530d8c1d3442580aa155422044198bb6177455e43eb8b36246a0a8c15102d63e9c1f544138aaa15d21f9c15107d71994173434b86961f7c3af832e834f069c1a0434b8cee)) (q (ReplayFast.packedGroup 6 0xd0603a834085df16dc177432d865a10fa406c3051e5d202e30b914684cf185c1334809890235ba401c0bd22cd1f8605a8ef68fbf008c54545a38bae168c10f47db835a0cf23a8c1d71ff51d1e36385ca8e03074c8cc462f8d461a6c17f875105cd04be30481070e021d1c3e8812f052618bc07990508fb3126455547d785ce0b8c3eac59314091f3631986390d691f0603a8fd08ef312142398e5a8ec737b43e687630ef11ec627c850112951eb627884eb0cb214523d5c2cd0fc51ea63d48c27071a39c23d4c38106fe30ca3d2ca5d03251e8e0e88ecd12651e8688c84c90c8d1e6636291848f270e5c70e47918d9a1b2c126478f860211223c5c6130c851e2607b8bd68f0f1824157862e8e7f073c81b425984b2132a329cc3f18920dfc63342e585c60b940d5869906791196329847d08ca397a394c1bb0d6912ae3188cda85170a2c255873f0e52011a3c2c3ed1c950f261e48e8f07d2336a3bec0230a3b153485a42a184ba0a8c15086a30a391dee4068a3e8acb152c2d08f2d1ea1011e2b280468ef335e42398eb88eef190c3b9c6a30d091d8e2598e088ebf13244ed84b08ea306ac19e430f83ae0c3c7c9474f84ba0a0239dc1b5035a065a38cc38d1d111c5e2d9841a8e1b09740e6470b848a086a0a0c14101f6065a384c5f10982446a383c4c51a1905c60b882868e0b140442846ff8c721b4237bcd411c9e11cc72e46ef8c02191a372c3f913d91b6e89e90f08d2b0a6c850454f8a9e344a349c3ed07b636da347c0ef1e151a1e355869d0c910bbe05c82ee8cef15342a585411b7d19ce2fb85fd0a79136636684d88cdb1a6c25646658d922332329ce4908ce3942328cd5d08f23562318c25119ea11c467f45ef8436085c2c982e68ba71edc3c0459587da16522d6c3f507da337a2cac3db1d21157e032808a89c3204413f4495816a02c41e8411186d2044425684570a79112e2a2855d14c50f261ec83ef19d90c5616486e504210bbe1e48ef685a30d3c225834c859f142c206428d8ba20ee212bc61d092908961cb8a99147d088e26d8b5283df0d8c21f41ed89c2054a0f5c56f04023c7c0ff41e98b22137c1e941b180fe165410d4157a202117a09fc4e102ee143a09ec76d12a504ee2ee812189b6117a06cc1070e0e0a4a06bc2ef1e7d01a60cb86230325010e0348add21222dcc0218b8b01b2289413a80d681b301a456e909116e6010c2378b8a81af11b45cb404380d22b748488b7301ae2e5c0218b0504e204ea021c0d7172e01a456e909116e6010c00480d9024204ee23a8a24824325e429a80d281b3278406b8b9700d22b748488b7300860024338854908ea289401b897914d214d47de8fa307ae31145af40d780d22b74021800906420c8c31185550bbe27841348a6900263e8c1048b5e80d301a453440d388063ef2034c321064a095c06b8b050452256c0df832103860c540d881b906460c9418f82c910e621844338223044a0a34147828b03d22bdc16189971722220401181d10dd21b0438d83310eb61d743ab870103521eb409780690276055c0698653027d035e0df81c3036206e406b827d04ee2bdc35786a10c8a0c8c18f908481af03644f08a69144a00b41148321064a3eec2a6871b02422b1410c82170b02017406b85ef04f22e5a090ca6901b227844cb90bd1f7503665128a69005a035c13c8b970ec2154438d9087158a010c00480350452121c2c48b8b0322100c054805d0bdd035e0df81c30d4206c40dc83230d5e0c7c57b86492109010e0f58b9700862b74848827516e611cc512404394d2010c395871b0415010e5348043158a152c01881e10e3e3cac06b8083067e056c0f58b970f5209f458282c90cea087c7bc8b8b16e620bc5af40d780862b144f08a69008a2c14031802b07f216240f58b970a96256c11481bf03860c540d881b91e361cac7c28ad7059e0b441128fbb1f821c8c37c808f04f22bdc14580d8808b41fc395871b1f75010e021802b210e2782021c043160a0c941908a9716be0f840f58b970a96011484389e114d201942c38fbb1f821c6c3918ef50df20edc04784d105e6418c10f8b72808b010c582832506422a5c5af8a2501aa421c1f0822913c201940af808f0de21b4c01f8996808707ac5cb855f144a010c4658681090a2e2a021c1eb172e0c941908a9716be08a484389e10abe28940f6895b037e070c18a81b10372055413c8af7051618c414580d500ca00ac1f085870a96023c37886f70df61cf477a87190da61d2c3e38255076e212432885d3008a010c2ea813d0b5a048406b87e683db157c51280d5210e27841148565168a19940f781ed0c6119961928321152e2d7c032802b07c2161c2a5800d0ed61e0c2398343076e21245b9837b09a2103c84582188c630c8c19288b88abf07ac13e8b9683d70c841928a6903d6095e5628a97210e2d7c10489e083d707ac5828a69006212245128483171611c45b9909115ba17442a5822912b60c542c481e10e361c8c38f873d0e321be4795855f04ae0e2453e80db05a23e044f083f9210603642d24257845206fc0e181b103720a2c13b8af683d729a4018847116e6424456e85d10bda152c11486a906421a8419282ed0ce23c34342871b0e3e1cf479585d516be2a7c56285890592095c38c81eb117917be39e85d101aa1c6436981ef0711) (q (ReplayFast.packedGroup 6 0x150c77246db884e229236bc17303891ad635a86d71ae6120c6aa46d788d611b46ae46b5a33a35f2358c07b03891ab630990d88d3f075c0a2830103251a5615c914e879f0f441e7859109d9192630884c50c911916322869502560494683469597c2049c5e24645993e2fb22d1c54d03bd000600088628aeb0004411452f80021f32291c0010db5055e00081568a43000434a44138002104a271c00109c5147e0008574821f0004087445b8002116a25cc001227911860009100889f00045f9444d80023b3a223c001227d0f8e00089d887b3000450143b58002410a1d9c0010f850e96000904486e700043e9434b80023e6a112c0010e4d071e00086b4838b00040e341c181ee130481b400b8002218c1ba40058016001404541bb8a520ed20d9d07b0fd503e67dd802920f5000600080f9038a0dcc4b281b30fb6260a0d9c001038a111c46e834a81f30dec554837b00020704155869f0a421ab425c899a8003070407c800115b103e60e28447069603e41eb81b315c6465c59287ed07fa0f620d9c6ad03820aac34f80010e2903e635681c105561a7c0008645088e0d2c290851f122e14342878b9b0b46111c1a58adb16922ddc2388b24800307140e08225036606ec079800107660f8c1d283ed139900061eb81c5038208940d981bb01f200043bd43a580020f8c4e641bb888e0d2c01180371e46188c2aa835306f60f6407c844f119906ce11281c5088e0d2c0dd81b30c461b5c1fe83a507b32d8c10489e4874b07147cf80f90a5e1884227885e837714841bd84c915c506ce223834b038207140d981bb0a3e0e948cb83d70a1a143c340819307b2048c40e43a58382048c5084225825607020e2c9710382048c4fe80f912e207042278447069603cc1f189b90fda0ecc52a83d7044a00043148a7e8383111c1a586b1038a1a7c0d98523074a0dcc3b289711372070452a8a451e4603e452d8a61019e11820e0c3730eca26e41d281c10f6218f422683e28f633e7c1d247658f62008c1d280f9089e3e7c3b28aa88f630dcc223834b12ca1ec44c188dd9e4608244c747b191ba0dcc3d848dd891211cc4d68acf132923364e98fea8ecb0dec3108fea8767111c1a5851f15390dce1ec844706961fb41d9898f163629841c9855301f2113c1b99081232e1b7438e843521450f66223834b0a3e148c7a343b3888e0d2c3f680f9076625c452a802507260f642a283430eca1edc4b8844f14f10ece3bd83d907651dee22789830d4f420438e87b714f10e96353877b074a2c944cd8a6d0046111c1a5851f0a46233446e89e5018e08245b183fd079e017483e48dd8ef60e9459284470fda0d2a466c44706960fd43f689e4874b2b8c4cd8a6d067e154c1d28357124624148cb80c7119a279246cc71d0f6e42ea3bdca6d13362b8c3bd80f8919b147c29189888ef7148c22783732102151c36e871d01861edc2bc85c315211a9e0e082c30ef512e632484b8838306cc0e088d912f6292c0e281bb0d4e2bdc46e8aef119a28ea46ec447069629143f680f915e227140638df291b3292c4bd81c5038214840d981bb11b22bdc26586210046111c1a580f907c6113c4e28feb0fda0e5c57748d98d3e148435684b30c92245a2d1c12b0b45233656788cd08e62652466c12308e62bd243dc5cf1415207650883e11439206602e821a8fb70fe48cb47b187c6259238ac6450ef5168e0e281c1036606ec38a42c98592168a3bdc521122d1c5657b899b024628a2353c125024e25ea223c8190d4e111c231846f159e1f6c28f80f907c62a6c46689e507fe238c2e389468d4f111c235846f0d4e1ec434f84f30d12206413e8a10888f1a9c3d8869f09e61a2440c8acf088e2c842428714800303e43bd8000888f206456787b1088e1a9c34f84f30d121c5613e8a22888f20642aa84470e2a2b3c3ed881d132a21ec4ef83ff006a2d741a9841107422d0a43dc1c50366020c0b080c7019e1fba40cc7b109e61a9c34f86828f63111c28f87b1103213dc42e48198a3e1ec442b47158e2a13e428f852312611c562918852888f111c40c8acf0e2a2074514846314451c562238819159e148407c852f089e3e7c310887b0e2a217a43dc46f14cd217e0168fea903313cc0dd81b3088e06543ed85210a3e14bc243846f090a2e2459b8459103221ec1ff85cd16b20dec5b889ad008203e42c384110a82113c42f48cd800225ac5a7444795b603cc46682ed03821484356851f06220c2c13b8271054a111c27b893d11f2236435e81d1096e04245214447888e23f446e82ad15e9233646684f303761f6c82c89350a4613dc49d882b085e2a6c4a744478a42147c4a284471295233627986a70d3e1a223edc7db119a2382471cb6309a62dda470c3f10a3e232e4658920919b13cc353869f2069232e27b892886e700fc02083729183003c85647db8a3e2c3442884f510ad182e1a7834d001e14c41ba410d8c16043215bc2b70c5e44bc15286990fb522fe36687db039922f630085f90a7922e60c285a6910709a41398ab091030ddc4ba487386660932433c4b71151218e0278a1290c302f400d485f9e4a0d7242ac6590d0920c60389132905f1aac34e86428aff0254067457d8afe14942be48238ace417a410c9bd17e1207e30884c515051ca60dc87288e1b132c1d541eb80a207aa2dbc2bb0e19) (ReplayFast.packedGroup 6 0x13b251dc18502f207124d9c30500d20a1235ac4c30995039e0738a4489cf28ec35a848714990486568853b0241055e273815691e71b1432146739fca26cc47945918ce614422c6c58d0b2129c61fe8ee894db205c21f4a6b8b26163c31a4a6987ea0f6c6774a67a0760f424f2c9e503612786355869d13c12456018891493673f944d984851d8d299667d815f1ae90b86170906f04d1298e78f82231065298633a8165215d297e54b89e5a0763bf24cfc287133e0a0a492c02b13c92456014802d18e9204e4098915085e2492320c6a30d32190252dc7dd07e62a5a52cc6711e99295654b840894a7205c21049c58d4a1082479cea5090e3a8235cc1ad03250dce4798372838307240e045658d72159225dc3f9097512d60e884b492ff0e344e249598902256211cc23912fd1e1e2a684068d831b043c348838bbe220a2bfc0b10afd294630e8e02917f00d481f42bd857a22fa384c4db07fa14cc1e980190a6a117a1a5c1e7069515961588708897716242b240d98636036225ac4b50975068e26081a28a430c8c290485d89fa21724d0c0c103890ed683b81b1076a061c202465188ee268223fca5108fe1942528ce9b1d3e121c6ab4a4b87e2292a4d0c47d1341293e77082a4949b11bc4b98e9894970fb47264a4581d60712515ca2b1fe23cda42ac68b10aa143a521cee3095928f67d98998903b0fa440e4a3b9f5625c474a86b482af0e940ab4a39915e0acc445457b8af6071a512ca25111528d6019907294670a0c1838268945f097c00d4a2d8126026400d49fd93fa222a514c4bf1129289e77188e08d131a943444a25a1ce22c2511c2f110f9288607d80fd003522de36086bd116d28760ea809d019d286e617839d1cfd0cae360832a94270fb41fa8ccc94230d141d34a0f9f2e0a9a0d9c029036528362d785b1117a20ba1a5c2290695280e0bc88e089bf137c28649fd916222bc3cf883a89ef13dc45545438a8623a21b4c36906d625224fdc14f09d527d671d8c151b3a37cc7214207840e056a4f7c09d14ba260a490c22501fd0bae49084f910a10b6e18982db05d5113e227860493d324b426549e789960eb24f2c02f18d9186630c857092df18644b749e38ce61a124f0c64104f21a1a475c6c70b961a94475498f8316263a463c6a10d66172a346c55d0d1a231a4efc54711d1275e4eb839d0726393a4eccee3006a24b2421c69b1085275e60b83911845274e6c18de693a314dc1bc49cd86260bae12e82ea93970f6c67849c58a8e27124e4c225220927160118f82931f09c44c749ad87ea26b24dfc5310a7218124dcc39d17cd26de1c2838717e126c61c9919a906b0e4c41a49af8b1601b420890b1146920d601f8834935b10444d5c84921be10f24b5c12702562f1a3a4c95305490a560838749052925764b5895c934b121c61f49998b2e14f22f3c9990625044656481110bcd197e175865f0cc5268623f8d7c906300cc418499f84ba0c4a4cdc61d0d291a3e3478f1e928343744ff44e39282138a4ccc26b05d515b62b686430c2607fa4cbc0931e690b7e2c982de932b1b3432449938b4e01cc182821685bf0b7c10c498f85d60c4a4c6c3bf1ded262624f84ca8fa71f4c20a81c491f30b1447c498799fa18a467f46ad8d9a1ab24c1c1d5032919fe33d867e92ff23cc0d7897e9303433422c497fa1de14dc22642db8d460b6c152497b874e0eb4262915c92f3184c15d879892e7121435a49718d6a12247d5457b8af6186429e496f86d215c2331c6630a7925ae7bf8baf024e2ef24b4c65d22392596239848919f111862308963874a11724afcc7518fe11c463b467f8cfe071a4aecf7f1765256e66286271991256624484871d3511fe23f848108f63a8a1c0c57506e90dfe1bf8d5b17b20e046b0437f92b20e5c1bf8bce92b32f341c68d5292a7186c30b853c929319744a3c14f09dd18ee24f86548b2316440e346358c6a18ec0e349459b76344c2428dd492830b740e246378c6e18fc0e349199232244609589108fa7013c3e9492f925e2504742862b1cfd2506314862d1d0124fe3148e728f27384c49f8793180924fe1bf8381181924f650487b8927324f449c8c32927b24e41c38e7492730e141ce8c2891f3433c32147a98f5223e473549359dee44444ba493181f6193a497ce451c86189c71f428d8c52150c146492d874e12841d6492b9a52048c702490992121a8c3cc492380e61f5c10b491b80e20282473c8e719a524665e58127185d24460918d4c921f30548c38e3e908f211c604490d80e243e2485c1e704520714770844c921317fc3628684920f06dc0d7819692071a8c34c864291ff23fc5f2839d1b7d23fe1c8839317e123f60c3817b03890dce039837320390ece1c68f8286e701cc1b9817f009a0eca47cce75072e30a247bcdab082236a2477c54514c523a601f855d1621239e3148cd491cb12e405248e381c6006a470c0cd019607123f9c54d0a82325a157c7f50fe60abc3fe442d885a1fea46ec0e7023123364b981dc885b225421688a490c70b640a9455f80522934014855e90bf025400d47298b0e105a0cfc587033d139e2738728904719d4293481d80ca03e23f6c14d0292006a3e9c4a720151f361f1912c8f87193c06747b195622d4a15bc25d05fe0ada3bdc0b7047d1d9611781b08e4f013402481c48e2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454a059c0b3016a274424a4bf38996457c267467b893a258a30fc67b0cfe18dc4c445e1894615ac2f0861e8c9f193c58b44eb89d6227a5f3c24b0a052f3e2e38dd6978f375c6c485c70a85293611489a9120a29ea318c6311499207640e8dd6975f095c82a8378903b20747584bad8aae2bd25d3c5c7174e15346ef4b798a9a2de24a6cdcf12992eae2878870974f341471590471bbd115622a87ac8987130c78f4b9f80a2080a5cdce3d1c8a11c471c4b9980a2006a5cbc24316752e4e458850110752e468818f9d102d2c062aa807c95472a8c5804b8d9c9a1de469f4b8b915a15cc4574b898af612c25c0c24b1eb620da5bec15f1ad12dee5bd8cdf07ee34025bdc3fb07f23a825bcc5410a92377a46ace251cfa38cc6ea8eb7059316241644661985e36bc50d89d289d3415c7c4821d0cc213a2215c42b11a92dde1ed89ba8db7227c36d88ac96eb0714073807a900b39e46d9881d19a50aa60e881cf100903c60de80f110c10a66770829905512b5e3428ad715e923ee41d88b105e621f2448c5b112dd15662ac837890d3029c0c388e4904f0d8c36f4565900a209c47d44fd90d2223c2b28890825f04bc3ad44eb89fa22c21e7c3cf09d5030603780c096c7003c00b8b6296e7465c6ac4b7188de39225b7c34b03fd29a61d0841c90b326fc84a870290af216442b44e189c20a1a4b9c6a509dd252e1b28a528f9b00dc55944f589ea13f44a546518f9a2302170c4b30ca101ee03d82e092e30fc4534466592e213cc4b944b5856612d205ec0bd200d16ee1808f8a86db16ec1b6458f8606199211cc1b7047108f62c7823c825f0ac409741118a6a044249ac37b126923e636688f893c71b144f14971867e25c23e9c6af0fa525ce19f897296d722c445584fb10752d9e2df8b6596c62632375cd1f0dd6241446b4b6386ce2c9a5b0c8ad16bf1fec21788a496bb094c2584b5b96a205940b18c70919b00a446648e791ce32ea5accfff033108fe0fc823e96af3d540de903c85bf080416f824c895312a42654b519a6a39040b08cba969f3b5c7284b4b9e3e132a41cc8871072216c0d188a0927f24fc7384b49a172029c7fb8268968b2d1444f4b4783ea093211ec23d21dd2d163fd84351159200e0fa8ef08af71a6c2bd411383f6044c401457192a614f440b81fd06ca15c23f7c7ef1eed2d0e6128c1708e230725a0c1ff04052cfe4a98e6896770e9c4ff8202966f31e467f847519e9050e50d8399073630ca040c14301012cce77b841d0b760dda051c90701452cbe4308b2d902e3bda595cdaf1d02379c6c88c2e965335d476184751d6d2686888841f1341055e24e849b02ad2c9e4308420826318240838130964b053c3814b2390fe431c521498d803621844c64af380f62bca590d09b03bd0cd619a86d091eb23d41c8839318d501de03b804b8096030258fc0fd1dc62c5a58ec16102ca35420b3c1d702cd2c6e13683f2831306241d34a81804a00bc5e249a195563c2c4ff42998e4e0a644d0481b89321952409c81b1025064e0db81af0325138e1c784e2929f36cc6d786271b6923d6621839d1d49209e21788f490372a0440d8427104d20ae4158435129d218605c88609633039c28f461982be345a1b6c36d0c310e3e1cd838f0732310258bc18302ee071258ac39107263152453c0c712d922260af8d008f3b031c64444978f3a125a42cd04d1d2e11b475248579d8e3a842388eba90a736c48cb8e6e8fdf339461d846d18850bae17584f509fe215a351c8590fde10bc429457b8d461aac357857a8f631ec48474879914e222417888789627079c114818702f61c9c5864b11814e03f40bf88e4961b061c0bd852295bb2b742d04b0b87ee0fec5db4b0598963ed46b884711ab52c0e6268d951d1a0e3475249658d8e05a4342495f92be25947038ce095f71b1c2e085ca8c5b18ac3168d048e0b1c144944a9596622a5429e4af7878a143a57ace610d092bce00081c500ee006a578c24514091ac603b86b0886710cc3fd4aef8a4e2bb67a585a29413282438f4aeb80263d82451c8871072228c3cf88a092ef14744bb4ae9905e394a572c17d0a292b7e44582ad10d9045608a8ade8a3b162428e4ae387f230fa56fc0bd22d12b7679683428ffb1fd415987fc95b709140d84ad991e20acc4934ad78d4615c2544c54b15123daa519ca33050d11962328e5892ab0a044aa8286946f153451b4ad38b121df2567d08903c11e163c28ace95a30fb47234acf9c96465c6d14acb9c72465c6ce4ac9a2563192563c55521292b162c4841682af055c0e2485f8136217a407c5c70af91dd60c580a685bf16fc16f44e389c6318c1c88c3c89c70e741c98e9c85bf02fc11f40e1801e1dd206fd10510fe038406f88e120390a7e19c833705be203c8928edd038e0a7c2714abb81ce09a255bc07301512ad61b48fa095530d1c04d8038954301d4202495b92b6332a54fc363122d2a760398a9b846644e254cc8170fc12a463378c20951f1b342244a8d83b21b3419e4a8ba3320cc47a1894c8ca3194423f487187da21c2540c4351d5121c61f883f519b91bae43886ea94ff151c2ae8a8c9277253c415842f127529f641d813710f929de6e685d71b3529ce3b68bac949b119c66c405786ca015a35cc1b50d71062620f865482fb06240be81c4948b053c27844ed8cba) (ReplayFast.packedGroup 6 0x57c41d4a15849a0ccc10149e7a28a1ef221ed15b087926c61f780c71361236600381a4871b151c840838d11b12746100828285770aec0e64999818e3022396c55d130a3b9c3da8a788deb152c1f6839315b915de7dd84170e3a14a42bb42f387fe3c1a031c0630e5a1bd47958f85011e0bcc203492b8a8215e47ed8f32888312cc2208916924b341c6cf84731b41237e730899891b73b844aa48d183a20cc23b9c69b0ee522361f68a8890df441c46f483f922e132c1ef483d8a9a2b3a0fbc1f7049920e61268831846a080a40ec67b038920164818682895700a45438f3884a3094425547d39256300a3b1c29d03fd06660ca8277033118460cd86111075135e2e3839115b9122e1ce9014827304e426b42f589163e3417a46d58b120842344cce10ce23332318c9151249187e0e888f08bd7092c2f545518aa22c82215c24b1f2a092c15688db08562342281c69d0d111286250804e85c709dc58d40f1836e03c2128c2510c623382097cb9909422bca06bc2c301ad046604e80de81af091c08c86d522f229743b186d5025e046413b8a5d04da0ae4121887f0a0617bc17189fd01221a2c06b80b51dee10fc1b183fd13cd140e09786d5023209dc10084cf0a06187c345476384ee193a36ac12f013a037c08c45038186441c5128804825f140c08c827722f22974327812e8cdb092c375412f8a06297408c8277057e09b415c82ab10fe19b427986d50a2a448441f8a931072335c0f486851da2133c35b812e8dab19b413b8ff30a2a448441e883e8cdb0afc13b868b13f9193e0ea819901f603f43274503823219b401988310196033447082250daa024c516818d1dc6000434584cb122e0eac28146d5a2520462336c27702311846308904b14c918466a68ccf02c239f2097c24b0db607bc48b812e8bc312cc88b861110cd14262e38d508877248c0a2907686cb100c34541b380e6403208cc2b9023209ac21d81b30f4a1a2c1b287a50d1614245a987630a122d4c04e81d51fb23c3c1d588410fa50d960498099058605ec51384ca836710ec08c86d522f209ac161868b06ca20fc1eb850516a6187c1bd83ad068a0ff40d9866d122d06ce1008ecb018620742f081b3166d187e1eb82010586030c883886f07fa187a437d1070496030c40e8b8b112920fe1218201057e0b0c15c82ab222e20fa336cdf90cda2bd241fced114ba024412580c3100a30143f0812f03623d0c7c6883e8dd7129c44a436584d61a2c100917901220b0c06183650a0a133c2658b5306f621bc7ac86ea90df0e841a284b10d362b5a1b2c4b304d6024415f82c305720aac7688a49107a0e9c6028365175a1adc097483d874210fc60246d58876046413582c3107a026c04a868b0a0a100c5a98763099e132c1d3892d0da920f621d886f0122223441e83ac919f1f84602488d887621bc048888d1167138c44a488d84962b843f08836825f21b4125888b115e04bc545486f8876024416184cf099607bc602443b823209ac4e8843b0cc302743d2443b823209ac15f82c3087608045128660900b286c59546618186445c33046d586d6006c07588e0887721bc52482430402274408c826b057e0b0c15c82ab144a0dec25983d701861b5421d85c703622012437ca490402274408c82c30196033404a809b01ce006c265849586d6125221dcba70b8e152421d47a583aa1e923e9c0cb0132024c47e80e71486013a253c4a7113d1b56125886f116510ee6f58c33120a36ca08cc2bf05860ae41428243040204643e98311060e024436a888d119e445c1bd8ecb06220c1c1eb80c30bc2035c0ee840f0e461e3421d48cf850a0c4417691071da2092c44a8b8b10da22bc7fe888a911b233c44683ac919f0f5c0619107111a187e7ac84e30c3d22361ff87e101ad1b563e98243057e0b0c15c84cf099602440f78285060e0c4406bced104960154456887d10da219441d888b114a29f418c86d501ad1f4e15f82c30572159e88b85668c3f187c8cb8def120a30f230fcdbb1b1240645f645e19bb22f1c5f641b38366001c03286d918a1159e445886d115e22c40e885f1119d0f9e38e87b71e5107b62b38a1682330a1416182b907ce046430f84e3075a2f9c1888307012219fc0f691070bc107b627183ad17ce19fc0668b85111a10fc83887e103da1f4a446c3ad17f9187e08c83e7050a2234048867f13b6187c1d3488d911a0f9a08cc3e7050a0b0c15c8a9f13a20c44048867f0232178412591070db6432448b45e184961b6c44f843f0bc20fd459b44a7886222b208cc24b019628548968b85128a3bdc08c84a7075620da281c24b188e140a54fc3e7049629241d08c3b1119251601a890d11c12236142824b0a2a064480986da90df092c446886f116a18240e885f116710f9e1618c4513a20f9c4a28c49075925161428311012220f462583a1128a092c54f86da98970fc444f483d8496032c5708ef70db50f9e1f389d1050a0c44161824b1492441c4a28895113e10c441e494599f60fd444f43e7850a274418882bf1da20c1c17682c30556092c0418fd91492138c883918d109e0ca43ae870f07ce11fc4a284ff232d31265f984e6809f013c08c4c458496274461dc091087e1b6a604c5c711d1301612586da97fb092c41b49d184963d7240ec81d19f920f627f883c8c2318442d444959dc6)) (q (ReplayFast.packedGroup 6 0x1516372800906420c942a285810b12086452083910fb5151600483f900561b9426bc54509ad1b960048321064a2c243a0854b14ea00c40f0871f1e561b947b38ba9040e227c041806314aa2b32372c0090dca0fe43d747e7936229d2103c2070f5f010c0ad434b8cf219f41a5460990c2107208fc31b0c121eba08dc11f02361f9a26dc4db0fb922262e380c7145521e624c84cc90d33cac3db89dc90573a0c3388ec6901320240b1816119a520264448e828f3325a4404848708de3ae2384c47f12b20b842428ec28a870e742a146b3921a2384434426584ca0e7452643f38fba0fcc7c445958e561cf42ca45e187263d422cac5d1062908b62d5822c86cf0b0c32342c988063e1a145c3f501bb325c21383d707e2340406e8cf702431c241aa80110026048206ec0dd18fa109c1eb828b1a0a0b242348cfc85932f04222802d0a9a0fac0918cc904f2334c1378cb9174e0b241638a5f19610a2e06e847518f903761f88d01084e0f5c01b8fb91fe63ef468285310a661c2467b8367197203742f0818f0b2a33a413b8bc11992008c3a1828b051232a443f80e114ce07fa2cac3f11a020f5c2138ff31f7234147de87090b2a33da2f0ccb919a60b246588a5b1dfa40ec2cac3a108ce33f2164c54d05910d9e21383d701c6167c2ca807f00360d9c4f2459587ae109c1f88d010a6609c4136859f01c616548c9853513da2c5c359850d0bc244844208799025a33f2359cab1078e236a2cfc6db04962e2a2cac07910c20f42213c3db07ae16544e58fd907ae16544e583f11d661acc3118eb50a9228045a78d69119e055473c8671006a372c01681e10e421c7c3a98f2b05fa0bec19382c709023ac41d084271056170c2cf8c370b12388233dc1870cf623f2213c24b22b221e421388b4969f063428a4a0193960fc47598191119f272c1f88eb30d660f5c28a46b38d660f5c04888ce8d670f6c2ca83f11d66188c1eb86b31f0e4482359c03507ae1d1c35949cb87ea272a088c53b0221067e2a6819e89f3010c500413989f204e2588c0431621298630b91628c630fec530451986061462075c33f0c6101ee075807a8daf00cc050817f00861b5a56ec54b15b9265e0ea8996936705144d9429585620a52215c5390855037e02180de964b321c8cb8cbc941b0eec3f043c18a7a0f0451e49b98c261a524dbc2c31419208641089b713712b5656a8e55070e308a56ac385073a3062551c46d17a529ce5fa8a731a3211bc6e94a7388da121c6884a6596b62d44663815f1a7d1bbe77788ac86a71bbc1a94a4d97b20e445e64a2d8b8e1df24c8c0c719f921262c383db1092181c77a84371e4d25f61cd8399184525a64048b288d5f3dec343859689f7346427d8d5d1afe2f6c357896914ca3daa4b4c4fb1aba00945ed46a180460784482871b085e29ca27dc6a117b5067e1f480651f76067c2c383e9095613ec7e14835873a1aa2350c6a10b8e35fa359c0a520e2204a0b8c17120ed1a866bf86b30d420e7444b46a19afe20d46b183a11af2346484086a10a8e1c743db91510402350a41acd7f071a346239fc3e914551b667f88f328d671acc6bf8bdb1a3235741cb82450db234c40d891491ad51b663598bdb1aba00942e185890de91ace36c8c7f0d6634c42e18245036235ac1f48587082e346236ccd1904961acc6988035186e0ffc6b5858707ae2f6c36ac5c30ef91ace2c48bdb0496170c3598d191afe1df41c683d707b60fd46b18d6b18fe014403a80352172006a359cbdb1a321a846bf46af872235fa354c5470b8e0fd477d84168d4f1cac36a41f380461ba438e87b70aba2b54260855d007e008c374871b1dce07cc38e87b70e461bb42a3839715aa016c3c086bf0e7d174e1ce8547004600fc36c85d30dd11a86691855d0d4d174e38e84350ba51a0e063839b0db9154e06390188a87031c2a144af9d8e34140b08d7e88e3004403a8b24885718544b44323836e06bc0ca431f833620ea0ddcef50eda010420881bb06b90a8e2ee867a83873b8c5c441bf8caa0a8a0dcc1b9169e399a0dcc1b91cb611c472641b99dae11b47244053831a1a2a021c1b9031a010c13b8bad00a63d64041872f00123e0410587230ed241b489480310d660c8c18f83d708020d0c3f08aa306f610aa021c08300a61cbc5d688c7037206340df800908fa010c238859904520a048358a4901863e04894837b13220f5c8cd41bf8012020c397855320d6030c47a8a4c8373231c8358bad0d521a843418053001206e484386a9063e263c06181bf144a02741f6889e837f08a441a897c80a72f1c25788c70452079c0df81c30d5e00cc26784cb0742014c25880e5145a431a257cbe700862f1c46381bf0d5e00cc48b84ad164612bc072836b145b28b48354be78086441c5e3c2c31e812eb613d8f4089ef13dc4584ba7992e32e410f8cf69717227c3fd8429114908f620d823d08392ce6117820296571b24595493f927e38e259bc24b22860acc4a6c94d124d2cae0ec833c96430f5c774414f829e117a58dc5c71b492bce2e38e4e92a721044a94ad78d0223ca42ac6c510a92b3e2ff82c311e528060c680de876f3eec39186f90e363bd4014858700ca0edc7e1808f09a2280254fc54d0052018c38f81e09183230458680a6951315545564a8783d62aaa532d1450ed5289e516887e942f) (ReplayFast.packedGroup 6 0x93428185df04ea241c11f88de8a330a9c12685df080a09d413789070a323e2411f853d077a2d8228ccb391fed0a9e1538ff70a320934187c22f0c490a9e7fa85df04ea1cec1878073186e085c009822f04d209bc153430f8a063fd42ef826f061e225c5a4491d8a162d123c0c0cb0f01213e77480132151047e0db81930d02065202ac055023d046e02a811a900b015481040d980aa0362389c0550e2506a602a81a88d2f015434b4649945219244334465a10a1192384c311050d17f64718a4e88ff1b1440244378ff6225421b88ac86b70b0c48440538316014a170c2e108fe1c241ad8d748a03244c280884e8bef1b2c2fb85fd1d252446372831291fb0e847f048e1861a3dca41ac18b01bd150e1d085428a0f141c470404d809a07ec41a48e987ea2eca22ccc17232e2f821d7c3af08b10c060b48f20832f0514180819691cb0b1454748e1898613222c9c5930a3d23762a68fbf03c1236e11b824c8f33299441d46b38d661e6469584fa919f3cac59e45bd8b7a2ec2463cfa9159d230611f824c916b42046c645bd82c22fba11fc5bd047d229e7ba84fb15462f5a44bc24d05722d5a359c799165213ec2368d6c8c33325c30c8db280130024359467b801219ea440c00915750a8e00482a290f70024490484580122302358c0090d610a7e004829e8233002408c464f8012193a41bc009139104be004812e8533002414c483580122dd20abc00902ad20760048b1e8fcf002457247d580122c5a3dec00916311ebe0048b0c8f23002447240e78012039a0bec00902f91e0600489968e83002453547278012258a372c00914751636004858c889f0024227467f8012280a328c0090cfd0e0600483808c6b002431a4637801218da2bac0090e4d14be00488e080170024005400180120002291c0090ae9147e004852e8973002429144138012104a230c0090a3d116e004845a889b002425c43e3801211321ecc00907c50ed600483d8874b00241d24225801208920e3c009038d071600481c485bb12fc48e428d8012118211cc0091039033e0048173144205fc000407b801201cc3728b390406281410b8537019e0a340ff804d00f6051411c865080f7281429b80df0e5e01ec13f423980121b9459c8073042e2a6c3ea852f140a14dc2998203019e0a344ff82dd03fe013411c83b485bb0eac55640cf940a14dc03982170faa2a6c16e83050e5e111c2db8791035a06f4067472f801207fc22680cd1f911ba610d81f911791b9603988c31672086a347c3a108090876461821c86b712141ad45d58bf6180c29e459d80ae2cb22cccfff00d1152e1638b948a8b27fc785865487cf0dec440423da07606c411e412182423542192c3ff174904866848bcb21022f2c684848b18e604846a783f1073a171c2a683251a8a1c7c38e8f2b0f6e273c53c87811a8e14a468d859d07ce19bc1d08a8909f504865e58d09024231cc245c8351fd23eea090c5c7091615146a483251a8a048401a8ba48a8b171c5e58d090a13161c1ed877c891734241928d4507ae0ff42018d490e5231ca192cbcb064a34221f3cd4d040234d42e3915086b7120c27d43258a96082c391876906430fb42f0412186420f5c1fa83db07da0fc46398d491a8a353c09086231796352c27d8549064a346c6a885c7073a1574245857904421ed40d8887b1a4d0c96004832107da35141ed8d4907ae0fc46a783f518e6188c03a8035128a3b84771804d11ba0a12190cd0906422f2c1bd83251a8a2b9c3b5872521023542192c32117963424011837b018635442e389df12fe346c6a383a11222080469a4321979614241258897073a354206bc00901ad0a3630982a10e9e44bc0fe86010bf2198a114c7650405033e004824b038a033c77c8073036614dc485844d006a026c08b90cb106d081e73687db1b5d016e3478b98808718a427d40098086002402d8555155a081a021c35b008626a45d490810e3a1edc5c3822880870d6c1f3828d0086268c011874103c20f9c02d8009069e1c7c79587230df200241eb85a50cde2e7420183fd13da255c5b4404386b6010c2a2896100520c8419285c707ea08244bb8a97131515161ce85448a8701f429a9068897b12f4499404386b60f9c2a180430a8b08a401f835b07ce420436e871d01861edc3c085c320d5010e021822912ce1d8438e87b70b8e1e022a1c35b051a016c00488bf0a860e744ce45438a86010c855839d131619bc832454380b600241ff834e86b70d6c02d8009008627e453d88bf090e29ba1adc9b514f629d4114896d003e0d6a1f3c547154d0a36463828c86b7171c2a1428d801200d478b906a80b741b4103828d12da08a453a855d0086247c01f837b01860d6c02d428d840e010c1bd822920da030c855828d045215742a383e70dd10a366c189a2840f3c5c836415b87fa0482004c2071e82056c2a2800912ce122413c89a8840f3d0413b854482b700242a282290baa1664103815b008627b44f989c1072e0a3413b89c28bab2bf4114803f001215140f385d5072e1b94061820304ee09e436e88448dcb002457e85450baa1b9411481e7064a2852372c229072e157401285c311d215e43de87252102229a2eac7e70451151611486e50aba00242a28599040e1cbc0ad80310dd2010c38d871f13e6271c4e08f2b0ce217442ea8a0b13a9))) (q (q (ReplayFast.packedGroup 6 0x2be415f8fce8d4b05fc22680ce8d432b8c5df43e587ca453233fc5df1101081e1038cce88970e441f6844a8cf706c46784651a22e06ca21cc43919d11276041849c8013100c00443e987d2248225bc4b71239047e0d7811e8c2b16cc4c645218a9a3cca14fc22f053d0a36298828c8223185408840eb80221482013c0eb004d18ee31d88d48a3300c428c442b8a6a10aa14cc299149d0e1e1c386a0876f0fa41db449587ae2eaa22ac00f0929052e0a584548c9f0c9c54541bb870e06ea238c01508e118fe01286f48c6f193c5e1428d8a72252a0abc15705190a8e0de82a28c1f1a947e5460b824a0e322f9c03710f5069e6af81a71af5179629b858d0e0515de53f8c9c896b221c45084b5113515ae039913a8a430064039877a8a13233c38f434b8c1e0d2c47944ff89fe2172274c34507450de6015864d17ca007c6454027922a322c0138d0a83cb01cc0f2811914690dd61ba84c506f1016e778805b21e912ae3cb8758852b21b414a88ae893f2b3c4ed84dc893b03cc2798161063d0fae2a6857687bf3e94039817302fe238c00d892304620892078c6df083a17742ef80f0879f0ef436f43b5a09e3a121cfc39f0e290ebe0aa84aa866b0d2c4df422b8e261cdc115432d83363ebc42842f3835a06f476d887a83130e9c0c489fe85d70a745b742d1a20e06ce60f8e630b8e37046d1848b198a06cc2848e5683671e141ef832503660bca14bc01f0a820e744cc42698aba29e47ed8b3c8367398c60f83ab075a080c6d1824300a227fc2458cc5019a032c48f8e570b16382c03981b3042e14840df4259971a1de45b8417582ea06040e2419580622a02017c02f005a3e420bdca21032905ae1bd90e9076a27da076c0931dc21b92054c63f0669028e07690f280e308cc0548187052e01c400480a30e763ef42998d3d037a05ea051c297030e05ac05480351dd208cc0388009211a14cc29a82c3057234f40518843099642e47ef40a3986e028c22f825916220a1212cc26904b24102051c0fb01461074409429782d600d477480d6830f05ac01a8ee901ae00d405483eb037a08cc192817b883a2e2a0b5c0a9006a05ac774817b15d215aa0bdc16b006a423429980711a7a08cc77480a9050e03ec30488130152024c066816b006a3ba41438173144215d4101416b815200d40c5818507d606f48468ee90a6a0c1414180e704d20a0c14d82028153029c0388233065a3d1406680cb049600d455b800911da3ba405482eb106e29cc45380f71a5a35ec2c58d668147032c03780a28153423429a83af08be127485280ed0a5d0026038850f00e23c3c2998d3d0a623c4401a8ee9046606340c381910a1a23ac8908009083606f440980931dc6132c4f1865b052d01c601a823300e23ba47878f110a6602a40c6818702f6064416880cb012614bc33d8ee3099605ac04983d10842035c417416b82d60a5a168c071006a0b440de800885a30c9403880a91e2219ec7ec8a69079e281a14bc287050a039c14b82688153029c01a8071121a01c401a8b85019a032c7888239015215d400d80750f5902a601a8ee905a101c60388233211a14d405483250be63f2c1e7c169102502a60a380cb019a024c11c8abd138a0f3a038c035014e02a48968ae101960334038894713f6179411c441594a60f3a1f5c67f030a1e421dac5b302d20ed2033c03d00ce21321bbc02d213d0d3e03f84e90fb90b4606b820284670e841f58fd9069a0d3c1688ff31d9614c40078377093208cc20a8c9117d637441fa80c70b8e24041258806882b105424f8bbb0a7f3eec7f486a8893f171c2458cf921021c7453f87b7194615f431482011985105667b851b18b908ce1d0834f001e0d34298837709323fcc7ec8ecb05a20fac4ac895507420b441a7800f069a14c41bb849912b2127c7f6860b081e14fc7f98fd91d960fac20a828b19ee35c462e80c706e2212478a8e231d5e055431b81b10466194428a4415881e0e742e38bbb18be0fd44248aef189e199c33884150fce30b24accbeb073a37424aac9551ae23aec2438ebe92ab0e742e38bbb18b6317c1fa8a3691ab195425185448a933b0c2a488d4898313044144325806a0c92460c09500e601bc46049459dce1cf484c902c86df0dbc79949218a9a12aa1c6c921071a34da490c33f1a8234dc1f68391124124ce23c84fa871b2f246a085c71a0e122c638838d1a72080c48f85091a75248668391971a6d065e0eb81968b17162c1ed8a2c805700ac012803117611bbe3778894923f0ffc01a807500a215bc57080a50f023ffc06680b30486242a28dc0c70a9a3ce436e8723000e385210ac84b029a146c29e82151fcd15ae1438fbd0a6214cc29a8169048a080c2b5895503fe410400a870a8ad70a1c42184cf074200dc140824b04061a5414d8b110ad61f5405c8b8a8ad7092c76c87e5171506fe78f83790ad606fa48ec10921a9227633c867d038d225e31e80d68c6f39ec0af8cf6888f111c31b8b6f04051d8602480c08c4b15343b0866f14111466011889c86c316cc1dd836109321c5a281c0c7198d084609b813504210136024804c833f2ef46288bed033e3182187cc21198e3df4706423f8622180c11f42a789662afc883423f8bbe08fc7d98746847f2474153823f04ea066a153c1d70d9209bc19e423f854e093428c83ff061e) (ReplayFast.packedGroup 6 0xf5c1ff8341074206ec0694341832e322403884031b620d040908a89090e36d21a0c197191201c42018db107fe0f5c01a8be301a606ec2a188fd1b5a11b46da41bb8b8e0e746d58da911ee1dbc4a841978376065c09083411b560ff424e8db08683034c5f182971b02171c1ce80830f3a06ec1eb89ad1b520e84888840f1355065e0698be30a8206ec1eb801f032e0ff44448daa832f00dc0698be3073a36c41a081971b5223f41d0868b0a01065e04180d317c6171c2a0879d032d0d0604181bb0816034c5f182971b02171c2a083d7003e05543b2836f1b1d06ee119808317c61e740698da9003e15048534197803e0eca0a1c0530f81034e6d98c330046129c2a6874301a6334c14586dd09a2031c7dd8f1514ae050c0cb816a81a7034c1018c330e86129c0dd83ff068201c40298e7f042f049409041bb9b6615340698c330046078438f8f2b1bd61d0c73c84271e6e158c1c38e7503760e845448009076906ee2138db30a9a034c619802303c21c7c7958e791e6e1c6c77a8deb094e39fc0a18905024a10bc09089bb11c23842069c0d306f624e4888840f02861f6473d84a70e8605ac6d9854d1866008c0f0871b1dea06ec00483ff1d0641d473c41bb87ae36cc2a6802319a613440638f150c0e065e090855f1011034e3a18c330dba00d436a84a7037601cc1008c37045e169c0698403049a065c10b41bb9b661534619802303c21c6c36e87431c223bd461982011c861dcc73c842700da26ec0dd84111cea0e840958e7e8ee7129c19246dd9b66146c66946d58e8630cc12286d50b0e162473c81b11c211b5625385a90daa36ca2d4c28b064a109a2afc3fd1cf1129e3a184a707ae157c01a842707e23a0c0ad8ee91cf63a142d48475024116a625383d70e86157c0388e7f006a0fc47418ee90f3206343b985a91646245a2afc4a705161d0a253cdb3094e334c06680cb0efe0484112854d0e8630cc01184a719a600d406181e10e3e3cac2af86dd0076289c00d477f9b66153461980230186078438f8f2b0abe24140918deb0402390a2afc743006a0dec44388bf1fc20ffc7418e850efe39e2253c7431866030c0418db30a9a146c268855f1e2a0dec0908e7910120ff42534743986639c41c983ed232e36ca208c40f0822444473a44d19b66153466983f509a238441b88c3289a3334c6d984d11bd6080c15583f51f761c8c37c854d005203cc5838c33018e28c479e803f0a36001409a805f0d060dec0a181c91e9e09b44028e851c5a041c3a144d19b66153466980291f76295c3b28e7881a736cc1018ef90eca109c29985810a9a30cc01181e111ba1c8c33387690bc239c40698e830cde1d0474243df80660f7a1f2c4d107c91b2e44588af116223243ad87d10be21b0443645cb8d9626dc2e5490d8aa225d2480c2ed109644bc842477584962a1455087748267082c38f8f2b232e148409948f3928e3f2c7e448ed806a2c82470cfa500a6080a026c17f0099235602980de860b06c4099421d9fc20c14008821c84570c7411548d186222bea329c6530e333aac1cb8718919f031c59248a792fa06ca450c1eb0ca9226e26584aa91270a04580827e911f371c6cc89af1b15221e038814290f704dc0d4485d91ea122413244a7894e224a424c27901ad211e51188b0907b117c359481388f624ca403cfe101ad1b0e3618f43111d1f762a08efb10791eb60728ab508b91e662018b4e846b08d40ff45958b1216523a0c8c30e8201ea195c32b0eb61f443604797a222107c5434791937e07fa234ccc107ae1e140ad84691f7a0e32234c3f508d2330a3c2c3f507e2331a24fc02d14fd10a6161849e874b06cc83c8629074904f685d83b30f6a10a409e477b848627fa026c3df009a080a3bcc53b0bb6177c5c145d9a12a18142ec84ac8eef0fd44ae475983361e6239dc03501491c564b588468b332fb46f08bbc83a7074c3fd408b806a1662003c00701151c165c484ca84b309641c6402f805e342a381d0950996230c0e146f581ee0e32264c4c903651aae32c88e0858b0b144ca46a99f3a16e2352c0f710751a86644857719a5189e67e8c9314fe32921cfc627073d0fbe1c983ee86ff19cc581837f0912121c38c8b03134a0dfa19dc33b03b51a5e36287768d234024875460f86c6111622283aa8b3b171433486968aa71b3c3f1455187fe106a29cc107100913fe0298fa489fb2efc5f78ac51815125e0e884971191123e247820b20ba356a253c24b094d0fbe1f78552874b33fc1fc8e9e829f07141d2814e896f246448744ab922e06ca24dc3ed176d0ac62ce8a5282630ac4098448d89fe1c1209cc1390d2212da222c071074d02de58586a080df189c2a8405384f6035c0378053086e02dc14cc0cf075502de03782bf012e01cc16f8b8a80df02dc125805310860a64037809700ea0f345c542998066033c87a40b780a60b0c48b82b901f6092c0b9817f016e0714027870d188e225205bc0fb006601bc43080cf0e1a10b2029c0530586132a029c03300a63b8c04b8071125a2922029ca4902e614bc58880330d4a05fc0e280e5016e09ec02984c510c21d84226849b04da0a640c680f317e61114192853912de183c7d04445898a11142598bf3067e0d1454a82bf05560aa427b84fd091a22dc25588d08d4b05cc297817f038a1a94258869b0d56)) (q (ReplayFast.packedGroup 6 0x155449b827906aa00441a688c31f720d8c2ec83d1036a1ae442c851312e100760a3855506aa00741a6837b122e0fd467e85c70402189a0f6c4690365051e0a38515028e0ec477480110aaa08cc2868a1f03da18cc31c84c5109e17942fc82970dbe167a14bc3d1102e0a5a0f6c1470aaa18142ed89bf1022230c84a8ee90022003c03882331f7228641e8903b03da09e45a58b4083db1ae40f64147913e0c2431e814686133ba400880710aaa08cc84a88c3137e25c41e984ed036a07b20a3cee9002201c42aa823307623ee40c6848d06462a940f684c5109e13d40a38419082907b62aa909511861c120c6c3f503d902ae0c680d307ba3342026c0c1122100c65f18031176a00a405584ef01a6151c1e18a57048a06c46154031815600c4277804d0a72034c2e38035186e2a74060832509fe0f5c2018e531856048461885870c4a30d42aa909508de30b2026cc150a72034c05580310b8e080c59c87651856161c1ed8417113e2ed420180350ad630c421d804d061114e612584ef81a6171c4564031984e00c40698ba30ee21daa055c0d3180213bc61380ab0062171c2c483ed15b913be0698c010b12171c5bf83d707e20fd41ed8c31176a30ac0ad862300e230b461a8467185d135e018844b87da135a1eec37b0a7d001e01180c7000e1a0a1e1c54721023ce45da43818b8e1c7c434871c8637091c0668fc507562e643bd829b08990c26090802d104a1c743db8487090a30d4613803501a60aac4e78c2911fa12da060c31b06121b1c12580a71f92100c06087e302d20e048d040c18612092c18d80a708063f2436387e30e8e25ec18d83090496029c2828afb08061d1c36385b50fc605a41d6824b1f92030480080a70806155c57584cb07860ccc19d8bf3125a2ae415d886303890f0e12580a70806155c7d98bf314c22cea18dc3090d8e092c2858191048a0c6c1e187e3108a0f7403889e887bb0c240c883c311d60eb21e1c3090a161a4218dc5f712c90c263a384e506010bd626783dc8577025c0ed844c854f36948cb8e4e83db31ec6638123177d07667698309047e1a2a0e0c3bb12e628320cbc197040605668bc8a5d0c6e20ec12588ad05720aac0cb80c301ae0b0c208827b222e118c2e386191f62070463e83f502b203e4436805f037d070650b8cfd1952133c1bd8d82837f0c6c29c4197832e1dec15c81970ef645e452e8637048e070412181bf150e4444555825d054e36e42678a1b1f8a06ca0dfc1c122f2065c3bd8f1d14ba15bc123863703b214041d085550a7a06fc05a8a9906c60ac41e289171f7a143c30841bf832e1dec52e82470382090c0ec83a122f218dc280855500a2151431d81bf07862d4a0ecd17914ba18dc1d6844b099609741b1859f081a13cc41d888b115e36e40d141c1a2f2297431b81970ade1dec78e824b038244445c887e103b214f445e855f0aad07661de86ea838345e452e8637032e15bc123877b0b6e25e44258243057601440e0836704ea12da0e0c37b22f2297431b83a106ea07b45098515091a214a0cbca5d0402065c12381d922f218dc1d385010bda0bd412588ad107621b436181c1115d0bd68bc8a5d0c6e08040cb80c3151a242456f8a2513e907660cb8201049607643778b91087d07668bc8a5d0c6e030c2778f5b047a076484282f489df092c37741978402065c8bc824b1e3a29b4377837b0402065c8bc8a5d0c6e030c1d383ab0896097414e850104ea3b2c2778621151a242442580d313ea01f409090c5024630a2277d17914ba18dc280844b1e3a29b435a83c384be297440882751656024444e865913e21d642778b3707860d1c00d42f593ea2b5417a4197840217ac2c886070c0225d40cb886e8c0f155c2f5d17914ba18dc2aa85010aaa035a2c8d17914ba18dc1d3855501ae137a2afc6010a01068607181a08a031f3414344df874e0d241a28ee9156513462e3857d0a8224f2251c5c70bd512765c887e088c7171c06941eda026092c204840d03da0ef450687e90b221a5a22ec5c71991112e78f81cd0995002e0ea809d1fba29740054443877a2a62208c1c910750ed6510912887173a841ce8c3e86df171c37b43418b8e112a14bc4df0a3d085e3308931143906ee028856f06e903b604c80ec832f091c7e2418d9b6201f46d384771b5d01f60cb8daf17c60e6c0c6807d16020d0203ec0d3032e36bc1a0849d031a3fcc2e3807d031a065c5f1840307fa32243ce8dab052e26b46c089a11b5101f60c681971b5e06ec10b8121006e3fcc03e80e5160214d422e84a3093a291c5914217832e36bc0928be28377065c6d78be3042e36a406981bb1b62065c6d7818d16020ed20ddc1971b5e2f8c1c5815b1b5606ec2018c890f3a171c4d641bb831a065c6d78ff3076204842408db4831b065c6d78be3031a04ac6ce418d81a606346448be3052e06ea0c6c0d3032e36bc2e3836f0c46100c1a0818d0f32259442a902a86df2f8c0cb8daf01a6171c2a0837b1b620fc41b784430f1a1eec8a88d9d09a209ec280436f832e0eac01a8daf06de36c420884d11d9214042af84631b59157e2ee87ac8a0311ec09044d1832e36bc24ec3b51b6110460cb8daf0aaa0ed623c8db486df030c0cb86230806253c1a0818d0f32259442a90308683065c6d7821717c506ee1008d80832f2f8c0cb8c8900e2) (q (ReplayFast.packedGroup 6 0xa5e0058432851b002c575424d80161ff2125c00b0f5d091e00582ae8487002c7e44217801624ea0f7c00b0d4507a60058a8483b7002c1b941d5801610b20e6c00b123507060058c36832f002c45c418d801612e20bdc00b16c105660058b348293002c85c4119801640ca089c00b1f8d043e0058f8681af002c80e40cd801620a2065c00b0b4d029600580a48143002c05040a78016029a061c00b049902d600581da8167002c3fd40b180161fd204ec00b0ffd026e00587f0812b002c3fb409380162002048c00b105900ee0058814802b1fe4005c015001602c412588ac802b02d40cb801500160f5c04a4015816a00540cb80d700160f5c01d8493088a03b40e084ca80170054048800b112e024400580150076024c04e80ed01ae026c01d8015160218d44f087a4813700ec00a8641160209e43d24093812219b2005c03b03aa133c0058b811fb203b2005d107099e225400a803b188e002c04989bf01ad0246048803b002a212410b4091802a0b0c0484095802a035c249863d01d9024612380910076075400a8f5b01ae124c462844481230054155824b0c3e450c327875b0fa2253443b80d70bda1b0415c88d2807700ec00a80d70122124c0768f4f016618f426583630b3d00ee00a80d704f2043c123803b0122032c066801501ae080404d863d012a092c2658f4f125a1154297885f029236e4277409b802a035c31e8091012a026c20185551fc223f413787030996276422a91711fea053c258403b802a0b0c00a80d701da155404884030402032c06680950136044c01d89d908aa04442ec814f1fea290a01dc091002a03b404d84030402044c1bd80d704de032c066891713fa45c439381191b722a4c3f6803b02b2030c6878c5917a905666e68d1308de375208cc0c30062274c6d74113900e0052087c0df012103b61d688b2816b212400a40b392ea0e9c44a40b18862225204cc5c70515024e00a809d0a160b3c4f78b0101ad024600a884902b10056125811907ae1bac08c83d7002a111408c809107ae07341b184cb122e06cc049801522522e141bd8203075a00d4774831b13a1024e00a811907ae11140ea8243002a024c04c8203019615bc0288fff1215024600a811907ae111404881d50132024c1218203019627fc0878b98812304641eb8015088a090c10189ff0c2615bc8968247049625e4894899f0c0222f42fc908d075a0dd437f858d153100568bc80b5002200643e181d5032e005405982a1052d00560cb80b5002200643e181d5048629748bc8119048e0734177801519ae3a1c0d8908501da0b6c7988570802b02d4008811907ae3ba408c83d7048e02d400880190f8607540e6824301620a3400a820303fe21fc1aa899f012207bc15840ed848e3c7484240b5832e090c52e811907ae091c07680b3039a02d4809900d02f6335c4388e87007207a484289cd022628bc1ea417b81da04643bb81cd22f204641eb8233031a05ea0e6c11907ae167a0c6c11907ae02d421f80910fcd05ee07680b3099604641eb823322f2091c3c28b37210a266c78e834914d902ce05982a5159e0632059c203048645e40bd81cd13fe0eac05983d502320f5c0a389d082f705ec0c6827308fd063652e898302320f5c246818c854b04643c282470c262b7a0bdc203048605ec362834b15ae1a043c581ff0c1a005c519417b82320f5c28a90130b3d02ce8bc811907ae2e5c66b8871075a0e9c3098ad7098a02cc3f340ed84e20a5c8bc811907ae091c15281cd0c2e0b440bd8749166e03b454c83c51f7a1252168d179052e073478f82b1848e28e441f4297848629748bc811907ae080c59d803706aa14c40ff83d901c105ee08c83d71f7a3a1a08cc24702f628e408c417b82f604641238ade82f7227c14b861313e2283c7cb81fd039a0ac40ea809d143a2974058825f04e209cc0bd83090c8e002c28342b1913e3e5c14b82a1848e16dc4bc831281db02d40769012852f0a5c44f8217842e03f43304297848e0b4416e82a112120a5c89882b1063236e418742b185a20b7414b913113e22424048824702322cdc42d80310246065c090907107690a5e168809105420b744a986171fea210414b82b115ee1f8214bc2d105ba091c1878db921a2097414b8a5c85430b741688247023225e47e283c31b7244c4150825d21ba186c0fd889307cd0f0e08c824705a20b744bc8fc500620e7425342b1816a0ac216ec2d1048e0464484908485a30b741688119048e092c2318b6c86330c641a288c509bd0c667cb8f1d08862cfa16ec62105a20b74207803101a60e742e380c3087a15f216ec2d105ba0c3e018811901a60e741878197113e026c04a89b8861f091c59b8fc50406090c0cb809b012a1a544cd863b0e190b7608c824705a2128c06942d1848e289214bc0df04fd07061b5878082330c641e1829702320b4444f8243049607041fe849d0ddd070616e8a5d048e092c20581b10dde02d480981c108a20ef445e847f06262dac163830e852f0a5c08cc0cb113e287408c43c3913e065c04e811982320d32168c3c3099e0b441e1c3190ca20a5c06580cd00e2027441b834d8d4a0e3214bc37b052d0c6612589d7115a2c6c8cb8af2861315fc554801a85bb0b742644297849622b458d85c71992146c61141ed863221ea00ec3d70aaa051c0f6801d028e) (ReplayFast.packedGroup 6 0x138a10ec16b1129079644f82971129065e1d083ef1b7d052615486ca82771b6c04b82990ddd01e603c804a814715ec87a40118146305c09d814918420a8c1838c230b8e2f840f2838d032e004401a8a9b17660e3c0b0853f07d622b441d837b0c421d1c10e41e585460c1c5f080a3182e308c2e38149184204ec0f28bb3005214fc51b837b160230920cbc2a3060e2f840518c171846171c0a4813b0726199c5488c250452105c5d9819706961d0413989b30f9d0f062a0850903c108a618385870452306a1c9cbe11846171c09d8aee871f05246128c21090e0e32183cbe117fe162409d8c230b8e2dfa151c307184a0a8c60d858702923084018867502762f841bb8f67071a11b483287bf183a000c77a83e504a50c1e0518c170276052415183071846171c61080310cea22b4196c0c111610c1e2058fb906590a8e0188149184204ec0518c1705460ffc5d98c230a82171c41187c70e4a3ce45f042a38276227a0a4c13b0146305c0a48403113d05265f08bb30146305c09d820918360ff444f413b8146305c1ed88e9064a306a051c33f060e2f8460b838f1846080c0518c2107260f041c683d707c211cc0a48c1b02763072051c48508ee11ac1c681b3183a037c2ee82a302fe113405143c1982e275c8cb439382b245ac0398df709ad0e3e60b8c2516861224241838d1f023082183cc1717662f844eb87da8147028c2ba8a20831302e42cf413f8852172c16184c5071e0d6c1868311016a17fc36289790c861834061830701c20e4c798820310620e9c0c490cb0826015c09f4393906217ca183c35b0d8a0c342ff882f12f20c4405a830705060b443de438f8bfe231a1c5c7151a490d662e186c2869f0acc24b43238a660c8a151c1ad0545019e0118066866f0fd4444421585da0852199c65d07810cae0f2898e80b7187402d43238a760f3a0bec17d08150b360e580b284b31ab416f4181866e060405a41d992b618b44c341c18bb6198a021c043071903960728249103e27f2072c0b906f6080c1d683a7125a206c101824902d2091407281b700960c6403c84f10381039633b8245040605a40728765140e070415081db04b1070656884091196143400a8503184103960aa80e51d0e2c942cf8459018e3c5420687d51249039615086e5149641045658847111502e605c80e50f56154c74581c0817303943d58e8b122e03941d680b906f6080412285b3081e170c0969071006a0dcc19282dd07ae100c77b8907063609e40ec8bd517da318c24f8bf683b3153c2e18023104a1c6c77a81d914fe3b1476084871aed07666f189bb1be904b67658627025a031c059412d97da14fc63140e583b203944218e8b0b660e8438b815b0259076674584a881cb3a2c07284a901720e843f28717064a0c8a072ce8b0b661d1c2a989fc81731f8c74580b90d9e1b1c2d98b6301ca00dc30a8019066627f2072c0e5075902e63f1869b1d1616cc05c81d9025a431c01b8bf283b302e43f186c70a2a123419586cf1d160b3448b8cfb07ea12d205cc1d90fc61b3c3638e8b0b660ccc008801901722c9c1e6836300fe0f1c48b84cb15820d3c51c81b2869f1434136827b09d61522199c5b316c62882195c5b320e200cc05241d98fc61b3c13b8e8b01ca1eac0e0ca39095503960e087e30d363a2c2d984a907422c9c072812c83831f8c74585b316c600dc01980110d9e1b1c51087e90a2a21c4451419182fa07148848510827b0fd424d411f87ae0aba01dcfb900e20ec401d813d01ba31f408f80f710a104f67dc8071046600ec765814702d604f41ac8bb8827b1fcc3338191191a171c4e7813d0f723cac29341918b8e199c8408fe90fb900ee0c3816b076201c47dc83f50076047c42886190a363ec201dc3f5028e171c0c880c7007613943a341918b8e0fd40c381470cce0ec40388fb90062047c29388510f8e057c39287eb1789061e0a3816b076201c47dc8681030e06441fa811f10a214fc28d8c6702c22f620c8c0710fe6051c3408fb91d9605ac119889f07e2037404c8ce7027a2efa0c3c1470d0201c40c38c4b1929061e0a3868100e23ee41fa8191018e2f142de818683230fd400a41878622214208fc14707423ee408f82af0fca167a017c1950a3200ba0abc6eb0c1e1b6a054c1870402029c0c880a903b20ccc08c86da815307040c380a9030e0d5419980a70322061436d85bf059e02fc20f8157069d070619583ad030e0ccc01a81c1059e1b6a195c6eb030f0b0c0b480a70322014c195818704f200d419283b50292423429a883c86570cac1d68279014e06440298c4886570ae4053819101820ccc02982ed0556225487585b320e20dcc1c7826507260e2c1f8892911e2234c493866f06550e4e1c88393090a319a15dc297113d002e00582ba83b3002c0ec41438016050a1eac00b09fd0f4e00585a88787002c1ef43b5801623ca1bac00b11c1074e00581d286e7002c39d404b8016012a19dc00b06750d5600588728697002c2b5432580160c920b5c00b02d50d2600584c08637002c4c9431980161d8211fc00b047d0c3e00588da80ef002c03b4309801610da177c00b0dad0b2600582c885bf002c5a342dd801644ea16dc00b14290b46005883883ef002c0fb42cf80160b7a154c00b05510ac60058564855f002c5a242a580162d7a150c00b1625))))) (q (q (q (ReplayFast.packedGroup 6 0xc4458888b0b422b7417887bf00061a9a02dc379089500061f683a70002037c189802f06822f741008941219500061d3837b02f2062c0c2802f00020634477892d0ab101661f69196804b008405c85c317ca0094601859f048a06c461c8be5001a00841bd853f176e01cc1d383ad00b21a3a012c5890b3e0f5c5bf4021848a00342e1889507220e740108025027a2edc47f8729082e30e42c48304804b00840ea85b31ca600342e18895073a0e6400a8169048a0aec1eb80250136016c5de8bed0e52314204dc3d70b860ff40d883bb16d613f202dc40b0a220d84263402583aa05a457f87e30d6e16cc729800d112a0e141ce8399115e28e40088201111602cc1a78b4d115221b417a8256804307542d98e53112a41c401081e5004a0ffc201803505ba0f3443081af028207a40068895073a0e6442182450d2a27fc1018279099e3184632848717a900960ea81e507ae170c44a85b320e200341ce8391048a23fc01281b1080a30e402cc159005e0f02012d165180500868388975121a0dca00ac5cb0e8e234427285c106020bb427988af1076068c445400d801a080c00a8059048a02e405885b10b5e030445086550042126487e8345075900860608059001a02e41018655103e016c00a824513fe228414d80b10b5e00845f8824902d2210c1bd85c30a8a0e846df80251b322b6c77c8408804b00946d285890976223464b866701350306058801500b200840068da504920e9c1a28fb30b964214386883308a6130a058c00d0406008400a80591b4a0924729908503fa07ec05883a70e1a0d1c1a288331e3e130c08b80ef0bd22a5400d8333016a1ac2058c021001a01646d282490172394c842874717e2080c0b48843048a228414d805b0136325c063824c81370c6415080b512020644069405b80b202e400682030caa005412288a100423694124908503fa026c1d68dd70a8a0d1c1a2844121fa016c1e583688137008402c8ddb001a02e410183a1103636fc2358dd080b3008444a80590b66394c5f8839b099e375a02cc00d0406444444a8821004303e401040278b0e2dfa010c01507ae170c02c80d30042009c04d8cf1082e2a7c1228aef0b02388410c821b0ce2053475a827502d20b9a04dcadb00b2034c00a83d70b862dfc57785890cea02c41fe8e28804f0164069854d03be1c7c795838e80430164069854d002a0f5c2e180271ad2077c0168b7f0e461c7c28e85810df23cac710838f01a600541eb8cf10042109202cc01507ae170c04d802700b2030405885210b121f1c20b87250416337a060c4010ee902c656d82991c2d01660138adb002a0f5c2e183fd07fe01642c48e29196200a451b827d1c550166122801507ae170c20b8058804f2b6c2a6801507ae170c01383fd07fe459400a83d71c5234bc65881611e2a031c606402795b6153400a83d70b8602c4200802703c21c7c7958f330266385a058c01507ae170c2a680b10a421f1c392820b054502c67148d2f090a385a04dc54d002a0f5c2e1809b1ad200b44d38b7f0a3a1c6c29685811c421cf412282d70432152c718409b81363acc00a83d70b86063c0b48249016233c420b85810b12388443f870a8163030401981cd0655026e00a84f3080a026c6b4824909e6005401b816908160304089832a8137153400a83d70b8600b44d38b7f0a3a1c8c2c08e210df200541eb8af119e20584047802180ba1c2a006c01507ae170c0cb80b101360ffc122800d1b963acc62a802101a603d45698e20804319d4577400d832e005404d8249040202c412280f917e223546ed8d17004200346ed80d30cea0cb2006cd8b007e05a401a80c107ae044c07a8d990bce01b404b81850216000400d80d1001a1e0c5bb914d081e134c0c680e91ba1042e4de888e81f3161c00a83d70b862dfa07ac0350635026e05880150816042c07a80b1002a0f5c2e182450362080414b80c7013615347dd841701f20dc478a871b0a52160c030805f1c5237940ae8ee70456041c816410b802a0f5c11440f5992e2fc40588ddb002a0f5c2e180c7048a102c31881b101a636647b486fb0f8e3ccc13c8b788163065c155801507ae170c20183fd040209241838c971b96362c5f8803f00ca031c00f89570e7e02c437886f30df6149477386d30c961f1c816914b0a4e042c1cd86bd01ea12f2183c197002a0ff42018307178208261048c54860f15340cb8015048a0ff420183d70b8608a43be8209018e0dc42c080f9103238820cbc307032e19dc1a580d3071e1f1c392820b0f8a1da400a83d70bc22fc21c7c01507ae170c7998f370b42208c2c0838f08022bc4710438f95e238a21a5c307032e19dc00a83d70b8609dc1a5919704161c7c7958f37071e09e4339438f88022c521a5c19704ee0c1c00a85c31a2e12146ed84011b96161c31f8bf0860f36fc5768677002a0f5c2e18f331e6e385c56d8e908547269c6ad4197802a065c2044297802a0f5c2e18ac51819065e00a83d70402091433b81b104520a5c151837b232e0eb41d38bf1032e362a151c245036200541eb8229052e225447f82998b8600541eb8132852f00541eb85c31c2e2b146df4229848a0162044c01f0111087688b870710cd00560c4801480b3170c5e08c970efa16242c3867b1961005644a821d045212fc6318059002908a610e889507a6) (ReplayFast.packedGroup 6 0x45e029818b0501044e1be81bd1edd044635684608177195c301827f14a202ea085c76b0ece1c947958407116a383a021c38d09f6010c3158d76820340ec01540f98b8e2c1207aca591e1902be11687a721f501de415867501a501c60408071074201dc057802a817b0afc00f40af87fe100c01a8ac30c12107416e81af028101de1d08071068a0ffc01a802b0aa22b0c81d86df017a02bc03b8267226903be2fd88de804b2e4401240e98476164c37440e58442007a06cccd706f62144478885b01a6068c26840d18cf219f402683fd01a203641de85d50a46468206cc1d501a319f433c804d07fa034429183a681a317542c685ff074e26241d640cd8a7e3102061c5c717e10006000813a8183000412c40b98002055a058c001023d02be000835481570004456409d8002230204dc00106910226000830e81030004184407980020b7a03bc00105b501ce00082d080b700040fb405980020b3a027c0010561013600082ae8097000410b403d800207ba015c00102f5009e0008118804b00042b440218002033200fc0010185006600086d0802b02b40e780d8801b171c1ce87dc80132c043d04003827e1372000c2491116008400183ab06ae000400a8245055200241558019003e003412281b104020eb40b48a0506ea009c29d874108062604359401f80320024010800307560eb405c8245004a00d400f8243016a0a340e6818d0572013a012c01900120aac154888b0042000c1d5835700020054122800d81720dec00685c311621af419888670eb61d5c3cd87311152219445280b31fa602bc06387f30d19007e00c888b0042000c1d680b9002a05a4192859f0806439400f904109ee219c4238e7c803f09140108003075602e40048019075a167c04b804b02d20c94872840300a6061422d82790d65006601080b90b3e000c4218019095a06b4080802107560dac004820105560aa44458317075a00041bd801502d2091400683d7068e290c02e801f040a06c4039840b148a14440aa802505da063c194875d0eae1cc4015803d191e09a4640403d818e022401e803f0352089c6c28d8709aa0272015c00100420dec28d800d1d960804010837b0b8609e453f8ca3195611d4637402580120804445800300420eb4000837b002a05a400685c3101a211c03e802307ba1a8200fc0030032210c01083ad068e290c1a284ad036a0024100889100020dec00a8169001a007c10a85e700fa008c1ee8025064a100c2388b6b078239da012c0230b8615da00fc1bd035a06d404b80811f46066200cc02100060eac1b580090402224415582a9075a02e400a8169048a12940158025068a0d1c00f8a951ffe2ebc00c804d07fa28f42ee88bb043a1b2a026c1690042000c1d68009040222440158025048a02e41d584a5003e0d1454a836b068e3ffc00c805b0816016403c804c80b70d1c1a28325012e044451e40598042000c1d6802b07561294012801f068a0024100889106d60d1c7ff824502d202e454a80190cbe222c00a84f7108e02aa026c0090402000c010837b0b861b940ba85cb222e04b200cc1b100ee0064372817c803317bc17380190bc60862015c0210172167c05a802100060eac252836b0012080444883ad017200541228345068e00ac0258111029d00ae05a80190d6200ac2ee88bb13f900ae199845e804f01cc1b9401f8bd2007a004c84300062a0c01083ad002a0eac12280b90406151456388a10bd2195425289ff0012167c00fcb5316622c3a004c1a1133d000e001802b004202e41bd801502d2210c122800d0b860004101831900120e9c8658b3b11422e7c49680e511160974026801f21021c743db82b30af9007e0dd881b003e037c48081230241007e18c824b003e01d404b869315b1007e1778dbc8013000c12280210056000400f801502d20e84192803500120ed402c802709ee371202cc0b904060c6403d81db02e1009e00684f71d4e162c70d401f800600841bd801502d200342e1835700020e9c192803500120ed400f8547004d007e0048325001a156c00f87b50eda254427b8dc8803f00342e185410af1000e000802106f600342e1801f0a8e000c013c9e72175000e02c801f0042000c1d3802b06f6005412285c3197e016c0d88ce307b6009a02dc00d0b8632b484085890e3a1df43db83d70afa051c21c4059803e00841bd851a803f0084001802b06f6091400685c300b2007c02d85410136364c0d883371b85026e1fa86d91ed1016e122802106f600ac0018059018e007c00685c30a820eca02cc00d0b861fcc6438c8d2176156c02081230f6a31b43b6895106be323c24881b11906282c2e68f991922173c2eb8c9904ea3212001c0210742000a015c5cb055612cc00a82a90055000e01083ad0006172c265400380420eb425982a9002a131400182ab00570ae4365402583120082001c021075a131400a8a3901c90006445800302d2005401080010b96009417680b9048a00342e1837b0b3e074c45b83d7065e1d5c39888a510ca33cc057855d1255009605c80311162167c44581d3115e22dc1a282f10be221f476f91150c0a21b410e8130800700542e589fc8003009401083a701720dec122800d00b200040d8807717d2161c225802b032a076c1ba400187da19dc01080b906f60054122800d0b862f7c2c4805b0002)) (q (ReplayFast.packedGroup 6 0x275a04fc0151672020c10181f50f62080c0fa824101562b7c1b7404981560254435888521fe1c048308290807321ac08380fe802b02f400a80830072007c4728049013e02e688b90db0365027e00088e50175012601c8083003e000432682751eb2078c390874b002a112434d81d711ca0c9c07e8155051227c434a8b5900ba01fc88b81b3056a07641d288cc80730054101801f0092013401c89ff021100e6041825f03f6027c01c4049802a007c0eb81330106239414382030bbe012400a808311ca080c12f81fb099600e404f80b8807300e40b34049829e22040a08335009102ee26780ab0166436c0a9409380aa024a00ac0bb040627fc084820310760b340f380bb002a03cc2598295003e005413a890321ae1b3407084468177005413a8015010602ec00f820303fa155c08780010e9e23ec3238ed5222e081a05dcf59040607f4144801501061d3c0ef87210e96007c19380010d5a02ac2ab810f11f62fcc05d410f8d922bd205dc0d317360ad4473893f0ae61f6a00ac0bb040627fc00a8109a2ea0ea444a401581060a1c00f83271076123c39087530176080c4ff8865049e043c08486670bfe0be4059813710da0054457410f81060c9c41d848f0e421d4c1438203021223ec16382f9172600944369123115d009631086330c72009407b8511034e2f5a012c263110600940ce40bb84be09740418287005e080c0fe829d091e1c8c38f87691e56007c33b80bb096e23ec33386c90baa16342c080f90b4a2e8c21340bb850e20ec055810911f63f5c26586c90176071c4a182a4821303dc0904103864e188415a86f4815f171c3ee408384e209cc13580af0106040c7ac802f03c61c8c3b480f906860f5c08782e081f304240088c3d024e2f32057c4e3010709ac0a280830206465c1eb810f014e19940bc81850bd20c2c039823881073d6401781e30e461bb438d872b0206051404182ed049e155c10181e7015604fc07c8339023e0904185830d053e2194053883b0b5602bc39c87330e1e1d340a68b3b053a0a6c59f87d3039216042c6840509e608440b6414d90ea0b4c48940f98156007c04083a7054a01341b18f8f1eae03e20a2c10306f6080c0a2830b06720904121856d099d0516101808900e605140878401126905161bd84e70fb20dfa09fc5c71881040e135804d02060dec206840904462c1429f895e819b03345db413983c6051439141099ebe1e52081c89510ba012c6208e4f009f048c6ad404b93ae23d42e3839d0c522edc09e83ea807b0cfc0814021807a013c010879f009504163668648820725d48cb40c986221c2411f827e81470bfc0884087829a337a042c1cb02aa080c0f38241015600ac02688650b560c7405687a70e6a1ce439b879b0eaa021c04288af014622a408481390e2622ac53e82ff027d0216310808521b5021e00880c708b9021637e80ab03960adc43e81ed023a040c08280c301920214043884c81370eac48b83630135044e12088648147131408983bf06c60e8c19184e9068e028a0a5c5050d5504be1c5895d0eee412432241158256182a03fc07f030603f407d80d9022a40e4472833d09961a74015836310c22d940ab8422822b03ec06c801f15f21f5410180790942040207fc0ab110a43fc3d1407f81b2080c0ea8177030615d451080fd01f613e403f8fad03c901fe430807f0c1204bc59940d985860afc15480d905720aac25986cb0a16013206cca4904020b0c26580d9022a00aa06cc1591492080416184cb04f644844b7887f04da0afc28782e30856036407f8533004e0f4207fc53d078a00aa06cc4f3057e056413d850f05c609b416184cb08562924100912112de199c27c814b01fe00dc2ab853d0b0203620acc2bf1da20b0c15c82ab09661b2a0abc5150a1a0f1c40e414f829e0a1a0a9c37b002210d4467415180f242120a7d01104fd05367b28e16828f000c00f810b899642cc015400b80160e84080801e8017002c1bd820300f2000c059908500223a1c467400b814e0f5c06f802f051a02ac05a866706f6080c0398677074e01e400f84a1045e002c0e281470bfe421422c810b16363d440f083811c9d051e143828305b2054c7c7802a828b1da42f040bf817e16fc1128b6480330064227413f956206c40a8411586c62b0c191811506da0e9c1a283470a7a070c22b801a8277440c3544133823e1a7a098c8e5099d04b600f82ff053d027e04f80970035044636690d702210126024823480a7171c055400181be00cc0eb805306162a3c22480fb0d3a090400088610632080a000c173006607140968ee3019e132c2108000825b025c026411f85fe0afc03dc2b700f605143c7869905d20904502853703ae0f8c1ba807b048205143c7869905d22814472811f11860a1a03dc0df057e04b4366833d035a0d6c143824104860adc101807b16de27fc7bd8ab100e20a1c3bc80a707ae0a345b5851108be20ec3af80f706f62dcc68a412d857e0a1c0968699067a06ac1208203023e0a1c15b89bf0e5d04b615f8241048604c409682030d360bac31741318486047c17481ab04060cf434d912f0f2104b61218a05040614dc89781fe823f1b24181865b1ee61a1408f823f1da5047e181858f0486090415f8f9303561f5c7c69113140a227410185370ec504661dd836306a2106c2298a11102d) (ReplayFast.packedGroup 6 0xaac06380251e7a28c4002806100be2c746f4815f037e2512023c54d0046077438f8f2b0e421d4c38d8ee701a6002c6808cb91952208c33a8eff007e1e1c46e8cf1196214a40f88221152e0b1c17d821f070e058c67b8ce90a8631f2021c2c3013500b6021827b005a005c1eb90810e3a1edc00a82011fe60fd41bd8021004602bc2e986711955010e0058015050a00b400b83d7004608041d883f506f60b0c04c809b0c4d00b600b80150402002c016828501b2122c2e983f1194d00b61eb803a80433274667839f19a9005e840871d0f6e016200ac201057e09dc13c801500e20b24054801f07ae088400b802117b231ac2438c66804300845fd84fb18ca00b42e3839914fd00860108481090e3182010cbd510262f5a00bc01700423b1409284fa8043008424084871d8100866bb84791af5005e01188250a9a1c6c77389850042005c4098e0080431c6c7738985008604940108dfa80873484010c66f0701005600a827904ee014c5ec8bc118d6121c23a8c6718ba056c104401580420a2c021802104ee3b2c412871d0f6e1c6c77383f504f209dc034827704020afc00a404380420a2c1008021057e0f5c11982771d96209438e87b70e461bb438d876d0a9a010c1fa8aaf1941010e773804280430084023406989f6049467f4015802a12040218ca4808f09e413b8ecb104a1c743db87230df215341558059008e01a400380c71e7a28c4762800500c2017c0e4806c80d333f463e84811a09011e0058e35000e32e2010c2bf04f209dc17682010556008447881d106521d6c3cd823309663b2c412871d0f6e1c6c773876d02d6012402c801319d232a468284750dc604340234021804212cc034827904ee3b2c41287230df21534155848b14ae031c79e8a31000a018402f81c900da3ad41fe84ae80db1c6c39e838901ee06fa034c02104f209dc76588250e3a1edc38f8f2b0e361cf42a682ed04023b2c02c8ca918fa34144f5803f171e2e8424380d5051e34041fe8cf11e6e158c42686bb0cd21674036806b05a901662e38a790a522dfa021c0e51309008613b8ecb104a1c743db87230dda1c6c3b6854d040200841198043009305ac28d4043801632e45578cb2804309dc76588250e3a1edc39186f90a9a008401283fd0016122c52b8e30804b002c24580c71a661f2c71b4021801632e45c38c9a802f37fc4c28c64802b31bc1cf8c788027146c63e400b802a005c00580130042007c01282ab05860ae413782010086445c0a44043806a0d9489080eb0149009600a80170016004c010801f00e2080c59c81f9004a09d41b380a2804b0c9403882870192177c2aa853d0d5e230a010c2bf00f6000422481d7050e1a6c034808b0bbe06dc4f88880802700540058325002e029c0098241083e009413782c306ca0082012c00b014e005401a80a10026090404e81cd01960a3400b820303ea037c143814f0aaa070417440138016005401a828d064a005c00f82bf00f600040a7828704c21554597802a8017002c155826f05860ae415f8013222e052428b804c8027005400582bf003e020419d80130462039c026834716ce00aa009c0590055003e161810b1491002e00b80150406012413a85df0aaa002c0cd823f09c22a3c00f807901122ce40fc853d001e3dec84b814f002629c42cb400f8aaa13840c986390c66163477b802a8017080c02482751d96077438d872b0016003c1108241167220c40fc81f50bbe00542aa853d0b0202d433f82c7041a0e2a007c04904ea002c00a8017003e009405c820313fe1b343438f7b067a19245b781af0c22003c53883ab0085009613a80150aaa080c14e829b03fa136459f8811222e1b247308f730b1a12dc4ae83b7142e3592005c0150092080c0128241106207e411b81f50aaa020c0e0851f1022002c6cb4083816a19fa012c015040620ec02482751d960774390874b002e007c04189ff004a133c04280b2804b080c41d827506b62e4c07b802511f60482041c83b0aaa177c13a828905362cfc08188c30cae133c2658f730742130c53188270296167a024c0150406005c14380370092020c1b380950482028e0a88650812b0d9c0aa8287040602ac00f83270892445c2a6869b0366077c86d8721051207ec2fe874b0ea60ad402e892f03b20bf42cd88cc8107005c0248287002a00dc1018083003e016c59c88e31ffe01347d6802a81070054143803700fe0bcc071813108921d442dd811109960e8434d8b5c8093005c280801480873bdc0ea401784d609cc138854d03be1c843a58017008600441c681250365010e323820302a20c9c021828921b5010e15a80430246049c564401784d609c400b808306160d3200bc26b0406012404183390482436c139826b002e028a041c01f002a02041d08100809309ac10182730182012400a83a109961ad402681190055012610180c1099d005e00b856c802b012433b82010556005412082210106093c137826d05720b0c2ab802f03c61c6c773809f017617a47d387b1211e16e4109853d12de025205dcd1f160a261446b409581560d6404a886b110a22640e787450525027e1bd80808093005410181f516720904041824f0f62027c13a80bb040607d459c80bd03ce012456f8b9b037201fc00585111562212a05dc015040607d412080ba817b0d9c23240bb95be))) (q (q (ReplayFast.packedGroup 6 0x7c20f802a801b146c012800c805b014c0108015000e20d428d8005005900be0fa8241210900b66648025825633f200cc0050406007c04481f9167203bc00c4021802a001c1ce8005006e0dec1a9820300160e6c62388a7150e1e5c0fa8241064a00941234015813e00540388005000e002c01088930502034c1d08fb907ae02ac0028023104a1c6c39e876d0e56002c28d8cb919d20104687842f06ba14a429583151962009c014cb3910c9009e18e80050406079c01188250e421d4c391871b0e7a002c28d800d197233a40208d0f0252047406282270e7206a406d82cb0dc2095409a82ad05ed00860388023104a1c6c3b680f305da09f4145851b1a0a27ac04083a119d2010468780ab0b9210bc1ae85290ac223742ce866f0e2234040b7818f107500560388023104a1c743db8007000a005c1eb8ff31f7208cc1bd8049139e203c21c8cbe800f001c00a8005004100961cd89908043045409181b2803b1abc45e40158a9a008c0ee87230ed20c8400a8005000e04546bb4015800a001c07c801707ae001400582830926001c00b80050eed001e00383ed000e15340118138800f02c40034013800a002c141818704fd001e0038013000a008c0ee871d0f6e016402782a68027001c00289d702460992003c09f00e2001c091800d8046077438e87b7000a146c02c8cc8800f01c401181dd0e3a1edc02c8012800b001400e801504ee001c01885a30e3609ec1008375001a0f5c1f08143008d00160038005027a003600e801504ee001c2d187230ed209ec00282c315ce138c1bd80d9099a1fbc24c800d0ca5007600a8277000e00c42d1871b04f600140058c0f1886165460183d5002a09dc0038031000a09ec621800b181e1744338801d188202dc03780d9187900760028007002a09dc018827b1886193409f80f4800f005413d800b004200cc08b8025002a09ec0038023104a1c8c3b48277000a0b0c573801d09c5008610080070046209438e87b70e36005413d827701e6001401383f9005203641288021005a34140f98caa805b0fe41eb800b08fa0f2465a84db0b2a32ba010c02101a500a61fb83f9004615340058b7b196e329c68183970aba17445aa8a7e804f001c01188250e3e3cac39087b30e461da438d8ee7002a09ec13b800505860aac51f8ae701a60e5401d801d86f628fc06c885710f21c64006c4831605001e00a827b0016001c08b8033224e001400a8277001a0364076400d802a09ec0058007022e0014202807501ad001e00a8277000a008c412871d0f6e09ec00383f50b5a1a240064007802a09dc0028023104a1c743db87230df209ec2a68059003a337c003805e803b337c06c80071d39005600e83ed000a00bc41287230ed2005400e82c315ce0dec132897509c611cc26684991746317200ec015000a014c6204015802a001401788250e461da42a68320802b001400a820100a637c401f8005001638bc06a82011be200bc412871b0e7a153415f801f015608840d2852b04b60b1c01382a4802b00146ad802f104a1c743db8201170e3472002c00b040200540028029003a00c4022827b06ea045c2a68ae103be1c6c38f8f2b005a2b840188b3d008f002c62b8c110b2a301a022c03100e2002c1428383008a318c633854d008d01162a380710b461c7c7958045008e2cf462940478b461c7c79586751dfe11ec5e8404597aa31841bb8c50803b001446a801c805b002c0168e371d8e1654714402d884e19d43c38eff1c41007600a800b000a00a400e80d3050a0e0c2aa8023104a1c7c795802d008a04946bd40458a9a19d477f847b1ad100b60388d771d820ddc7648eb08053188c2018e1f0509007600288d5003900961eb9126803b002c00a8285002e23b4002c01504020aac002803100a62fe45e0854d004a09ec01b8c6b003a0364631846718ba056c863828b075e315200ecc6b0ce2168c38f8f2b0e421d4c39186f9005215340058c13008a319c1fd81650f920074046808f05fa14a47b888d8804b0014029801500622f040058c13008a30347d883e918aa01547d8831e803b03d44118c68800b00b41458201005a0054069801d000a00942a6802303ba1c7c79587210f661c8c37c871b1dce0aac023802d002a034c00e8005004a008c0ee871f0a9a018c39186f90016001c0698e271aee10940328eb100ab0ff41f940258046077438f8f2b19fa03740928c7d04f634147b384670b0e33dc0ad8cf0800b0074016802507ea00b400a80d30046077439187210f660074012854d0e3e3cac37c871b1dce08041558005008f09ec003803b9bfa01547624005802a00b400e80250402153401181dd0e461be40038004804b33f468084791a0a09ec0928c7c803b005401680d304020b0c155800b004a0364142803b084e034400e403b8a9a008c0ee80470e461be401d8a5714620ff45be40478a9a008c0ee871f1e561c6c0058cb9195227ac63e80d5007625141fe828f19e23cdc2b180670fbe1aec2e2866b00d6046a012c02d051612cc00a802d0402011c012827b00bd01562a680231ece03d433885290a5a160c2c2902d00aa17d202fc68b0046077438f8f2b05720b0c15580770a4e3f0c2c1858500bd015635f805480bf031c2e480930121009600a802d0402011c2598005857e066c768802303ba1c8c37c871b01a6) (ReplayFast.packedGroup 5 0x1f2016c005163500ae4188864804f200c4324025a07a2192011c221167500860028a76803f08842b6401d84422dba00dc00511fd00660028d88802f00146d24015800a375a009c0051a2500460028bf0801f00146cd400d800a345a005c005179d001e15f8007001e007a003c2bf000a007c1008221000e36246eb872d17d9001e1618043220d00160268005010215341eb837b232e001c0ef871d18821edc2e38efb16fd001600880050016004c00a800d04fd005600b801108060ffc0028203002615bc028803500161e5c1a2894900e2005400e80070032445c18684f718c1005e002801100160a0441a82828027004403880168023004c0088007027a227a009c011000e0f5c040837b232e0332008c04d00220904011401180220d1401080370026006c0028203000e002c0f589ff1142219c0128027033d004601080370026006c0028203000e00440058a8706a600ba013c007177a0edc628402580ae0efc40540218026006c002800b04fe0054097802100460c2c042883a804700141018007002201e456f402180260014101800700162a1c1108a290b31006e1d080808027004c00bc3ab010100560028203167204b2009c013000e04f4009800712ea00f40664013802e00547dc8012802b001c00b801b04fa00c4002801100160404015801f047a0b9400a835b058223ea00dc017000a001c005827f01020d1c2aa802b207603c400f83fd06160c3441d8b930f11005e026800500160a0c01b8281000e00440408345030200ac05f8323003e23e400acb4b21b5003600b809710fd001e003800d075a005444a4017819e035a00ac007001a138a003c0070966003401188250e361cac07980050406005400b803301be00040b980fb02fe01e402d801f00e6006c0e283c304420174250820f0f260e9c01c4017801a005c02985ac802f00140068023104a1c743db8021232e005c1108b390049005e0058005002a080c00f801703d627fc15e84ca802f008c41280210156219400a800d0e3a1edc00b820500b2009c2314017a32e008c412871f0a9a005c0698cdf00c6385a010c015000a003401188250e461da42a680070042088459c839d0bc2021a010c37b001600141408203003e2a1c0988d9710fe133c3d488fb01d20b9200ac0b1000e20d4002800d0046209438e87b7002a088459c8021232e009602c80868043001c00a80051672088441a827d001a008c41287230ed215342f080050096021a00ac007106a003400a851b232e008c412871d0f6e016466f401586f60034002800b04062a1c4ba400d800e00540108053005a002c00282811f720f5c006800107fe)) (q (ReplayFast.packedGroup 3 0x1fc07e869b09961d4476d8b5904a62e7c2584005800a080c0f380ab005a04740598007082220ec05585ab015a1e9c86d8739056e07b443e40098156171c0044005800a02aa004c0170022048c0064003800e0b0400181130406005400c827d04ea21fc15e80e905ca002401188fb005d002600386cd0012006c44a4019800e0b04366801e802b001c160883b015603dc2e3800c8017002c0554007800e005400c8651002a039404080190042051c2b34021804e226a00cca39002b02ac01680e5005600c4014802515bd003e13a8ff910ce008400a80190772003a00fc0e1003d00c609d8864800b0014061402f800a) (q (ReplayFast.packedGroup 1 0x1c089808106f6000431083671ef61b3416084d9058a041441d80f70366004c373800f01c20072000c0070006044c0038009000200140eb90b70616) (ReplayFast.packedGroup 0 0x382bf0006445c000800a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31337 : (runProg 6 (evenMask 217) (s31337,get4 s31337 0) p31337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u12 := (R (R (R (R (R Z4948 u22 22) u48 48) u76 76) u86 86) u112 112)
  have u42 := (R (R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106) u112 112)
  have good : Claims4 f s31337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z6108,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1959,(R Z6782 u68 68),Z1959,Z1959⟩,⟨(R u90 Z3006 90),Z7394,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z244,(R (R Z5361 u22 22) u86 86),Z244,Z244⟩,⟨(R u90 (R Z1336 u82 82) 90),Z6234,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u42 Z2152 42),(R Z6901 u82 82),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3222,Z7726,Z3222,Z3222⟩⟩,⟨⟨Z512,Z5758,Z512,Z512⟩,⟨Z1529,Z6490,Z1529,Z1529⟩,⟨(R u42 Z2367 42),(R Z7031 u116 116),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3434⟩,⟨⟨Z709,(R Z5991 u68 68),Z709,Z709⟩,⟨Z1822,(R Z6663 u116 116),Z1822,Z1822⟩,⟨Z2700,(R Z7177 u82 82),Z2700,Z2700⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4890 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z6147,Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z6825 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R Z7465 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5388 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1388,Z6276,Z1388,Z1388⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,⟨(R u127 Z3252 127),(R Z7763 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5807 u48 48) u112 112),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6548,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7064,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3493⟩,⟨⟨(R u15 Z730 15),(R Z6016 u68 68),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1846,(R Z6692 u116 116),Z1846,Z1846⟩,⟨(R u54 (R Z2776 u22 22) 54),(R Z7232 u82 82),(R u54 (R Z2776 u22 22) 54),(R u54 (R Z2776 u22 22) 54)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5091,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z6174 u82 82),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z6845 u68 68) u116 116),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R Z3118 u116 116),Z7639,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z349,Z5587,Z349,Z349⟩,⟨(R u90 Z1433 90),Z6326,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6974,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u63 Z3271 63),(R Z7843 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5857 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u42 Z1723 42),Z6579,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7115 u116 116),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3557⟩,⟨⟨(R u79 Z753 79),Z6050,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1905,(R (R Z6728 u68 68) u116 116),Z1905,Z1905⟩,⟨Z2855,(R Z7256 u82 82),Z2855,Z2855⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5315 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1265 90),(R Z6204 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2135 u97 97),(R Z6874 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3164 127),Z7678,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5668 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,Z6432,Z1490,Z1490⟩,⟨Z2330,Z7000,Z2330,Z2330⟩,Z3325⟩,⟨⟨Z689,(R Z5954 u68 68),Z689,Z689⟩,⟨(R Z1791 u33 33),Z6611,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2608 49),(R Z7142 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3620⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z6082,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u54 Z1930 54),(R (R Z6752 u68 68) u82 82),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2952 113),Z7297,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,Z6120,Z1038,Z1038⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6788 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3025 63),Z7426,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z269,(R (R Z5365 u22 22) u86 86),Z269,Z269⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨(R u42 Z2156 42),(R Z6906 u82 82),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3227 u118 118),Z7737,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5775 u48 48) u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1536,(R Z6522 u116 116),Z1536,Z1536⟩,⟨Z2384,(R Z7042 u82 82),Z2384,Z2384⟩,Z3451⟩,⟨⟨Z713,(R Z5996 u68 68),Z713,Z713⟩,⟨Z1826,Z6672,Z1826,Z1826⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7183 u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4899 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1151 u24 24),Z6152,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2034 40),(R Z6830 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3086,(R Z7483 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1393,(R Z6284 u116 116),Z1393,Z1393⟩,⟨Z2236,(R Z6929 u116 116),Z2236,Z2236⟩,⟨(R u127 Z3256 127),(R Z7788 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z582 12),(R (R Z5813 u48 48) u112 112),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R Z1627 u24 24),Z6555,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2514 49),Z7072,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3500⟩,⟨⟨(R u15 Z741 15),(R Z6026 u68 68),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6706 u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2814 63),(R Z7239 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5125,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6186 u82 82),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2086 42),(R Z6852 u68 68),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3122 u116 116),Z7646,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z374 u24 24),Z5596,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,Z6334,Z1452,Z1452⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6979 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5864 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1754,Z6584,Z1754,Z1754⟩,⟨(R u54 (R u49 Z2546 49) 54),Z7120,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3578⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6062,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1913,(R Z6736 u68 68),Z1913,Z1913⟩,⟨(R u54 (R u40 Z2873 40) 54),(R Z7268 u82 82),(R u54 (R u40 Z2873 40) 54),(R u54 (R u40 Z2873 40) 54)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5341 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1287 u81 81),(R Z6214 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2140 42),(R Z6880 u68 68),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u54 Z3182 54),(R Z7686 u116 116),(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5702 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R Z6439 u116 116),Z1497,Z1497⟩,⟨Z2342,(R Z7006 u116 116),Z2342,Z2342⟩,Z3352⟩,⟨⟨Z693,(R Z5959 u68 68),Z693,Z693⟩,⟨Z1799,(R Z6618 u116 116),Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R Z7149 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨Z934,Z6088,Z934,Z934⟩,⟨(R u54 Z1934 54),(R (R Z6756 u68 68) u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2958 113),Z7349,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4871,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6132,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u40 Z1978 40),(R Z6810 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3050 127),(R Z7441 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z5372 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1362,Z6256,Z1362,Z1362⟩,⟨Z2189,(R Z6911 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3237 63),(R Z7745 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5784 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1545 90),Z6534,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7047 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3458⟩,⟨⟨Z717,(R Z6006 u68 68),Z717,Z717⟩,⟨(R u40 Z1830 40),(R Z6678 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2743 113),(R Z7192 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5075 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),(R Z6158 u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2042 40),(R Z6835 u68 68),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3096,(R Z7609 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u12 Z1404 12),Z6306,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2241,(R Z6943 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3260 127),(R Z7809 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5828 u48 48) u112 112),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R Z1631 u24 24),(R Z6560 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),Z7081,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3536⟩,⟨⟨(R u79 Z745 79),Z6031,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u33 33),(R (R Z6714 u68 68) u82 82),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2837 127),(R Z7244 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5161 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1247,(R Z6194 u82 82),Z1247,Z1247⟩,⟨(R Z2109 u33 33),(R Z6858 u68 68),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3136 63),Z7651,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z406,(R (R Z5613 u48 48) u112 112),Z406,Z406⟩,⟨Z1465,Z6348,Z1465,Z1465⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z660 79),Z5879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1761 u97 97),(R Z6591 u116 116),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2550 49),(R Z7125 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3596⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z6067,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1920 u97 97),(R Z6740 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2921 49),(R (R Z7280 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5350 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1320 90),(R Z6219 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u42 Z2144 42),Z6889,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u54 Z3195 54),(R Z7694 u116 116),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z455,(R (R Z5721 u48 48) u112 112),Z455,Z455⟩,⟨Z1504,Z6460,Z1504,Z1504⟩,⟨Z2347,(R Z7013 u116 116),Z2347,Z2347⟩,Z3372⟩,⟨⟨Z697,(R (R Z5964 u68 68) u82 82),Z697,Z697⟩,⟨(R Z1812 u97 97),Z6628,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2645 u116 116),(R Z7160 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3645⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6092 u116 116),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u54 (R u40 Z1938 40) 54),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u42 Z2977 42),(R Z7359 u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6138,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2022,(R Z6820 u68 68),Z2022,Z2022⟩,⟨(R u127 Z3061 127),Z7453,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,(R (R Z5380 u22 22) u86 86),Z284,Z284⟩,⟨Z1375,Z6264,Z1375,Z1375⟩,⟨Z2217,(R Z6916 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3248 127),Z7758,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),Z5802,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6539,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7052 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465⟩,⟨⟨Z721,(R Z6011 u68 68),Z721,Z721⟩,⟨(R u40 Z1835 40),Z6687,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u54 Z2756 54),(R (R Z7199 u82 82) u116 116),(R u54 Z2756 54),(R u54 Z2756 54)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5079 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1167,Z6167,Z1167,Z1167⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6840 u68 68),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3109,Z7633,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5439 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z6312,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u12 Z2251 12),(R Z6968 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3265 63),Z7836,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5833 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1647 88),Z6570,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z7109,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨(R u79 Z749 79),(R Z6036 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1897 u33 33),(R Z6722 u68 68),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2847 127),(R Z7251 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5187 u48 48) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6199 u82 82),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6869 u68 68),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3153 127),Z7673,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z5643 u48 48) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1479,Z6418,Z1479,Z1479⟩,⟨Z2321,Z6995,Z2321,Z2321⟩,Z3320⟩,⟨⟨Z679,Z5915,Z679,Z679⟩,⟨(R Z1786 u33 33),Z6600,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2594,Z7133,Z2594,Z2594⟩,Z3615⟩,⟨⟨(R u79 Z792 79),Z6072,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1925 40),(R (R Z6745 u68 68) u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2940 113),(R Z7286 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5355 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1327 90),(R (R Z6224 u82 82) u116 116),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u42 Z2148 42),Z6896,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3209,(R Z7709 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R (R Z5743 u48 48) u112 112),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6476,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u42 Z2355 42),Z7026,(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3378⟩,⟨⟨Z705,(R Z5978 u68 68),Z705,Z705⟩,⟨(R Z1817 u97 97),Z6658,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2670 u20 20),Z7166,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3661⟩,⟨⟨(R u84 Z950 84),(R Z6102 u82 82),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1943 54),(R (R Z6776 u68 68) u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u90 Z2995 90),Z7387,(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R (R Z4790 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4845 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z6110,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z1968,(R Z6783 u68 68),Z1968,Z1968⟩,⟨(R u90 Z3009 90),(R Z7396 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z247,(R (R Z5362 u22 22) u86 86),Z247,Z247⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6242,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u42 Z2153 42),(R Z6902 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3224 u118 118),(R Z7727 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5764 u48 48) u112 112),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1530,Z6494,Z1530,Z1530⟩,⟨(R Z2372 u48 48),Z7033,(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3437⟩,⟨⟨Z710,(R Z5992 u68 68),Z710,Z710⟩,⟨(R u40 Z1823 40),(R Z6664 u116 116),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z7179 u82 82),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4894 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z6148,Z1141,Z1141⟩,⟨Z2029,(R (R Z6826 u68 68) u116 116),Z2029,Z2029⟩,⟨Z3073,(R Z7476 u116 116),Z3073,Z3073⟩⟩,⟨⟨Z295,(R (R Z5389 u22 22) u86 86),Z295,Z295⟩,⟨Z1389,Z6278,Z1389,Z1389⟩,⟨Z2229,Z6926,Z2229,Z2229⟩,⟨(R u127 Z3253 127),Z7765,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5808,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6551,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7067,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3495⟩,⟨⟨(R u15 Z731 15),(R (R Z6018 u68 68) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6698,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u54 (R Z2777 u22 22) 54),(R Z7233 u82 82),(R u54 (R Z2777 u22 22) 54),(R u54 (R Z2777 u22 22) 54)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5116,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6176 u82 82),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6847 u68 68),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R Z3119 u116 116),(R Z7640 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z353,Z5589,Z353,Z353⟩,⟨(R u90 (R u84 Z1435 84) 90),Z6328,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u12 Z2262 12),Z6976,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u63 Z3273 63),Z7845,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5858 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1735 u33 33),Z6580,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2543 49),Z7117,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3561⟩,⟨⟨(R u79 Z754 79),Z6054,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1906,(R Z6730 u68 68),Z1906,Z1906⟩,⟨Z2859,(R Z7257 u82 82),Z2859,Z2859⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5316 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1267 90),(R Z6210 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u42 Z2137 42),(R (R Z6875 u68 68) u116 116),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3165 127),(R Z7679 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5683 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,Z6434,Z1494,Z1494⟩,⟨Z2338,Z7001,Z2338,Z2338⟩,Z3326⟩,⟨⟨Z690,(R Z5955 u68 68),Z690,Z690⟩,⟨Z1796,Z6612,Z1796,Z1796⟩,⟨(R u49 Z2609 49),Z7144,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3632⟩,⟨⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z6083,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z1931,(R (R Z6753 u68 68) u82 82),Z1931,Z1931⟩,⟨(R u113 Z2953 113),Z7302,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4864 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z6122,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6789 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3037 63),Z7429,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1343,Z6250,Z1343,Z1343⟩,⟨(R u42 Z2157 42),(R Z6907 u82 82),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3228 u118 118),(R Z7738 u116 116),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5779 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1538 90),(R Z6523 u116 116),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2394,(R Z7043 u82 82),Z2394,Z2394⟩,Z3452⟩,⟨⟨Z714,(R Z5998 u68 68),Z714,Z714⟩,⟨Z1827,Z6674,Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R (R Z7185 u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4900 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),Z6154,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2036 40),(R Z6831 u68 68),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3087,(R Z7487 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1394,Z6290,Z1394,Z1394⟩,⟨Z2237,Z6931,Z2237,Z2237⟩,⟨(R u127 Z3257 127),(R Z7791 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z585 12),Z5823,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1628 u24 24),Z6556,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2515 49),Z7077,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3517⟩,⟨⟨(R u79 Z742 79),(R Z6027 u68 68),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6707 u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7240 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5134 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6188 u82 82),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2090 42),(R (R Z6853 u68 68) u116 116),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3123 u116 116),Z7647,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u88 Z382 88),Z5597,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1453,Z6336,Z1453,Z1453⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6981,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5865 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1757,Z6587,Z1757,Z1757⟩,⟨(R u54 (R u49 Z2547 49) 54),Z7122,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3585⟩,⟨⟨(R u15 Z760 15),Z6063,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z6737 u68 68),Z1917,Z1917⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7269 u82 82) u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5342 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1315 90),(R Z6215 u82 82),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2141 42),(R (R Z6882 u68 68) u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u54 Z3186 54),Z7688,(R u54 Z3186 54),(R u54 Z3186 54)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5703 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,Z6446,Z1499,Z1499⟩,⟨Z2343,Z7008,Z2343,Z2343⟩,Z3353⟩,⟨⟨Z694,(R Z5960 u68 68),Z694,Z694⟩,⟨Z1800,(R Z6619 u116 116),Z1800,Z1800⟩,⟨(R u113 Z2634 113),Z7151,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨Z935,(R Z6089 u116 116),Z935,Z935⟩,⟨(R u40 Z1935 40),(R (R Z6758 u68 68) u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2961,(R Z7350 u116 116),Z2961,Z2961⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4872 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z6134,Z1064,Z1064⟩,⟨Z2015,(R (R Z6815 u68 68) u116 116),Z2015,Z2015⟩,⟨(R u127 Z3051 127),Z7444,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,(R (R Z5373 u22 22) u86 86),Z275,Z275⟩,⟨Z1364,Z6258,Z1364,Z1364⟩,⟨Z2191,(R Z6912 u82 82),Z2191,Z2191⟩,⟨(R u63 Z3239 63),Z7754,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5785 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1550 u86 86),Z6535,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2399 u106 106),(R Z7048 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3460⟩,⟨⟨Z718,(R Z6007 u68 68),Z718,Z718⟩,⟨(R u40 Z1831 40),(R Z6679 u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2744 113),(R Z7193 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5076 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1159 88),(R Z6159 u116 116),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2043 40),(R (R Z6836 u68 68) u116 116),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3100,Z7623,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5415 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u12 Z1413 12),Z6308,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2242,Z6962,Z2242,Z2242⟩,⟨(R u127 Z3261 127),(R Z7812 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z5829,Z618,Z618⟩,⟨(R u88 Z1643 88),Z6566,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2526 113),(R Z7104 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3538⟩,⟨⟨(R u79 Z746 79),Z6032,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u33 33),(R Z6719 u68 68),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u127 Z2840 127),(R (R Z7245 u82 82) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5168 u48 48) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1248,(R Z6195 u82 82),Z1248,Z1248⟩,⟨Z2121,(R Z6859 u68 68),Z2121,Z2121⟩,⟨(R u63 Z3138 63),Z7655,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5621 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,Z6410,Z1470,Z1470⟩,⟨Z2300,(R Z6989 u116 116),Z2300,Z2300⟩,Z3317⟩,⟨⟨Z669,Z5883,Z669,Z669⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6592 u116 116),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2551 49),Z7128,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3602⟩,⟨⟨(R u15 Z766 15),Z6068,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u97 97),(R Z6742 u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u49 Z2927 49),(R Z7282 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5352 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1321 90),(R Z6220 u82 82),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2145 42),Z6890,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3196,Z7696,Z3196,Z3196⟩⟩,⟨⟨Z459,Z5722,Z459,Z459⟩,⟨Z1510,Z6470,Z1510,Z1510⟩,⟨Z2348,Z7015,Z2348,Z2348⟩,Z3373⟩,⟨⟨Z702,(R Z5966 u68 68),Z702,Z702⟩,⟨(R Z1813 u97 97),Z6654,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2664,Z7162,Z2664,Z2664⟩,Z3647⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6098,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u40 Z1939 40),(R (R Z6763 u68 68) u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u42 Z2982 42),Z7361,(R u42 Z2982 42),(R u42 Z2982 42)⟩,(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4879 u48 48) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6139,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),(R Z6821 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),Z7457,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z286,(R (R Z5384 u22 22) u86 86),Z286,Z286⟩,⟨Z1381,Z6270,Z1381,Z1381⟩,⟨Z2218,Z6919,Z2218,Z2218⟩,⟨(R u127 Z3249 127),Z7759,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5803 u48 48) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6540,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7057,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3488⟩,⟨⟨Z722,(R Z6012 u68 68),Z722,Z722⟩,⟨(R u40 Z1836 40),Z6688,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u54 Z2767 54),(R Z7222 u82 82),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112),Z88,Z88⟩,⟨Z1168,Z6168,Z1168,Z1168⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6842 u68 68),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3110,Z7634,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z343 79),Z5452,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1424 90),Z6314,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u12 Z2252 12),Z6971,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3266 63),(R Z7837 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5834 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1649 88),Z6571,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2534 113),Z7110,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3543⟩,⟨⟨(R u79 Z750 79),Z6038,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,(R Z6725 u68 68),Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R Z7252 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3799⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5188 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z6200 u82 82),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6870 u68 68),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3154 127),Z7674,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5647 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1480,Z6426,Z1480,Z1480⟩,⟨Z2326,Z6996,Z2326,Z2326⟩,Z3321⟩,⟨⟨Z683,Z5935,Z683,Z683⟩,⟨(R Z1787 u33 33),Z6607,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u49 Z2597 49),(R Z7134 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6078,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z6747 u68 68),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u113 Z2943 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5358 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1330 90),(R Z6230 u82 82),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u42 Z2149 42),Z6897,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3213,(R Z7720 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5747 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6480,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2358,Z7027,Z2358,Z2358⟩,Z3380⟩,⟨⟨Z706,(R Z5984 u68 68),Z706,Z706⟩,⟨Z1818,Z6659,Z1818,Z1818⟩,⟨(R Z2671 u20 20),(R Z7167 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3663⟩,⟨⟨(R u84 Z951 84),(R Z6103 u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u54 Z1944 54),(R Z6778 u68 68),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u90 Z2998 90),Z7388,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4855 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z6112,Z1023,Z1023⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6784 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),Z7424,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,(R (R Z5363 u22 22) u86 86),Z249,Z249⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6244,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u42 Z2154 42),(R Z6904 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3225 u118 118),(R Z7731 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5765,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u90 Z1532 90),Z6514,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2382,(R Z7035 u116 116),Z2382,Z2382⟩,Z3441⟩,⟨⟨Z711,(R Z5994 u68 68),Z711,Z711⟩,⟨(R u40 Z1824 40),Z6670,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u54 (R u49 Z2705 49) 54),(R Z7180 u82 82),(R u54 (R u49 Z2705 49) 54),(R u54 (R u49 Z2705 49) 54)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z6150,Z1142,Z1142⟩,⟨(R u40 Z2031 40),(R Z6828 u68 68),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3082,Z7479,Z3082,Z3082⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1390,Z6280,Z1390,Z1390⟩,⟨Z2230,Z6927,Z2230,Z2230⟩,⟨(R u127 Z3254 127),(R Z7767 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5811 u48 48) u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6552,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z7070,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3496⟩,⟨⟨(R u15 Z734 15),(R (R Z6019 u68 68) u116 116),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6699,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u54 (R Z2778 u22 22) 54),(R (R Z7235 u82 82) u116 116),(R u54 (R Z2778 u22 22) 54),(R u54 (R Z2778 u22 22) 54)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5118,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6182 u82 82),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R Z6848 u68 68),Z2083,Z2083⟩,⟨Z3120,Z7642,Z3120,Z3120⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z5594 u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u84 Z1438 84),Z6330,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2276,Z6977,Z2276,Z2276⟩,⟨(R u127 Z3291 127),(R Z7847 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5859 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1750,Z6582,Z1750,Z1750⟩,⟨(R u49 Z2544 49),Z7118,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u79 Z755 79),Z6056,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R (R Z6731 u68 68) u82 82),Z1911,Z1911⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z7261 u82 82),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1268 90),(R Z6211 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2138 42),(R Z6877 u68 68),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3166 127),Z7681,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5694 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,Z6436,Z1495,Z1495⟩,⟨Z2339,Z7004,Z2339,Z2339⟩,Z3327⟩,⟨⟨Z691,(R Z5956 u68 68),Z691,Z691⟩,⟨Z1797,Z6615,Z1797,Z1797⟩,⟨(R u49 Z2610 49),Z7147,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6084,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u54 Z1932 54),(R (R Z6754 u68 68) u82 82),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2955 113),(R Z7304 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4868,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6130,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6790 u68 68) u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3045 127),Z7430,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z5370 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1355,Z6254,Z1355,Z1355⟩,⟨(R u42 Z2158 42),(R Z6908 u82 82),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R Z3229 u118 118),Z7740,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z5780,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1539 90),(R Z6524 u116 116),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7044 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3454⟩,⟨⟨Z715,(R Z5999 u68 68),Z715,Z715⟩,⟨Z1828,Z6675,Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z7190 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4903,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z6155,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2037 40),(R Z6833 u68 68),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3091,(R Z7585 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u12 Z1400 12),Z6292,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2238,Z6937,Z2238,Z2238⟩,⟨(R u127 Z3258 127),(R Z7795 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5824 u48 48) u112 112),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1629,(R Z6558 u116 116),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z7078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3521⟩,⟨⟨(R u79 Z743 79),(R Z6028 u68 68),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6708 u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z7242 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5144 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6190 u82 82),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2095,(R Z6855 u68 68),Z2095,Z2095⟩,⟨(R u63 Z3127 63),Z7648,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z393 88),Z5599,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1454,(R Z6338 u116 116),Z1454,Z1454⟩,⟨(R (R Z2292 u76 76) u106 106),Z6982,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5869 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6588,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u54 (R u49 Z2548 49) 54),Z7123,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3591⟩,⟨⟨(R u15 Z761 15),Z6064,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u97 97),(R Z6738 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2912,(R Z7278 u82 82),Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1317 90),(R Z6216 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2142 42),(R Z6884 u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u54 Z3192 54),Z7692,(R u54 Z3192 54),(R u54 Z3192 54)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5704 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨Z2344,Z7011,Z2344,Z2344⟩,Z3357⟩,⟨⟨Z695,(R (R Z5962 u68 68) u82 82),Z695,Z695⟩,⟨Z1808,(R Z6620 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z7158,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨Z936,(R Z6090 u116 116),Z936,Z936⟩,⟨(R u54 (R u40 Z1936 40) 54),(R (R Z6759 u68 68) u82 82),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨Z2965,Z7356,Z2965,Z2965⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1069,Z6135,Z1069,Z1069⟩,⟨Z2016,(R Z6818 u68 68),Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z7445,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z277,(R (R (R (R Z5378 u22 22) u48 48) u86 86) u112 112),Z277,Z277⟩,⟨Z1366,Z6260,Z1366,Z1366⟩,⟨Z2212,(R Z6913 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3242 63),Z7755,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5792 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,Z6536,Z1553,Z1553⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7049 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3463⟩,⟨⟨Z719,(R Z6008 u68 68),Z719,Z719⟩,⟨Z1833,(R Z6680 u116 116),Z1833,Z1833⟩,⟨(R u113 Z2745 113),(R Z7194 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5077 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1161 88),(R Z6160 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2046 40),(R Z6838 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3101,(R Z7624 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5416 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6310,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u42 Z2245 42),Z6966,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3263 127),(R Z7816 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5831,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1645,Z6567,Z1645,Z1645⟩,⟨(R u113 Z2527 113),Z7107,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3539⟩,⟨⟨(R u79 Z747 79),(R Z6034 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u33 33),(R Z6720 u68 68),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u127 Z2841 127),(R Z7247 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3793⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5179 u48 48) u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z6196 u82 82),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2122,(R (R Z6860 u68 68) u116 116),Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R Z7657 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5628 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,Z6414,Z1471,Z1471⟩,⟨Z2313,Z6991,Z2313,Z2313⟩,Z3318⟩,⟨⟨Z671,(R Z5887 u82 82),Z671,Z671⟩,⟨(R (R Z1763 u97 97) u106 106),Z6598,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2575 113),Z7131,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨(R u79 Z786 79),Z6070,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),(R Z6743 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2930 49),(R Z7283 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5353 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1324 90),(R (R Z6222 u82 82) u116 116),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2146 42),Z6891,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u54 Z3197 54),(R Z7702 u116 116),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R (R Z5728 u48 48) u112 112),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1516,Z6472,Z1516,Z1516⟩,⟨(R u42 Z2353 42),Z7022,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3375⟩,⟨⟨Z703,(R Z5968 u68 68),Z703,Z703⟩,⟨(R Z1814 u97 97),Z6655,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2668,Z7163,Z2668,Z2668⟩,Z3649⟩,⟨⟨(R u84 Z948 84),Z6099,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6764 u68 68),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R Z2987 u26 26),Z7372,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R (R Z4788 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4880,Z35,Z35⟩,⟨(R (R Z1074 u81 81) u86 86),Z6140,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),(R Z6823 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7458 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z288,(R (R Z5385 u22 22) u86 86),Z288,Z288⟩,⟨Z1382,Z6272,Z1382,Z1382⟩,⟨Z2219,Z6921,Z2219,Z2219⟩,⟨(R u127 Z3250 127),(R Z7760 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u12 Z573 12),Z5804,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6546,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3489⟩,⟨⟨Z723,(R Z6014 u68 68),Z723,Z723⟩,⟨(R u40 Z1837 40),(R Z6690 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u54 Z2774 54),(R Z7227 u82 82),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5085 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1171,(R Z6170 u82 82),Z1171,Z1171⟩,⟨(R u40 Z2053 40),(R Z6843 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3113,Z7637,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z344 79),Z5453,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,Z6316,Z1427,Z1427⟩,⟨(R u42 Z2256 42),Z6972,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3268 63),Z7839,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5853 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z6572,Z1655,Z1655⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7113,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3553⟩,⟨⟨(R u79 Z751 79),Z6040,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z6726 u68 68),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R Z7253 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3800⟩⟩,⟨⟨⟨Z194,(R (R Z5189 u48 48) u112 112),Z194,Z194⟩,⟨(R u90 Z1262 90),(R Z6202 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6871 u68 68) u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3162 127),(R Z7675 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5649 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,Z6430,Z1481,Z1481⟩,⟨Z2328,Z6997,Z2328,Z2328⟩,Z3322⟩,⟨⟨Z686,(R Z5943 u116 116),Z686,Z686⟩,⟨(R Z1788 u33 33),Z6608,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2598 49),Z7136,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),Z6079,(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u40 Z1928 40),(R (R Z6748 u68 68) u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2946 113),(R Z7289 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1333 90),(R Z6231 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u42 Z2150 42),(R Z6898 u116 116),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3215,Z7723,Z3215,Z3215⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5749 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6482 u116 116),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u42 Z2365 42),(R Z7028 u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3397⟩,⟨⟨Z707,(R Z5986 u68 68),Z707,Z707⟩,⟨(R u40 Z1819 40),Z6660,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2672 u20 20),Z7169,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3665⟩,⟨⟨(R u84 Z952 84),(R Z6104 u82 82),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1955,(R Z6780 u68 68),Z1955,Z1955⟩,⟨Z3002,(R Z7389 u116 116),Z3002,Z3002⟩,(R (R Z4797 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,Z6118,Z1037,Z1037⟩,⟨(R Z1972 u104 104),(R Z6785 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z3024 63),Z7425,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,(R (R Z5364 u22 22) u86 86),Z258,Z258⟩,⟨(R u90 (R Z1340 u82 82) 90),Z6246,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u42 Z2155 42),(R Z6905 u82 82),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3226,Z7736,Z3226,Z3226⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5774,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u90 Z1533 90),(R Z6521 u116 116),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2383,(R Z7041 u82 82),Z2383,Z2383⟩,Z3446⟩,⟨⟨Z712,(R Z5995 u68 68),Z712,Z712⟩,⟨(R u40 Z1825 40),Z6671,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7182 u82 82),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4898 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),Z6151,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2033 40),(R Z6829 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3085,(R Z7480 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z5396 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1392,(R Z6282 u116 116),Z1392,Z1392⟩,⟨Z2235,Z6928,Z2235,Z2235⟩,⟨(R u127 Z3255 127),Z7772,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5812 u48 48) u112 112),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1606,Z6554,Z1606,Z1606⟩,⟨(R u49 Z2510 49),Z7071,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3498⟩,⟨⟨(R u15 Z737 15),(R (R Z6020 u68 68) u116 116),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6700,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R Z2779 u22 22) 54),(R Z7238 u82 82),(R u54 (R Z2779 u22 22) 54),(R u54 (R Z2779 u22 22) 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5123 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6184 u82 82),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u42 Z2084 42),(R Z6851 u68 68),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3121 u116 116),Z7644,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),Z5595,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1447,Z6331,Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u112 112),Z6978,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7850 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5863 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1751,Z6583,Z1751,Z1751⟩,⟨(R u49 Z2545 49),Z7119,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3575⟩,⟨⟨(R u79 Z757 79),Z6058,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z6733 u68 68),Z1912,Z1912⟩,⟨(R u54 (R u40 Z2871 40) 54),(R (R Z7262 u82 82) u116 116),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5340 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1277,(R Z6212 u82 82),Z1277,Z1277⟩,⟨(R u42 Z2139 42),(R (R Z6878 u68 68) u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3177,Z7684,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5698 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R Z6438 u116 116),Z1496,Z1496⟩,⟨Z2340,Z7005,Z2340,Z2340⟩,Z3351⟩,⟨⟨Z692,(R Z5958 u68 68),Z692,Z692⟩,⟨Z1798,Z6616,Z1798,Z1798⟩,⟨(R u113 Z2632 113),Z7148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3635⟩,⟨⟨Z917,Z6087,Z917,Z917⟩,⟨Z1933,(R (R Z6755 u68 68) u82 82),Z1933,Z1933⟩,⟨(R u113 Z2956 113),Z7348,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4870,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6131,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1977,(R Z6808 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z7431 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z5371 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1356,Z6255,Z1356,Z1356⟩,⟨(R u42 Z2160 42),(R Z6909 u82 82),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u63 Z3235 63),Z7743,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5783 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1542,Z6531,Z1542,Z1542⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7045 u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3456⟩,⟨⟨Z716,(R Z6000 u68 68),Z716,Z716⟩,⟨(R u40 Z1829 40),Z6676,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2739 113),(R Z7191 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5073 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),Z6156,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2040 40),(R Z6834 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3094,(R Z7594 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,Z6298,Z1401,Z1401⟩,⟨Z2240,Z6941,Z2240,Z2240⟩,⟨(R u127 Z3259 127),(R Z7805 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u12 Z588 12),Z5825,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1630 u24 24),(R Z6559 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7079 u116 116),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3524⟩,⟨⟨(R u79 Z744 79),Z6030,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1887,(R Z6713 u68 68),Z1887,Z1887⟩,⟨(R u127 Z2834 127),(R Z7243 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5153 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z6191 u82 82),Z1235,Z1235⟩,⟨Z2102,(R Z6857 u68 68),Z2102,Z2102⟩,⟨(R u63 Z3128 63),(R Z7649 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5606,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1464,Z6346,Z1464,Z1464⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6987,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5870 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z6590 u116 116),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2549 49),Z7124,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6066,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1919 u97 97),(R Z6739 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u49 Z2920 49),(R Z7279 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5349 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1318 90),(R Z6218 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2143 42),Z6885,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u54 Z3194 54),Z7693,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5713 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z6456,Z1503,Z1503⟩,⟨Z2345,Z7012,Z2345,Z2345⟩,Z3359⟩,⟨⟨Z696,(R (R Z5963 u68 68) u82 82),Z696,Z696⟩,⟨Z1809,Z6627,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z7159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨Z937,(R Z6091 u116 116),Z937,Z937⟩,⟨(R u40 Z1937 40),(R (R Z6760 u68 68) u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u42 Z2968 42),Z7357,(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R Z4764 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6136,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2019,(R Z6819 u68 68),Z2019,Z2019⟩,⟨(R u127 Z3057 127),(R Z7450 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z282,(R (R Z5379 u22 22) u86 86),Z282,Z282⟩,⟨Z1370,Z6262,Z1370,Z1370⟩,⟨Z2214,(R (R Z6914 u82 82) u116 116),Z2214,Z2214⟩,⟨(R u63 Z3247 63),(R Z7756 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),Z5795,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6538,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,(R (R Z7050 u82 82) u116 116),Z2401,Z2401⟩,Z3464⟩,⟨⟨Z720,(R Z6010 u68 68),Z720,Z720⟩,⟨Z1834,Z6686,Z1834,Z1834⟩,⟨(R Z2750 u118 118),(R Z7197 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5078 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),Z6166,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2049 40),(R Z6839 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3107,(R Z7627 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5417 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1421 90),Z6311,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6967,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3264,Z7833,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5832 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1646 88),Z6568,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z7108,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3540⟩,⟨⟨(R u79 Z748 79),(R Z6035 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u33 33),(R Z6721 u68 68),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u127 Z2846 127),(R Z7249 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5183 u48 48) u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z6198 u82 82),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2125,(R Z6862 u68 68),Z2125,Z2125⟩,⟨(R u127 Z3152 127),Z7662,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z5629,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,Z6416,Z1478,Z1478⟩,⟨Z2318,Z6993,Z2318,Z2318⟩,Z3319⟩,⟨⟨Z677,Z5891,Z677,Z677⟩,⟨Z1765,Z6599,Z1765,Z1765⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),Z7132,(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3614⟩,⟨⟨(R u79 Z787 79),Z6071,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,(R Z6744 u68 68),Z1924,Z1924⟩,⟨(R u49 Z2932 49),(R (R Z7284 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5354 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1326 90),(R (R Z6223 u82 82) u116 116),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u42 Z2147 42),Z6895,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3200,Z7708,Z3200,Z3200⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5739 u48 48) u112 112),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6474,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u42 Z2354 42),(R Z7024 u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3376⟩,⟨⟨Z704,(R Z5970 u68 68),Z704,Z704⟩,⟨(R Z1815 u97 97),Z6656,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2669 u20 20),(R Z7164 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3651⟩,⟨⟨(R u84 Z949 84),Z6100,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u54 Z1941 54),(R Z6774 u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2992,(R Z7374 u116 116),Z2992,Z2992⟩,(R (R Z4789 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4889,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u81 81),Z6146,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2027 u104 104),(R Z6824 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,Z7463,Z3068,Z3068⟩⟩,⟨⟨Z291,(R (R (R (R Z5386 u22 22) u48 48) u86 86) u112 112),Z291,Z291⟩,⟨Z1387,Z6274,Z1387,Z1387⟩,⟨Z2223,Z6922,Z2223,Z2223⟩,⟨(R u127 Z3251 127),Z7762,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u12 Z576 12),Z5805,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6547,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3491⟩,⟨⟨(R u15 Z726 15),(R Z6015 u68 68),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1838,(R Z6691 u116 116),Z1838,Z1838⟩,⟨(R u54 (R Z2775 u22 22) 54),(R Z7228 u82 82),(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5086 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z6172 u82 82),Z1181,Z1181⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6844 u68 68),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3116,Z7638,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5469 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6318,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6973,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u63 Z3269 63),(R Z7841 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z643,Z5854,Z643,Z643⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨Z2541,Z7114,Z2541,Z2541⟩,Z3555⟩,⟨⟨(R u79 Z752 79),Z6042,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1901,(R Z6727 u68 68),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R (R Z7254 u82 82) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5314 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1264 90),(R Z6203 u82 82),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6873 u68 68),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3163 127),Z7677,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5659 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,Z6431,Z1482,Z1482⟩,⟨Z2329,(R Z6998 u116 116),Z2329,Z2329⟩,Z3324⟩,⟨⟨Z688,Z5951,Z688,Z688⟩,⟨(R Z1789 u33 33),Z6610,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2607 49),Z7141,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3619⟩,⟨⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),Z6080,(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨Z1929,(R (R Z6749 u68 68) u82 82),Z1929,Z1929⟩,⟨(R u113 Z2947 113),(R (R Z7291 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5360 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z6232 u82 82),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u42 Z2151 42),Z6900,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3219,(R Z7724 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5757 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1527 90),(R Z6484 u116 116),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u42 Z2366 42),Z7030,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3433⟩,⟨⟨Z708,(R Z5990 u68 68),Z708,Z708⟩,⟨Z1821,(R Z6662 u116 116),Z1821,Z1821⟩,⟨(R Z2673 u20 20),(R Z7171 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3666⟩,⟨⟨(R Z969 u81 81),Z6106,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1957,(R Z6781 u68 68),Z1957,Z1957⟩,⟨(R u90 Z3004 90),Z7391,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4808⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31337 ok31337)
