import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s33200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 900822184887795756) (lf 2214797329) (lf 2214797329)) (node (lf 118211393167559) (lf 972886383981690950) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044872) (lf 118759201898546) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10403029131) (lf 138549404860440) (lf 10403029131) (lf 10403029131)) (node (lf 1351112876580175884) (lf 109963645616186) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 5167996941) (lf 945853783786012680) (lf 5167996941) (lf 5167996941)) (node (lf 70926621024313) (lf 14764802140) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 864770297587499024) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 119861129461846) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995510293) (lf 7305739392490930634764) (lf 51132995510293) (lf 51132995510293)) (lf 1958111)) (node (node (lf 1286173) (lf 12482723864) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 972858889748545556) (lf 68723839311901) (lf 68723839311901)) (node (lf 51132995575837) (lf 7969822192339821985828) (lf 51132995575837) (lf 51132995575837)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 13825065004) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 14094426194) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 8117477220718175928376) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217707533) (lf 1597484) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 9150503900445091135552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 103361072824328) (lf 990904631520952460) (lf 990904631520952460)) (lf 8255135803)) (node (node (lf 46731190509573) (lf 7084369458605781860368) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023607) (lf 12818645087) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191327264458147414166) (lf 118756651761676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1157563659344281792)) (node (node (lf 121506572230805) (lf 1135019264605519896) (lf 121506572230805) (lf 121506572230805)) (node (lf 532543) (lf 105014367158308) (lf 532543) (lf 532543)) (node (lf 778327) (lf 945846088681275428) (lf 778327) (lf 778327)) (lf 3326259))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (node (lf 12282290311) (lf 113261375242286) (lf 12282290311) (lf 12282290311)) (node (lf 7047028745) (lf 666609712007053320) (lf 7047028745) (lf 7047028745)) (node (lf 2056435) (lf 8117477222917199183932) (lf 2056435) (lf 2056435))) (node (node (lf 702640716170477700) (lf 12886237248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 13422461000) (lf 12282388627) (lf 12282388627)) (node (lf 7583948873) (lf 6051198665889813790732) (lf 7583948873) (lf 7583948873)) (lf 1711436586065559612)) (node (node (lf 5838921751) (lf 9664364560) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 122610042732552) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601495359512) (lf 7969795161945964691476) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3457291)) (node (node (lf 8117414157133615939724) (lf 7084369465202851627036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 909832140035276850) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 103365233573926) (lf 1990887) (lf 1990887)) (lf 3473729))) (node (node (node (lf 891803995751956615) (lf 864780748316999696) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 102816082649227) (lf 9150503894947532996662) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 882795691481792520) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023543) (lf 990899677141106756) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1597524) (lf 13892706443) (lf 13892706443)) (node (lf 1466517) (lf 136353133035596) (lf 1466517) (lf 1466517)) (node (lf 133605361377491) (lf 8117306059743079727116) (lf 133605361377491) (lf 133605361377491)) (lf 974959)) (node (node (lf 1269787) (lf 109955994976280) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 1004413776973873164) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 945837292588253204) (lf 138003407855819) (lf 138003407855819)) (lf 3440925)) (node (node (lf 1564833) (lf 9298059818845317169180) (lf 1564833) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 12819333180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 8117414162626811232298) (lf 1892455) (lf 1892455)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 1116994970222805036) (lf 12953329821) (lf 12953329821)) (node (lf 118210990497927) (lf 13288333382) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 7453331383668640809016) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 89620667334684) (lf 13624270987) (lf 13624270987)) (node (lf 11142112669538808283150) (lf 113262180548666) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6241755205) (lf 11945787400) (lf 6241755205) (lf 6241755205)) (lf 113643749955258445145505848)) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 131956025983066) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 7231970430594467725324) (lf 48934106587207) (lf 48934106587207)) (lf 8658067577)) (node (node (lf 33537319477269) (lf 918839882200645656) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559227) (lf 81370840555540) (lf 12953559227) (lf 12953559227)) (node (lf 105181121517887267174711324) (lf 103365099356196) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 1315106069256880132) (lf 14630469676) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4899528713) (lf 118760074444888) (lf 4899528713) (lf 4899528713)) (node (lf 16040911055) (lf 118759604551736) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 11678277678) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581201) (lf 1116998268757901376) (lf 1581201) (lf 1581201)) (node (lf 131405532717255) (lf 107759119400968) (lf 131405532717255) (lf 131405532717255)) (lf 16980598971)) (node (node (lf 10182981044251920580612) (lf 9150422809263519252496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1405189058732695606) (lf 122605478772744) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777753) (lf 6789140490831622602772) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 88521223348365) (lf 136347495596056) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 14966620196) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 11006705700) (lf 1827023) (lf 1827023)) (lf 3277113))) (node (node (node (lf 882795696851353733) (lf 3383707) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8486322024707295297670) (lf 136351119769646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 882782497342062600) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880243) (lf 972880880585080892) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 13423370312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816619585683) (lf 119860189937736) (lf 102816619585683) (lf 102816619585683)) (node (lf 5167980561) (lf 6789068428839538032652) (lf 5167980561) (lf 5167980561)) (lf 139105067049149)) (node (node (lf 14429642887) (lf 131951059927056) (lf 14429642887) (lf 14429642887)) (node (lf 67624059232307) (lf 778248) (lf 67624059232307) (lf 67624059232307)) (node (lf 16644776150) (lf 101165002326036) (lf 16644776150) (lf 16644776150)) (lf 3457297)) (node (node (lf 270351) (lf 7379535384781250838556) (lf 270351) (lf 270351)) (node (lf 565315) (lf 1004410481391730744) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 115459861659686) (lf 1925315) (lf 1925315)) (lf 3178821))) (node (node (node (lf 9739988966106397196292) (lf 9663963152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199679471754) (lf 117659958689846) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 90166933094408) (lf 129206375243915) (lf 129206375243915)) (node (lf 16712130803) (lf 972886378143219782) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 14631067738) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515685) (lf 117661569302606) (lf 1515685) (lf 1515685)) (node (lf 981902380672499858) (lf 7969741114352389636108) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105595)) (node (node (lf 6107144219) (lf 119852807585816) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 105012756545548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 120956211920916) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359007)) (node (node (lf 1564827) (lf 117658213859356) (lf 1564827) (lf 1564827)) (node (lf 125907571875973) (lf 972885278027612228) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 107763548586026) (lf 6912794663) (lf 6912794663)) (lf 3162451)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 12885426220) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 13557555274) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 103366441533496) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 100066497314860) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 990893079265738760) (lf 121509793849541) (lf 121509793849541)) (lf 17249018041)) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 138554572243056) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 103363488743436) (lf 135804250415315) (lf 135804250415315)) (lf 8658034753)) (node (node (lf 51131384569869) (lf 918844280247222296) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 1004400584444756004) (lf 16980091067) (lf 16980091067)) (node (lf 139103053652125) (lf 8117450188125295378468) (lf 139103053652125) (lf 139103053652125)) (lf 3408175))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1117024657037197356) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 120953259155548) (lf 5973286981) (lf 5973286981)) (node (lf 1974385) (lf 7969876248729490063420) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098436) (lf 1135007172595253302) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 13288128520) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846250171)) (node (node (lf 10537312389) (lf 7600977371862391160848) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 122607492284424) (lf 1515703) (lf 1515703)) (node (lf 66526426882121) (lf 7969732111551181389844) (lf 66526426882121) (lf 66526426882121)) (lf 3318163)) (node (node (lf 121508719763613) (lf 16107044888) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 12819152934) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 93469628776486) (lf 942183) (lf 942183)) (lf 3391803))) (node (node (node (lf 2617319431) (lf 89619861889040) (lf 2617319431) (lf 2617319431)) (node (lf 1515685) (lf 8855274924974350483510) (lf 1515685) (lf 1515685)) (node (lf 14497161412) (lf 738671705165299720) (lf 14497161412) (lf 14497161412)) (node (lf 16980582643) (lf 7969885260326791331908) (lf 16980582643) (lf 16980582643))) (node (node (lf 5301739535) (lf 1080976071694614604) (lf 5301739535) (lf 5301739535)) (node (lf 12685090995) (lf 113263388508236) (lf 12685090995) (lf 12685090995)) (node (lf 1513252360850833424) (lf 81373255860236) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 16980353213)) (node (node (lf 31337759301641) (lf 819740897712504856) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665754) (lf 860277698176778252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 103364025614356) (lf 1794139) (lf 1794139)) (lf 3277077)) (node (node (lf 778267) (lf 9297996768450533867548) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 972882535221231672) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 6789203553321033809962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661))) (node (node (node (lf 9740205143287027277828) (lf 1134996725959720976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8633913991695749628042) (lf 138550679928886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 846770192460890120) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880279) (lf 118760812511306) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731785) (lf 16107044899) (lf 2214731785) (lf 2214731785)) (node (lf 1548437) (lf 138552290541646) (lf 1548437) (lf 1548437)) (node (lf 48933972369477) (lf 6936741460621285212172) (lf 48933972369477) (lf 48933972369477)) (lf 2105535)) (node (node (lf 12550643867) (lf 900815587817930776) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026797) (lf 14966423564) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 6936741473815424745508) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 1826967) (lf 138548935098396) (lf 1826967) (lf 1826967)) (node (lf 8412634141899923931268) (lf 107759119622212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 118758665027626) (lf 16577781927) (lf 16577781927)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 13422362668) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 1004421478253002834) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 107764488110136) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957888523) (lf 117658683621420) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040452263) (lf 7527172407557188288576) (lf 16040452263) (lf 16040452263)) (node (lf 120960038027460) (lf 891816085010481160) (lf 120960038027460) (lf 120960038027460)) (lf 8389615707)) (node (node (lf 7748434236364146507923) (lf 9664036880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 105015709261880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 111060070252556) (lf 135804250415255) (lf 135804250415255)) (lf 17249050817)) (node (node (lf 85837127663781805736280076) (lf 1117002666804314136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 1004413778584485924) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763637916) (lf 108862657576996) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 864786791604420654) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 852031) (lf 48933166948361) (lf 48933166948361)) (node (lf 17181843694) (lf 7453376421863937851452) (lf 17181843694) (lf 17181843694))) (node (node (lf 86321394720901) (lf 1135009371618508858) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357227327522) (lf 112163608428616) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8781650092016033906830) (lf 118754235842568) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1711438235534573660)) (node (node (lf 1677910023) (lf 112159850332176) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 108864469516296) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 6789167512429386874900) (lf 48933972287513) (lf 48933972287513)) (lf 3227913)) (node (node (lf 121508719730829) (lf 918820090991181852) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601568) (lf 909832139498405930) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 101166210285606) (lf 1925349) (lf 1925349)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 9298023804341949300790) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 882786895388639240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2072825) (lf 945863680867319876) (lf 2072825) (lf 2072825))) (node (node (lf 9731956875) (lf 13826023502) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 117661435084876) (lf 12685041813) (lf 12685041813)) (node (lf 102157552558725185994768402) (lf 6936714439023520940044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1056863)) (node (node (lf 48932092846089) (lf 1134992876326060056) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 1004400582834143244) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 107762072190996) (lf 121510733439179) (lf 121510733439179)) (lf 3473689)) (node (node (lf 86441664369572614215221262) (lf 105563585773596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 14966784056) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7969822195638356869162) (lf 6778560549) (lf 6778560549)) (lf 3293511))) (node (node (node (lf 2885902347) (lf 105564055535640) (lf 2885902347) (lf 2885902347)) (node (lf 33538124849165) (lf 8043645209526441345082) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478159274122) (lf 11408850952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577650871) (lf 120960372670546) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 16644595832) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796967) (lf 14630469716) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 6936777489418304241676) (lf 46734814781461) (lf 46734814781461)) (lf 2056383)) (node (node (lf 12550627467) (lf 927841584031383576) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860077) (lf 891794096455729172) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605901) (lf 97867541135396) (lf 68725718605901) (lf 68725718605901)) (lf 3260709)) (node (node (lf 1318945) (lf 900819985864507436) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 14966882372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 107764085456946) (lf 66528037642341) (lf 66528037642341)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 918836583665713196) (lf 4362346521) (lf 4362346521)) (node (lf 127007486189767) (lf 972886377539240006) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028488) (lf 11946229810) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476770955) (lf 89620667007004) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9298059835337991585850) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 972875381952888840) (lf 51132458688581) (lf 51132458688581)) (lf 66527500640313)) (node (node (lf 5570207763) (lf 900799095143333904) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 131955757547606) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731908) (lf 7969822179145682452492) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1958079)) (node (node (lf 15944730714125) (lf 1116994970222805016) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 1004421474092253204) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718556701) (lf 101166076067876) (lf 68725718556701) (lf 68725718556701)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 1315075282931302404) (lf 688172) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 40136939708425) (lf 14093639762) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 111063023042616) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957888517) (lf 131952334995500) (lf 24740957888517) (lf 24740957888517)) (node (lf 1581231) (lf 9298077853035035983936) (lf 1581231) (lf 1581231)) (node (lf 120960037978252) (lf 12616957960) (lf 120960037978252) (lf 120960037978252)) (lf 16980599027)) (node (node (lf 10182728842672787832836) (lf 100065222246416) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 1564767) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571222) (lf 120955675049996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 103914386186381) (lf 113255335444504) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 11006369828) (lf 516155) (lf 516155)) (node (lf 778319) (lf 115459727441956) (lf 778319) (lf 778319)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 11677630510) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 738667307118723080) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990867) (lf 111063291478076) (lf 1990867) (lf 1990867))) (node (node (lf 7526974222789667537028) (lf 1080969474624847936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16308953267) (lf 1117002666804412488) (lf 16308953267) (lf 16308953267)) (node (lf 5302198289) (lf 6124985642184786214924) (lf 5302198289) (lf 5302198289)) (lf 1711438235534327868)) (node (node (lf 12282159251) (lf 117657408552976) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 12818645000) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 6936804515414115024916) (lf 136903762043081) (lf 136903762043081)) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559289) (lf 972875382422962226) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 107763280150566) (lf 1892547) (lf 1892547)) (lf 3506497))) (node (node (node (lf 13745036271623) (lf 918823943845543952) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167055019) (lf 9298077847537477845046) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 891802890870751240) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121147479) (lf 120959433146436) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 138549404860500) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 138552156323916) (lf 12685090965) (lf 12685090965)) (node (lf 120410953375891) (lf 738667311682322444) (lf 120410953375891) (lf 120410953375891)) (lf 974943)) (node (node (lf 1946378259) (lf 112155286667288) (lf 1946378259) (lf 1946378259)) (node (lf 138001260044443) (lf 1004418175020449804) (lf 138001260044443) (lf 138001260044443)) (node (lf 120410684874907) (lf 8117540251321749930004) (lf 120410684874907) (lf 120410684874907)) (lf 3473693)) (node (node (lf 1826977) (lf 112160655638556) (lf 1826977) (lf 1826977)) (node (lf 97926681115943859833552900) (lf 14966816828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 846770195413827626) (lf 7449944167) (lf 7449944167)) (lf 3244369)))) (node (node (node (node (lf 286727) (lf 3162467) (lf 286727) (lf 286727)) (node (lf 12953329809) (lf 900825483422728236) (lf 12953329809) (lf 12953329809)) (node (lf 127007083520135) (lf 14966898758) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943787) (lf 7969840217733447778360) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 981874339434151964) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594852390) (lf 12482936890) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167947789) (lf 846777889042399240) (lf 5167947789) (lf 5167947789)) (lf 16712130777)) (node (node (lf 12013707411) (lf 7084252365015470014480) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 136354072559706) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 7969840193544191967244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658067569)) (node (node (lf 33537050976269) (lf 105558753935384) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 12819005460) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766861) (lf 7305793448880598712356) (lf 139103053766861) (lf 139103053766861)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 1351813) (lf 16107044908) (lf 1351813) (lf 1351813)) (node (lf 57730333745223) (lf 122610042863704) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 120958627840056) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 864791194952532022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1974465) (lf 117660629778496) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 13153894408) (lf 113813078204559) (lf 113813078204559)) (lf 16846315739)) (node (node (lf 10182981046450943836164) (lf 105562780467216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058262908952) (lf 105014366601224) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 48934106603593) (lf 6936714443421567451156) (lf 48934106603593) (lf 48934106603593)) (lf 3227907)) (node (node (lf 121506840682645) (lf 14362001432) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 765703202493775910) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 6567806593440074252326) (lf 843877) (lf 843877)) (lf 3309881))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 1368229) (lf 138550143057966) (lf 1368229) (lf 1368229)) (node (lf 13490503876) (lf 972854491231649800) (lf 13490503876) (lf 13490503876)) (node (lf 16846315731) (lf 118759872987196) (lf 16846315731) (lf 16846315731))) (node (node (lf 918820095555379332) (lf 1080973872671359048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 133603213631667) (lf 131954818023496) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583932433) (lf 7748299120674179547148) (lf 7583932433) (lf 7583932433)) (lf 17249050845)) (node (node (lf 14429905047) (lf 136349106503696) (lf 14429905047) (lf 14429905047)) (node (lf 33539064422427) (lf 1826824) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006221000) (lf 7231970434992514236436) (lf 136354006221000) (lf 136354006221000)) (lf 3490065)) (node (node (lf 778273) (lf 7527109337371195686940) (lf 778273) (lf 778273)) (node (lf 581699) (lf 1004411580903374904) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 118758396592166) (lf 1925283) (lf 1925283)) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064422562) (lf 119858981978166) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 11006148616) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130791) (lf 118760544075846) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 14631329882) (lf 1187857) (lf 1187857)) (node (lf 1515669) (lf 119860592590926) (lf 1515669) (lf 1515669)) (node (lf 1089988771729391762) (lf 747674510937079820) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2105591)) (node (node (lf 6107389979) (lf 360472) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 9395757068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 9932963860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408159)) (node (node (lf 1826971) (lf 119857237147676) (lf 1826971) (lf 1826971)) (node (lf 125907840311429) (lf 1004421477313478724) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 108863060230186) (lf 16040911047) (lf 16040911047)) (lf 3227987)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 1080969471201902636) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 13556768842) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126030764498567338) (lf 7748515317645549535288) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 105564055535660) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 131953878499386) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 101162049536008) (lf 112713566560397) (lf 112713566560397)) (lf 16711884985)) (node (node (lf 12013756563) (lf 864770297587662864) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 107761535320076) (lf 119311441748119) (lf 119311441748119)) (lf 8657969217)) (node (node (lf 85835946946058649289785356) (lf 109956800512024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 1004403882979688484) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297944780) (lf 882795693897973796) (lf 138553297944780) (lf 138553297944780)) (lf 3440943))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199943) (lf 1135043453861691436) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028805) (lf 14765514844) (lf 7047028805) (lf 7047028805)) (node (lf 7584211049) (lf 8117450201319434911804) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321394720907) (lf 864793393975787578) (lf 86321394720907) (lf 86321394720907)) (node (lf 32439284424723) (lf 138551351017536) (lf 32439284424723) (lf 32439284424723)) (node (lf 999912930287337614) (lf 13556596744) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846119099)) (node (node (lf 85771907383428) (lf 918813494458548240) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622839) (lf 122607894986760) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 8117306064141126238228) (lf 48934106505241) (lf 48934106505241)) (lf 3350935)) (node (node (lf 103914386137229) (lf 16643981336) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 14966636582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 97867675353126) (lf 942187) (lf 942187)) (lf 3473723))) (node (node (node (lf 4764803079) (lf 1335363) (lf 4764803079) (lf 4764803079)) (node (lf 12349391012) (lf 7527136373262611120182) (lf 12349391012) (lf 12349391012)) (node (lf 1663051) (lf 765693303332175880) (lf 1663051) (lf 1663051)) (node (lf 2040051) (lf 891820485338775620) (lf 2040051) (lf 2040051))) (node (node (lf 3154239499) (lf 1135019267223158860) (lf 3154239499) (lf 3154239499)) (node (lf 12416606357) (lf 963882476215369804) (lf 12416606357) (lf 12416606357)) (node (lf 1728595) (lf 6125057699778824273932) (lf 1728595) (lf 1728595)) (lf 1153060609606779068)) (node (node (lf 31337759285257) (lf 864776894657298456) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 1004392886252634124) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 7969876226739257507860) (lf 51133398278219) (lf 51133398278219)) (lf 3293461)) (node (node (lf 188431) (lf 7379562406379015110684) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 1004421476508172344) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6936777505910978658346) (lf 1876069) (lf 1876069)) (lf 3162439))) (node (node (node (lf 1138699) (lf 89620666875928) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 7379562422871689527354) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 882798990016725000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880247) (lf 13556842570) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 16107462768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1351829) (lf 981902372551442516) (lf 1351829) (lf 1351829)) (node (lf 48933972369429) (lf 7969759128750899150860) (lf 48933972369429) (lf 48933972369429)) (lf 2056439)) (node (node (lf 14698127515) (lf 11677319192) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026781) (lf 860280997248581652) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 7969759141945038684196) (lf 51133398294605) (lf 51133398294605)) (lf 3178789)) (node (node (lf 1564815) (lf 9150666010240467468316) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 13153894463) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 120957688315946) (lf 15503777959) (lf 15503777959)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 1117002666804314156) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 990907373118521426) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 8117459206319666413624) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 119857706909740) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 109964048269376) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 945859281344233480) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389615675)) (node (node (lf 1220629) (lf 7527055287578597376016) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 105015977697340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 115458116829196) (lf 135804116164807) (lf 135804116164807)) (lf 17249018097)) (node (node (lf 85837127663780156267462668) (lf 963882476215304216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 1004418176631062564) (lf 16980091037) (lf 16980091037)) (node (lf 138553297830044) (lf 909817291662245924) (lf 138553297830044) (lf 138553297830044)) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 105564793733166) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1564776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990771) (lf 8117459208518689669180) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787525) (lf 927847087293972544) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289920813158002606098) (lf 9150503904843137646664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5302231113) (lf 14496235528) (lf 5302231113) (lf 5302231113)) (lf 1711438235534573628)) (node (node (lf 3691192343) (lf 7896134284241535614992) (lf 3691192343) (lf 3691192343)) (node (lf 1581241) (lf 111063492804616) (lf 1581241) (lf 1581241)) (node (lf 66526426865689) (lf 6936741465019331723284) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 6936696433977169445004) (lf 10469343260) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705568800) (lf 972870984376451114) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 7231970444888118886438) (lf 1990885) (lf 1990885)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 89619861700624) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 7527172402059630149686) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233316286277107722) (lf 990873288056143880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2040037) (lf 115461874925636) (lf 2040037) (lf 2040037))) (node (node (lf 9731956871) (lf 1135020366734786638) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 9150548943038434689100) (lf 1548467) (lf 1548467)) (node (lf 102158438002440724053245970) (lf 7231862344203410636812) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007735)) (node (node (lf 84628054144109948558278664) (lf 100059182366744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399583387) (lf 1004403881369075724) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 8117459186528457113620) (lf 138003542139091) (lf 138003542139091)) (lf 3490073)) (node (node (lf 1319067) (lf 9150449837458353291292) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 1004413780195098684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876165) (lf 8117396148228301717546) (lf 1876165) (lf 1876165)) (lf 3342663))) (node (node (node (lf 5033517067) (lf 10939432984) (lf 5033517067) (lf 5033517067)) (node (lf 11068316684945203691532) (lf 105565599039546) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 846774590507466760) (lf 1679437) (lf 1679437)) (node (lf 9150697582724241866934) (lf 14093713490) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 16107044948) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133264076869) (lf 97865930522636) (lf 51133264076869) (lf 51133264076869)) (lf 2023663)) (node (node (lf 14698111115) (lf 12214255640) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860061) (lf 909832138022010900) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 6936804524210208047140) (lf 51133398229021) (lf 51133398229021)) (lf 3309861)) (node (node (lf 2214830105) (lf 100061195714604) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 909835989198389318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 891810589734125618) (lf 66528037642313) (lf 66528037642313)) (lf 3293529))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 102260219002924) (lf 4362346513) (lf 4362346513)) (node (lf 113812943986823) (lf 108858631249990) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925227) (lf 7231970454783723536440) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 25841409253391) (lf 112162668904506) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 990889780730806280) (lf 42336231399437) (lf 42336231399437)) (lf 13872528070710259417144)) (node (node (lf 5570453523) (lf 79170474541072) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 136353804124246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544200349672429617172) (lf 8117396131735627300876) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 9445859000902036996286)) (node (node (lf 33537051025429) (lf 1135009369000722456) (lf 33537051025429) (lf 33537051025429)) (node (lf 11658900736126696767532) (lf 990873288258060308) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 68725718491165) (lf 7969840206738331500580) (lf 68725718491165) (lf 68725718491165)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1315106069726666786) (lf 136347495596076) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 5973286983) (lf 14966997074) (lf 5973286983) (lf 5973286983)) (node (lf 16040943823) (lf 8117513249515194957880) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 136350381572140) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433745) (lf 113262583201856) (lf 1433745) (lf 1433745)) (node (lf 1695823) (lf 891820483057057800) (lf 1695823) (lf 1695823)) (lf 16980599019)) (node (node (lf 83418980732527781374738436) (lf 9150404794865009737744) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 105012755791880) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002144061472918) (lf 9396092940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3187075)) (node (node (lf 121506572230797) (lf 13825064984) (lf 121506572230797) (lf 121506572230797)) (node (lf 516151) (lf 12819136548) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 118758262374436) (lf 1827035) (lf 1827035)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 15503515783) (lf 117659421818926) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125765) (lf 828739301008310280) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990835) (lf 115461338054716) (lf 1990835) (lf 1990835))) (node (node (lf 918813498284261508) (lf 1135012670153392192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 117661166649416) (lf 12550824083) (lf 12550824083)) (node (lf 7583948817) (lf 6272559594774731063308) (lf 7583948817) (lf 7583948817)) (lf 16980599005)) (node (node (lf 14429642899) (lf 119856431841296) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 6980100104) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354006221000) (lf 7231952420594004721684) (lf 136354006221000) (lf 136354006221000)) (lf 3244301)) (node (node (lf 8117414157133615890572) (lf 9150404801462079504412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17248559265) (lf 12819251250) (lf 17248559265) (lf 17248559265)) (node (lf 1892515) (lf 108862791794726) (lf 1892515) (lf 1892515)) (lf 3522881))) (node (node (node (lf 13745036271621) (lf 963859940119330832) (lf 13745036271621) (lf 13745036271621)) (node (lf 129204361715851) (lf 113261912113206) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314784459) (lf 945846087204503560) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 13154189380) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 14362632278) (lf 13892706439) (lf 13892706439)) (node (lf 1548473) (lf 981897974504915022) (lf 1548473) (lf 1548473)) (node (lf 133605092909203) (lf 90169349013516) (lf 133605092909203) (lf 133605092909203)) (lf 909407)) (node (node (lf 1946378251) (lf 113254932512792) (lf 1946378251) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 972854491702034444) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407790235) (lf 118757188632596) (lf 138003407790235) (lf 138003407790235)) (lf 3490077)) (node (node (lf 1269911) (lf 113260167282716) (lf 1269911) (lf 1269911)) (node (lf 125907840344261) (lf 891820484734795844) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 103365502009386) (lf 7047274567) (lf 7047274567)) (lf 3260753)))) (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 105563922071696) (lf 918839882200645676) (lf 105563922071696) (lf 105563922071696)) (node (lf 127008023109831) (lf 1004418179181199434) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 8117414170323392626744) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 1116994970223018042) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241755149) (lf 882806686598234120) (lf 6241755149) (lf 6241755149)) (lf 16712130745)) (node (node (lf 14161191059) (lf 702640712344371216) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 138553095848026) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215052822) (lf 8117414146134136815628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067521)) (node (node (lf 51129237020685) (lf 12885426200) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 9932890132) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510733389981) (lf 7748515306650433257508) (lf 121510733389981) (lf 121510733389981)) (lf 3506477))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 1876133) (lf 16643981356) (lf 1876133) (lf 1876133)) (node (lf 48933166964745) (lf 14496292952) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040714415) (lf 12348883000) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017453136398098442) (lf 963870386754863158) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1974417) (lf 119859653066816) (lf 1974417) (lf 1974417)) (node (lf 131405532717199) (lf 972886377069330440) (lf 131405532717199) (lf 131405532717199)) (lf 16846315707)) (node (node (lf 10182981046451145187332) (lf 9150449830861283524624) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405189058732695576) (lf 122606552645640) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 66526426882133) (lf 7231862348601457147924) (lf 66526426882133) (lf 66526426882133)) (lf 3285391)) (node (node (lf 103914654638221) (lf 1117010363385823256) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 1004403883113906214) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 6789167522324991524902) (lf 942181) (lf 942181)) (lf 3326265))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 12416508069) (lf 837769591886659638) (lf 12416508069) (lf 12416508069)) (node (lf 118760746303684) (lf 76972793364488) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846315699) (lf 120958896275516) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 136352864600136) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583899665) (lf 7969660049559096819724) (lf 7583899665) (lf 7583899665)) (lf 17249050813)) (node (node (lf 963870385950048390) (lf 138548129792016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67624059232299) (lf 860268902083624972) (lf 67624059232299) (lf 67624059232299)) (node (lf 136354006221000) (lf 7969840197942238478356) (lf 136354006221000) (lf 136354006221000)) (lf 3178773)) (node (node (lf 221207) (lf 102265050841116) (lf 221207) (lf 221207)) (node (lf 614467) (lf 1004413779926663224) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 120957419880486) (lf 1990851) (lf 1990851)) (lf 3260741))) (node (node (node (lf 9740205143286557491204) (lf 1116982327450206224) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 131953610063926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 11140382728) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712130775) (lf 120959567364166) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973577) (lf 1117012565295038554) (lf 1140973577) (lf 1140973577)) (node (lf 12684927125) (lf 131955220676686) (lf 12684927125) (lf 12684927125)) (node (lf 1089990970752647314) (lf 91268860657676) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2105583)) (node (node (lf 10537361555) (lf 136347495268376) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 12818939916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 91270471270436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 1237135) (lf 131951865233436) (lf 1237135) (lf 1237135)) (node (lf 1026932878649893058) (lf 990899676537126980) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 111062083518506) (lf 16040911015) (lf 16040911015)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 1116998268757737516) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 14966931530) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 7969876246530466807864) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 113260637044780) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849485) (lf 12348489736) (lf 121509793849485) (lf 121509793849485)) (lf 1153058410315055288)) (node (node (lf 14161240211) (lf 918813493921415184) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 105014769737770) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 108861046964236) (lf 135804250415303) (lf 135804250415303)) (lf 17249050873)) (node (node (lf 85837127537679366701088780) (lf 963880277192015896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 882810541331480612) (lf 12953559197) (lf 12953559197)) (node (lf 121510666272924) (lf 107763145932836) (lf 121510666272924) (lf 121510666272924)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 100067235512366) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 14764728412) (lf 4899512329) (lf 4899512329)) (node (lf 8657969257) (lf 882808888037507132) (lf 8657969257) (lf 8657969257))) (node (node (lf 112709673787531) (lf 12483584058) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878470707) (lf 9298276011418640646208) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998050958) (lf 14093533192) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 9298289549712696230074)) (node (node (lf 1237015) (lf 7896125277042280857616) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 107758515421192) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 90169885884436) (lf 66526426882073) (lf 66526426882073)) (lf 3178761)) (node (node (lf 121506572181645) (lf 16912449560) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 801734198536060970) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 6936804525309719674918) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491))) (node (node (node (lf 4765048839) (lf 138549404860483) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 864791189650931766) (lf 1400875) (lf 1400875)) (node (lf 58829040082955) (lf 828743699054886920) (lf 58829040082955) (lf 58829040082955)) (node (lf 2072819) (lf 108864805060676) (lf 2072819) (lf 2072819))) (node (node (lf 3154239495) (lf 981897979403911246) (lf 3154239495) (lf 3154239495)) (node (lf 1515699) (lf 981896874993287244) (lf 1515699) (lf 1515699)) (node (lf 50033618231379) (lf 6272631652368769122316) (lf 50033618231379) (lf 50033618231379)) (lf 1056891)) (node (node (lf 48929945329673) (lf 10469212184) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 860280996711710732) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 8117450179329202356244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229)) (node (node (lf 778263) (lf 7527136358968959959068) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 12819300408) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 97867943788586) (lf 7047258181) (lf 7047258181)) (lf 3211591))) (node (node (node (lf 2885787659) (lf 10939105304) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 7527136375461634375738) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 972870983906312200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781975) (lf 118761349382226) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 16107044931) (lf 9731956877) (lf 9731956877)) (node (lf 846777896962130068) (lf 14362001492) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 51132995625029) (lf 8117333081340843999244) (lf 51132995625029) (lf 51132995625029)) (lf 2056431)) (node (node (lf 12550627475) (lf 1116988373152940056) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 860288693830090772) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 8117333094534983532580) (lf 68725718605909) (lf 68725718605909)) (lf 3195173)) (node (node (lf 1826959) (lf 11677319212) (lf 1826959) (lf 1826959)) (node (lf 1026932878448541828) (lf 13154902084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720617126) (lf 11409358890) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 13690830892) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 1004423677276291154) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 891813888269008952) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740957921293) (lf 1335340) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 9298059838636526469184) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713499443340) (lf 972880879511109640) (lf 112713499443340) (lf 112713499443340)) (lf 8255332411)) (node (node (lf 46731190509587) (lf 95667175669776) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 107764958093380) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8117540246923703418892) (lf 118211661586583) (lf 118211661586583)) (lf 17249018049)) (node (node (lf 85837127663781805736230924) (lf 13690830872) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 972882533879054372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1826911) (lf 111061680865316) (lf 1826911) (lf 1826911)) (lf 3195187))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 109962840309806) (lf 11745419399) (lf 11745419399)) (node (lf 7047159881) (lf 852063) (lf 7047159881) (lf 7047159881)) (node (lf 7718199347) (lf 891816087292264508) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479126669) (lf 105564055699520) (lf 112710479126669) (lf 112710479126669)) (node (lf 11289920815357025861650) (lf 113263120072776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7583948877) (lf 14764703752) (lf 7583948877) (lf 7583948877)) (lf 14020102025499227422780)) (node (node (lf 5838675991) (lf 8043708236831480463376) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 122609640030216) (lf 16711688377) (lf 16711688377)) (node (lf 66526426767385) (lf 7969759133148945661972) (lf 66526426767385) (lf 66526426767385)) (lf 3293449)) (node (node (lf 8117288054694580748428) (lf 1116978477548273692) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559225) (lf 12819185706) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 7305757421183091310630) (lf 1876131) (lf 1876131)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 819744752043212816) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 109963377180726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 9932275720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072805) (lf 972885278631592004) (lf 2072805) (lf 2072805))) (node (node (lf 13892722831) (lf 119857706909780) (lf 13892722831) (lf 13892722831)) (node (lf 12013838485) (lf 119860458373196) (lf 12013838485) (lf 12013838485)) (node (lf 102158438020455122562727954) (lf 7453223273088327909388) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1007727)) (node (node (lf 84628054252200188107210772) (lf 102258474057752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 891817738975625228) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139083) (lf 108861583835156) (lf 138003542139083) (lf 138003542139083)) (lf 3375389)) (node (node (lf 1319063) (lf 9298023790048298139676) (lf 1319063) (lf 1319063)) (node (lf 97926090784102505085681668) (lf 1004418178241675324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876133) (lf 101166478721066) (lf 1876133) (lf 1876133)) (lf 3162443))) (node (node (node (lf 80396297311661228071944203) (lf 119857706909720) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1351112876580225060) (lf 9150449853951027707962) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5167996997) (lf 891810587452260360) (lf 5167996997) (lf 5167996997)) (node (lf 2039929) (lf 120960775323736) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 1135043456478969976) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 16643981396) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 6936804511016068513804) (lf 51133264076821) (lf 51133264076821)) (lf 2023647)) (node (node (lf 14698373275) (lf 864793387331960856) (lf 14698373275) (lf 14698373275)) (node (lf 35738221912093) (lf 1004413777510744084) (lf 35738221912093) (lf 35738221912093)) (node (lf 68725718605853) (lf 7231952429390097743908) (lf 68725718605853) (lf 68725718605853)) (lf 3326245)) (node (node (lf 2214830097) (lf 12214255660) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 945864786217418822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 945853785262669874) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342681))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 12482723884) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 13289119814) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 7305757431078695960632) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 927831143905607708) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 9298077849736501100602) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458688525) (lf 97863514603528) (lf 51132458688525) (lf 51132458688525)) (lf 13872528070710259286072)) (node (node (lf 10134659219) (lf 9663873040) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 138552827412566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 101164465455116) (lf 1761367) (lf 1761367)) (lf 2105473)) (node (node (lf 51129237069845) (lf 900825483422728216) (lf 51129237069845) (lf 51129237069845)) (node (lf 11658900734477227884572) (lf 1004423673115541524) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12839492372788973043788) (lf 8117414159328276348964) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 14362001452) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047028807) (lf 990910671653404760) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 115461069619256) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 138549404860460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1974447) (lf 12885590080) (lf 1974447) (lf 1974447)) (node (lf 5302214727) (lf 972885277557686280) (lf 5302214727) (lf 5302214727)) (lf 16980599003)) (node (node (lf 10182981046451145187346) (lf 102264245534736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1405158271937331224) (lf 81370235961352) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798001593970114710) (lf 6272631656766815633428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 121508719730843) (lf 688152) (lf 121508719730843) (lf 121508719730843)) (node (lf 516143) (lf 11006631972) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 120957285662756) (lf 1827031) (lf 1827031)) (lf 3178809))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 131953073193006) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 846753699786227720) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880275) (lf 8117540273311982485564) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095555379338) (lf 13423108168) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16308986035) (lf 9150548940839411433544) (lf 16308986035) (lf 16308986035)) (node (lf 7583932489) (lf 6567707499954620760076) (lf 7583932489) (lf 7583932489)) (lf 16980598973)) (node (node (lf 12282159239) (lf 9150566924451595370512) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487963) (lf 1564680) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564376776) (lf 8117396136133673811988) (lf 14564376776) (lf 14564376776)) (lf 3293453)) (node (node (lf 270363) (lf 7084387479601361141788) (lf 270363) (lf 270363)) (node (lf 9445602264933595545760) (lf 14966734898) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 111061815083046) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 981874338628845584) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167022219) (lf 12214501430) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410282221707) (lf 972867685371379720) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986667575) (lf 111063962566726) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 14362894422) (lf 13892968591) (lf 13892968591)) (node (lf 12416491669) (lf 13825114190) (lf 12416491669) (lf 12416491669)) (node (lf 1089990970954113218) (lf 6936723446222775697420) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 115457138689183988937637950)) (node (node (lf 3959660571) (lf 5637505048) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1004423672578670604) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 990873288862040084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 1269903) (lf 10469670940) (lf 1269903) (lf 1269903)) (node (lf 112713432342661) (lf 1004418178778546244) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 882798992432857130) (lf 7047274535) (lf 7047274535)) (lf 3342673)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 105558753935404) (lf 1335331) (lf 1335331)) (node (lf 118211393151111) (lf 972888576562495562) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 846777891995222072) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 117660227125306) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132458639373) (lf 891813885987192840) (lf 51132458639373) (lf 51132458639373)) (lf 17249018073)) (node (node (lf 12013723795) (lf 8043483056850111528976) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 136355548954736) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 846753702739410956) (lf 119311441748167) (lf 119311441748167)) (lf 8658034801)) (node (node (lf 51131384569877) (lf 1135012667535654936) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 14966489108) (lf 12685107357) (lf 12685107357)) (node (lf 139103053766813) (lf 7969876235535350530084) (lf 139103053766813) (lf 139103053766813)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 16912449580) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 14967046232) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855513644349823500462) (lf 7748515319844572790844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136196747268) (lf 12215148598) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131954281660560) (lf 131954281152576) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532684431) (lf 108858631045128) (lf 131405532684431) (lf 131405532684431)) (lf 16846250203)) (node (node (lf 10537312403) (lf 109960827043856) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 105014769303560) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 7748371182666264117268) (lf 48934106603545) (lf 48934106603545)) (lf 3293443)) (node (node (lf 121506840682637) (lf 14630469656) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 6936741474914936373286) (lf 876647) (lf 876647)) (lf 3359035))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 1515687) (lf 102266795671606) (lf 1515687) (lf 1515687)) (node (lf 14497161414) (lf 9395339272) (lf 14497161414) (lf 14497161414)) (node (lf 16309182643) (lf 12617318460) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 13691805772) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 138551887888456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1513271052682756168) (lf 666609717644263436) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 141304224522429)) (node (node (lf 13745439023113) (lf 85764859985944) (lf 13745439023113) (lf 13745439023113)) (node (lf 94902964506261946789871642) (lf 666609717040283660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16644776136) (lf 8117414150532183326740) (lf 16644776136) (lf 16644776136)) (lf 3195157)) (node (node (lf 221199) (lf 9150422815860589019164) (lf 221199) (lf 221199)) (node (lf 680003) (lf 1004418177973239864) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 11140923430) (lf 1990819) (lf 1990819)) (lf 3293509))) (node (node (node (lf 9740205143287027277830) (lf 1116999919636250640) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 136351656640566) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129206509461643) (lf 828755793682972680) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712130743) (lf 13288407110) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1135026963804553306) (lf 1140957193) (lf 1140957193)) (node (lf 1548453) (lf 136353267253326) (lf 1548453) (lf 1548453)) (node (lf 51133264076883) (lf 6789167508031340363788) (lf 51133264076883) (lf 51133264076883)) (lf 2105567)) (node (node (lf 10537361547) (lf 138546786959384) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 9396019212) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 6789167521225479897124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473695)) (node (node (lf 1564823) (lf 136349911810076) (lf 1564823) (lf 1564823)) (node (lf 918844288368394372) (lf 107764958167108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 115460130095146) (lf 16577781959) (lf 16577781959)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 109956800512044) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 972892974609006674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 8117450199120411656248) (lf 7584211023) (lf 7584211023))) (node (node (lf 42332338626571) (lf 10939433004) (lf 42332338626571) (lf 42332338626571)) (node (lf 11745419407) (lf 138550948364346) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 882808885621522440) (lf 121509793800333) (lf 121509793800333)) (lf 2056315)) (node (node (lf 14161436819) (lf 79170474704912) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 105015306608690) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 909804097522712588) (lf 119311441649815) (lf 119311441649815)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 13422362648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 909832139095752740) (lf 16980123837) (lf 16980123837)) (node (lf 138553297944732) (lf 891802893152731172) (lf 138553297944732) (lf 138553297944732)) (lf 3506479))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 102266258800686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 14967079004) (lf 57730333745221) (lf 57730333745221)) (node (lf 1657395039200723048) (lf 107764756545596) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112710479093899) (lf 1080966176089964602) (lf 112710479093899) (lf 112710479093899)) (node (lf 11289668611578869858322) (lf 918844280784126024) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1071978770998018190) (lf 990910671452045320) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2072701)) (node (node (lf 1677910035) (lf 8043699229632225706000) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184567) (lf 122608700391432) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 91269397528596) (lf 66526426865737) (lf 66526426865737)) (lf 3211529)) (node (node (lf 121508719730837) (lf 900805692213264412) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 828755796300333098) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 8117396146029278461990) (lf 1892581) (lf 1892581)) (lf 3277117))) (node (node (node (lf 11208351879) (lf 89619861536784) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 105565330604086) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 846758097832804360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980582629) (lf 111063828348996) (lf 16980582629) (lf 16980582629))) (node (node (lf 5301985295) (lf 13825761358) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 13690896460) (lf 12685041829) (lf 12685041829)) (node (lf 47834460741651) (lf 6789140486433576091660) (lf 47834460741651) (lf 47834460741651)) (lf 1056879)) (node (node (lf 48932092846101) (lf 1116978477548142616) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648923) (lf 860285394758287372) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 882786897804951572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424537)) (node (node (lf 516111) (lf 7600923335263932383260) (lf 516111) (lf 516111)) (node (lf 1728707) (lf 12348809272) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 6936804527508742930474) (lf 7047258149) (lf 7047258149)) (lf 3227975))) (node (node (node (lf 5033271307) (lf 100066497314840) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 864793388674187322) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058123378647646346) (lf 93465468026888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577781943) (lf 990907373722501202) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 16644333688) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1117010363385823316) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 93467883945996) (lf 51132995624981) (lf 51132995624981)) (lf 2056415)) (node (node (lf 14698111123) (lf 918834384642424856) (lf 14698111123) (lf 14698111123)) (node (lf 33539064438813) (lf 846758100181942292) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294557) (lf 93469494558756) (lf 51133398294557) (lf 51133398294557)) (lf 3227941)) (node (node (lf 8191210140627507527822) (lf 864791188308672556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 13154115652) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 103366038880306) (lf 66528037642343) (lf 66528037642343)) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1135019264605519916) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 115455701016658) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 108863999754296) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143965709) (lf 548908) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 112163071557696) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960038027404) (lf 990895278289027080) (lf 120960038027404) (lf 120960038027404)) (lf 8255266875)) (node (node (lf 46731190542357) (lf 6863008529720864587792) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 122610042732607) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 972854492306014220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248952513)) (node (node (lf 86322065875085) (lf 1117004865827602456) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 1004421475165995044) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 8117513238520078680100) (lf 778331) (lf 778331)) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 112161863598126) (lf 15503581351) (lf 15503581351)) (node (lf 5973286921) (lf 1826920) (lf 5973286921) (lf 5973286921)) (node (lf 2023667) (lf 108864268189756) (lf 2023667) (lf 2023667))) (node (node (lf 112710479093893) (lf 981890282822516800) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 963880277192114248) (lf 12550856883) (lf 12550856883)) (node (lf 5302231057) (lf 851976) (lf 5302231057) (lf 5302231057)) (lf 14020102025499227422780)) (node (node (lf 5838659603) (lf 113259361976336) (lf 5838659603) (lf 5838659603)) (node (lf 2039993) (lf 118753631862792) (lf 2039993) (lf 2039993)) (node (lf 12691760790363645214744) (lf 93468420816916) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326217)) (node (node (lf 8117414157133615939732) (lf 95667980976156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953559201) (lf 14966669354) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 8117414160427787976742) (lf 1925351) (lf 1925351)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 112162400469046) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416455883) (lf 828752495148040200) (lf 120410416455883) (lf 120410416455883)) (node (lf 138555110080740) (lf 118760409858116) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 11745222795) (lf 1335380) (lf 11745222795) (lf 11745222795)) (node (lf 1466533) (lf 131955086458956) (lf 1466533) (lf 1466533)) (node (lf 102158438020456222074355730) (lf 7969732107153134878732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1007711)) (node (node (lf 84628054252200188107210760) (lf 105557411594264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 909832137485139980) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 111060607123476) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 1319055) (lf 109961632350236) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 1004421476776607804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 7969840210036866383914) (lf 15369543845) (lf 15369543845)) (lf 3195211))) (node (node (node (lf 9597722763) (lf 1335320) (lf 9597722763) (lf 9597722763)) (node (lf 1351112876580225036) (lf 9298023806540972556346) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241755211) (lf 909824986230177800) (lf 6241755211) (lf 6241755211)) (node (lf 66528440295513) (lf 14496366680) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812111379) (lf 819734300642705424) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 16912449620) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 7231952416195958210572) (lf 48933972254741) (lf 48933972254741)) (lf 2023615)) (node (node (lf 8043618171440365453450) (lf 900822184887795736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 1004418175557320724) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725718556749) (lf 7748461263454904713252) (lf 68725718556749) (lf 68725718556749)) (lf 3162407)) (node (node (lf 4362346525) (lf 1116992771199516716) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 1004418178912763974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 972875383026942002) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p33200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec641e87b08f1320f43c4480b9092202a397c8490e5d1ebe42487ae8f4721243d14805903620123dbc81b0f6d1ea640d87a89007209440147e3904a1f8a3f0c8250fc11d1641287448ee320d43b84723906a1c8a3f4c8350fd11b9e42786e6901f212c373480d909a1b9a405c8470dcd16d640685b48ee3202c2da476f902216d23b6c80f0b6907663b881d88ed31dbc0ec47418eda0762397c76903b101f63a0807c801f1cbc007472b8e56003a393c727001d1c8e391800e9e9701143e9434f87460d3a1a8c3a306a10d4e1d183528aab167c2aa450b8b42142a286c5a10a193a3e2638e8e88af0f3422b445b879a116a26ec3cf09b93d1610e8f449b230eac6c84f2787523c9a765c3d11d953cc61e88f3094fb087453e4d9f8756367a797c3d71e5d3c263038f089ddf0f547774ef187aa3bc2771c3d51dc53b9e1ea8ee69dbb0f2c76e4ec387a23b0a750c58f1d410a861d782a0897316a425c4269843a09a2136c21d04d909ae10e826a9d070f5474143f187a20fc22b3c5a50acd0fb61e883ec88f30f5423c447387aa11ca238c3d508e112ce2d484b2896316a425844b78b5212da18ac3ad06290c661d6831886370eb418d44e787ae139a1b6c3ab06d90d9e1d5836686cb0eac1b2424984360922137c21d04dd3a660438e9889d30f5c274441787a6105a293c5a70a4d14962d385248a47169c2914313875a0c4a18bc3ad062d0b3e10f82ce84e30874138441987a6106220ac3d3082910461e9841088270f4c209447587aa11d223bc3d508ed13b61eb84ec8a3f169c28f45218b4e14821e3c3a9078d3a7e3108e9e8adf16942b7456b8b4a15aa2b4c5a50ad115b62d2856c9e870f4c7a14f2b87ae3caa78bc21d1e2d3b262d38ec88fbb0eb43ee4f49808a1f7a77dc10105763bec0954757905a1d5a3b5c76b03b13c1678283e08ff320243fc47a5905a1e927a3c18b19d93d16149808704d93d0e02f85f308311a8e10f86a90d460b3a7a0c0e301be009a1f0c3c907c13cfe79b863889d70f5c2754f3d83fe0dcc0b381968ecf1f1c3b34f3b82d61a8426a85549b231aa41b34d8d84c60d9a697cd2f1b1a34b427b8d909a833ce408f8d411a9a0d1469e4f398a7614b44d54f378c3e18742e8482b905a20aa504c29104d5273e1e4803b02523c141f044eb8c9e13aa4deca0913b6273c1b889bc9e6b169c33a84070a4913ae08b84ea94fb0f5430885d0941329f450a837314113cce01f8ebe9d97010c765436987560da21fac49107e93cc602383f49e5f04342764f2d8b4e1522795c5a50b4e139a2f8c5f10bda1c1215dc217057529f61bb837d14f93ca61eb810d09d5367e35483689a5f367c69784f51a65367e28084f91b3d3b7e38b8ede9e4f1c641e34f2587ae13aa791c5e500a617fc790c06d1e3f205c39ec8070e793c76067828e86d70eac1b54f1b87561aa41b54f1982e2070278bc611011e09ba78ac5d50bfd397631586270ba10f761e483dc9ca33c5472e842f1ca13c5621d84231cd13c4e29e8ac49e2314d42998acc9a07340c0ac81551991340e68181531999376621d85d507c131be6378d3902aa3762787c6f30dd21a52786c70b0d793c2e1d586410c8a0d9a784c21500f6097a3e7c8070f9d3c1e76281288ea7201c3a94f058fa21d563dc87549e0716fc2e086b49e031c643694eff8c320e9c067828c9dfb1c341db4efb8f361d3238acee90e2a1c126a2c15902aa351277cc07b04b91e6e41a879a9def037407c4307874a0c1a77ac7370f953bce01883de859b009c75182cd062d3bc604284729ddf05cc0b784729ddb169c752802702da07da775c7bb0f1f21243c741e183c207cc07c475f907a1d7a774c6a50d461742065c6090c5d031e063801301953b9e04284749dcb1a9c2c786d2896b16a407384b49dc7021423b4ee1807e1fb40134edf8c3a1c120e2c5a507561acc38241c38386076c0e242298bae08a276ec5e900aa0ffa76dc2271db301ac41bc7750e6f20dc39b4ed78372032276ac21104513b4e08580269da303040cf81a903ed3b3e1ad81f68e631f3c3988ecd8ef6089a3eec67902960c5a1f9c7dd106a1f22011c02300260fca765c49707e93b2633c814b0a453b1e0958ec58ef21d4640d87509d87010c1f84ec18eb620244184ebf8106030275ec3d50c22023c23a4ebb8926334275cc083052209b23f6c109020e07da3bfc7ed0efd12d631684b49d6f16a431684b887df0f441f74eb580ba009a759c5a909691f6640387d89d5b20d43ee47d387a20fd2392c7250fa51fb641a88128fbf0f447564785906a1e123d6c7d50fbd1cce39987ac8e5b1cb43f648158bca0ff2394c72910291f5639487d49d630f441f947818f0220dc3ce4eaf906e1e02756c5db07e93aae3c588210ec53aa641a877e8e9320843a44ea7840e02e40de4ea5828a05240134ea3828e050c0134ea18d4e05cc2b54e9f8b4a117c25a41d783ae073c34d83531d3b1afc3d7884910710ee61d083b89d3702740794e9984360a6c1344e9783ba07940e044859c46121470c4e9583be079c0e042278422089a749c21b0b820b2c1244e918de21ba40b883689d1f13045684e8d899212ec49f4e8b898e12f455e4e8980ae016c0fb4e8380863a0a743ce851d0e00ac0178cc09d0f3a14628803518813a1601680330072310a741c49307e9) (ReplayFast.packedGroup 6 0x2b2c55e84c5125d193627285268c93193432450438072088a820c1e50add3dce75984b708d63dca81fc08900fe127281ec0bd040e070281dc06d106e3b5281cc051006201b477a83dc9d6b07dc08a8eb4a06f05f4359856aa06b036406d80269ea320f47a883baa067059c34d83509f3b0e0c12b8f9ca06304f4331850aa05f0454013502d9d46009c16083169dc3020c10e8ee0a05705546a450298afa15dc57f50278a6a14ec57a50259e2226cc4cb8f138a6226aa788cf111e262c1280fc18f0322333280bc14b03ed40560a58526a027198c3434115822a04440fb500d82e20e3c0dd5005929612fc57750038e1a1a642bc8f949f8f0eac0b881f69f6b03943108fc69f1f05c41b54ed382e611942b6492980ce3ed247cc23b054121be437900d2026408c8028591203e23e447b89290d520e4c0b88d9f0da6191437684b71d66100c230865d0ba124a61cd8a95201a404c516886f204624a431684b51e2e0a8c1508ab1049e08ec1b88a6f1c22251e18f89b2925340348099023200a3e3c51690251296400c104901490df40948069013204640147c78a2d03be038407280e71492186443788f711f224a480b90029253079c2c88ed290df077c0f380cd0b2221b44378947204e24a4769c3931da6367a813c2570d4205ac14687910f623ddc1a9892d06de4052812d00d161d404e8068b0f054a409406e900d1fa2024c05982a920263ebc7e6c26d0c4a3f32812c20715de12f45708591017a03e41cd8e94a0472c3c4a584c515dd408631680e7096d407e4a58b0f099a2b32801cab1152a2c2c1b8816b20053d8e0708f629da7077c74a81bf017e3b4a7f9c1411fe53dde1b882571eed40761a983b920371ec43de50198412405e1cc901586763c9a809cab1161e28b45248a95202318641b8825704fe1e1c3c5878f0f820a340e48f52a01b0ab48064eeb9dd60a327d7c3931f5d403e3dd878f051a185431c4f8f8b163e3a806c71712963f2c57784bf15c2164431c86f520170e6c36946d784ae0dc413f87870f161e3c3e0828d0dae0ee2804c94b15de130c5665005a00a252a803c1711b3d401658784cb15c1400e54a8a2d149240063508fde9fff014411c4ffd8c1e09ba7fdc6990d7d3f867f081969ff3050c1894ff7829614920ebc25703ad3f7e12b8eff1fbe0d4a7fac2571dfd3fce33383069fe3119c0bd856c9fdf117c7f44fed8282199c6ec4feb82ee07da7f4c6e90dda3f9e2b68fe583ce3aca7f1c76703313f863b287b49fbf1ec43c84fdd8eae1d027edc7670d793f6601f80c09faf079c2b6472b8fc21caa7eac5ff1fa71ca43e54fd1840e3bda7c2cf8507753f3e3ab87bf07753f363088eb29ecb1a9c7b24fcb8e2e28227e4c40509651d7e3af81989f8f101425b4fc58802111a7e1c6f50c713f0608f81949f7f0ee40cc8fbd8eca1f0a7ddcf8707c13ee605c8eec9f37059c7cd4fb782da05bc0134f9b86f63e6a7dac13b02bd3ece0b981c09f63190c7944faf82e23c6a7d6c6eb0de61b4a7d5c6710e09192632487049f53186c1464f1984123c627d3c5ff1f4b1ca43ba4fa38d620daa7d0c3831a213e7e0b3837303313dbe1c08f6e9f3b059c7cdc69b06a53e662ed8eb09f2f1c347cac3b91f271afc40887bc9f23095c1a94f8f8d4e3e360b98f649f17081c05e8ef687df010c1f74f899daa3e1e3be87d09f0b1d6c0af4f839d460c627c0c6b30add3dfe2cd856c9efb199c0a0850c9ef705f42b64f798ebe1daa3b3c76710893dde0b586a106a53dd616483129ee7100c2e84f7184d23c5c05b849e8c47188c31c4f6f8e1a0ee27b6c1730ad93dae2f984169ed3079c07c4f6782d215f434c85569ecb117c2b64f6388c602427b0c45f0969075e34d86bf03ae20e43c7828c9ebf117c7aec17d0d6615b27adc40109653d6608f81969eaf100425b86fb0a493d560ff8f538e260ee27a8c74b0f853d3e1dc8f4d85023cee3c587c09e4705a40cc4f1d82ce066277ec08501913be636a83b890471f14411475b8eb61f0a779c1690d323b7e26a85548f9b186c147472d8e5a1f32768c6990aa93ae6251849d08be165a74dc13d02b937660ec880c9b1b188425b4a098c4218e2427c4010a4921363c4827c909700fc76842cd875a0b32424c42f1e45211e0178eda907b07f474d483b8b3e3cea41ac3af1b1920b60188dd8904b1a9476f4821843628221fac3d507e9207e1d38f1c902b0e8477e480987923bca403c6071df120061e588148453084411447c7843a3ae215bc217056d088e108822287770e841dd428d874e0a3212dc21504b5097e10a825e84bb085412e445d879a11721fcc3cb07f10ffe1e583fe86130e941844239842608e211bc213046d0a3e1d3828e85130e9c1444459879a1162182c3a506090a2e1d3828a844b084411242bd842e0af215cc21705710ede1d083b6876b0e841da43b387420eca1efc3c907bd0f8e1e483e289b70f3c26d43fb87960fea1fec3cb07f9137e1e784de89b30f3c26c45578b3e155a3e2c7c70f891e663e3879883b320240ec476590121d923dcc80910011d2e404874a8eb720243ad477d8f721df239fc7b90e7d1e863dc87a0801f201c00747fb900e1fea3a3c8070e8d01f6410807c9037208440f479590421e523c5c8210f151fc641687f08feb20b43fa4811907a20ea3ffc83d0ffd)) (q (ReplayFast.packedGroup 6 0x159a243c5670aa6121c56a4c218bae089a608c18b1d8e089a5dec61108ed2e2e19f854e96e7153c546871b0e092db62c981730b352d562c9859b165f05cc2b74a8d8a9e19b42a34a778bce014411b4a559b3a29362f2842f165d28e62f38ffe940b179421785fe8ee33abc39347318eaa04a2397c679202916ce01a802f18910ade08282bd056e089a22aceaf0ee90ebe32185591e5d0eae2ec803d1da90ade3cd877280fb0adc03e439f9ede0e1e39787ba856f0b9460342b583fe3efa142c2f917a904ae829812a831304140c442358bb200f411342338e620f8a0c4c63d09b901f65f08b6d174a3b6c03e8bf4830b0554036407d85ea2f1403e8b8b007a176476a87790f6e1dcc3cd87851266040427c8501030a09cc1a282b71e120af42d9863b04b6097c142807904660cfc0c4865e846716e46198c110f4230820c4c31d0d6e0e1c08f8189164642a20c2d05f177901f62ec803d140a293476a8101079224cc109839f075a0ebc1d487730ef61d4c3e7812b07c606240c283ab06e6295451c82ff056a08d411987710e46181422a80d316aa01f458a876887570eac5454a4d82020c742ec803d12660eac1d683a904e60d141138a4d14ee1dec18087530f9e04ac09483e1067e0624546853d215928161d5905f16e609cc1a28a04a15f10ec03650758f8a20ca3d0c49520e91dbe15e87a10edd42b638890ab8d0e20cc3e283baa15324cc1d5839f07520bfc0ec87c312fa260c853c7110775429601f90a3821a04ca850c5b90b8e197a84fc2f10da542762a984dca13716c415d4edb9db60b7c5d249cf8866054c4e750999d5208da84bc015003e031284ac0190189424e00a801f0185423e1f084db8e5a136a845c015003e0322034c05102a601a25aac3ab075e2d5283fc05100d93b6e11082d5180f24cc5d8c23104a52ce63b9877b0eea1c9439e8729100311044004b2f80a6422a499cb3912662ec42498b2f168d2ec6849908f20fe30ec2eb8bb121062db46038edb168d41ce3bd873d20e53b6e217805301de3b6a849d07f17622e548498b6d04ea2ef2849cb39168e24cc2498b2f987641fc5d89083180e2cbc60885e5085e014c253872507f9424634185fe9673423c5fa8bb120fe30ec2eb893308f6420c59c83df0fa21df4847907f045230ea847d07f005e2d1a846c44f1d61422e25383fca113055c094504f8e061bc4827507f9762092c5d2503b8bca17f23d6c7ad08b1200602985e510013e1e3218f249d833b54614cf8707bd30060d980c897fb171c1384bef80620f8477a806a92672ec41258932974300c43e887cb0e7e1ca403683231e2927de191832513ed2e561d583ad075e2cee135907f04d124ce4998b3b1742175c2ea8b9497432fbc2ec8ba096772cec5d84bfb8f4a1d025e0c1050e452ee6760815c973b15642734b75807a2dd476a4b9780a601b25bdc03902a640ea5bac7750e5241425b4cfbb1da92d7e029815300d92ce6210843b16712cee59d8c3a96ab020c1384b5180ea02aa59dcb4721062cec6034b4d8fa21df41144b438ab2149a59dcba50bca10bc029802f04521dcc3bd87750e4a1cf43948801900201ac26285fc965f00bc3b9822896570eac1d78b258c22023c13849338bb624ca56dc02f04512b4e7d285fc926b24d456c493392662ec45aa8b4321062ce40f98703096e0eac1d683af1e621f4c5958011002600a4021824904522c942df877308ea09c47568b3b165e129c03b8aa18c0e11624cfc99f13372a8453049379e4a00543e9493595c214d44ce49339762420c38181f3075a0ebc25b89330fa6004400982490b7e11d2499cbb1210607cc38184b7126a141c5aa86f9075607a41d683af1e621f4c0088013002a00a40228043049207842df85c104e20b3c7928b4d0ade2d445698bfd01de24cc26a8936926b266c5aa8bb1210607bc37c83ab0e0607cc0f483ad0dfe0ebc79887d307da00440098015005201140218249096e07842df85c108ea09c41678b4d126a149c2a184ed0ada093c17a86d10cbd2a8618f832315412b4e07784a7126124d6077893493372ec4841899b1852300421785e500a60ffc3ed877d1e621f4c5ce80290451266e5aa86ff1762420c0f78525133605540ac8b5f15a614ec19f8ada96bf3d245ba4b5596aa2ec25aec5d71f4e08a25abc5351285240641b82268fab1f5439348ff91fe0c844804b55a1060eac38181f3075a0ebc25b8f310fa6004400980150052011402182490b7e17041388475059e2d342408b5196f62fec5dc8b3b172e2f041e5821504ea01d40298101210e410a5a6cb69169a2d745ab8b5f164a2d445aa83cb042e0404029807b0452421e007877aa10b3a3455e84bf125d420e1d683af210317cc02f8248a0b700e40a9905aa0ff16fc00c8248a0fb00f42ec8f8907c541ee33e854ea0f30564036507780ee02be3bd8747015d41d62ac8ee2a0e703bc035507180f6181c22d506f85aa094a836c5db1d9541ae321865ea0d3045c32782cea0cf010c3e950658646263a831c22320c31ddc055505f87560ebc82e49ff942a0c7c4ff47778e8a1dda82ec08304d1416e0948ec50451416621785e520af014c1ff5055807204a4829cec51da9414621085e51e29413e31c904d875e0ea4157504b8a1e3ca2824c63d020a136a823c6431e5d40c629a9030a08b) (q (ReplayFast.packedGroup 6 0x2b3c57f85391369329610380db03ed30966578ca5184a109c6544ca5994a32be21a8cae994b30946524e53820204aa657c4410852394a612c433083a32ba60ec5a901ba07da401c20302b9162633e89348313154c0c4858910061faa582c5a116092f364d9852f16092e6631285d096cf1bd47594b618c8a197a5acc08d0abe11da5a9c08304dd2bce2d28fea928f1aa415f839106d20794189484984120f1a284c1ff1f3d136e19089468857177c798424d909230bc7958c2516a643ac57984db049a046c1738b6721aa43745b0424da1d62124215850907ee169c5c7824d089e2afa5a9d0eb16a613bc28490da96a72bcc7958b6305ce093459e8b2d82aa269a579c4db1e562cb4875906d15e52cc62ed906695e743f461b90f3184a169c2d2850909de2bca596c849185d2436081909c89b721246178ecb179a2e3c85b90f705ce24342ea884921d643ec26d8b5916c62d4c85c863d020a142401e908e89b73b2c5e68b8f216e2124875890d07ee113487b8b9921d643ec1e58b3117222e6c59685090c7a041427884da96632e3c2ea803d183a1f243e887cb0fd21cfc39490511e222e5c59e8b310a124122788c52d21bd30762d283df07c211ec8848c1c9733175487590fb0796169c5cc8f1120a2205c3e78b2d007a0f842978ac4965b2cb45cd84f11059307627884fb18393b2e8818bcd849a212487590fb07ee1134560490d921a3cac5f34bb382064152486c90d21d621245f58509049a43ec2d38abf173343ac1fb8446921b21245f590eb171e42dc5f3850921d643ec1fb85a7089a2b12424c849121a2fe2095c03902552b960d98f32921b44645a585db216a3cac126811b21d610bc5d981f503c607ac57280f91d96129c5cc90d5037a2dc44868c3697332e6482d824f17993b2e2d48ae695cb16942d48ecb21fa30dc60a90f315c9446687585db1e5616942d482e716e23b2c87e8c37182a43cc2538aeaa16b092c5d94baf85ce2dc249dc5bf04d5212649d90eb0baa169c4248ba8927743ac21090f70076175412683e10f961ca4839893a96eb020c1488268927742c42ff490d831a2432126cf2b049a175c87585a7127613fc27c8849183124ee795824d0072175c49d90eb17ce13cc5f58ed521621dd439485d720e6109c2ff4849a16a2dd2126d119127643ac7958be717362ebc2ea803b09fe30641268bcf10922cf288cc93b21d613e42798beb07ee169c225854690933cb40a9867d1091445e27e84f7183124ee49d90ea96bf00b45af493b83ea078c7959117186e41b486a8b711696309460a80f91275445e79584f7184943e62ef804721f143ae2d485a721d544562228b28a21b3b14886505b8bae416c0048b7aa2272b4c76a511183663f62887c0391da9422608184f32111423601f85db21191d3e39b874ea21b00e4094510b8e021bbc31c5109836a16525d6c5a70b522f2c7a18baca20f3aa439a4b69807a2da2882c08304d9440e1708b8ea2031a4c79647db8e7e1f6a87fc0431d6143f62d285a909263bc287dc42b08422faa87cc4451d6143de1798b8ea1eb05743ad83b6a1e730542a98c24a1e30a9475f50ef820a18f43b750e9803e004c0994c0b8afa2be2173cb8f21d20b9c6058c3ea0e7169c2d485e70bca43aa605cc0b21b224f401a8b4b21da41cc61050cd89aa2b9a605c41b219a109c60550e780a2211a5dfc2af049e0a8249ec275177d121e253893c85cf2e3c24382e697c710ec40442e7982a01dc1e690b7184a30fc5f182e705a62ea45e38211006a438c082877321ce1c8a876c5a70b52014c02890eb98163d0c5d950e7849e2d2c0288bb297c742dc6128c3f0b4e16a45ec82f305c22ea45e38211006a438c082863d0ee61c8c3cd82bb05f22ecc7a18c0b00a62d2a243c487171e439c5f1827921d30bcc5d450e7836e16948694ba188762e82860c5e70bf92e1e20d85469653169c2a3493b894e03bc49d449b89de126a572c4a715c9243e86080a88937154c57c4487921e2ca461b8c151e561bdc24d8bf9090e30925bec5a50aee2b72243c4f5090d126e049849a96533d24049849e921f3cac04981f503c607ac2d28b8716fa06f45bf855321ce43a459480f901de243a874cb7d170e3cac5bf8553012602740fa81e30b4a03e44a250e78aa643962d28a28a1c7175c870c035044d06262a98188a1bf169c56250c1a18201aa86ec509094e169c2d48ae8a1b7169c57a4c299852089a49ec0550bd20ff249dc5a70b4a16a449d84d512791cc639887d0a1b316942d490d7811e184423c50d58922433a486c0ef1219434e3688596a1a3006406050cf8b4a16a42398471002616e43e950cd8b4e16942d48411082616fc00c8478846700f411950cb85ca1b4a864c31706320b0c863c2430ba143164aa89af0afa26d2861c0d71f513bae06b861b1dd543063a28738a17f240403850bd8b4e30ac298853715e930ae615844116813c4633e85a71e2142ee2628ae8a17313c45b190b78b4e169485b4f2b8c863caa85bc10d09d142d633e8548a1671a4c2a450b18cfa3cb2854c6b302fa0daa7cac70d0d323e527b5c05f1ed5414e1c88d9ea02b1c6c34a4fd39fa617f27dfc4370baa42427b4c1151e493b360ed8f6896af2d5c4a54ec784ea31e2608c279182131263a38ecc98671bec31c448789a615c42434ad58d4e) (ReplayFast.packedGroup 6 0x48c658789b1245f14d4581522d8a1e112a915c5eb08313c4e20085488b870f542e18e6981ba12ca718c711155d32e625e89e4995b036c0304af7805e3b641114abf957e11042138cac957f32e42148e6893333cc48164437933210dc2218c96933338d421c8ca0932b3924718843b1939264e29d8535157d14b64c989950a5a26624d6c9ad0a6614f429c8af6935b3c4c4d4852b135948a63058270a44f3fdc81252258bd6104290bc5b7242d488e02f9048a443265c1928acca43f3cc416651c393fe470a90ec98d03f6276290dc5d5227148665578aa5097a2a7a90bc5b90c5d40be2c2857d15b9172638187010df6018429383d7205d170e2e185c8a4131c0c37a87010dda482290ac60908e9484e040807f03ed484602180c09d9f1c0c38091ed23763b3a907c05908294836305826ca417022c0fb52098be20922903c4f91059481617786d2a4070b5c1b65201857e414c8ffc1e5062d47f60088019019147ee57e8539159947e601f91f78192007c09951f58a762a9a8f9c2c722ad479e19191e6a3e314ec38891eb864a47aa8f4c32523d147be192853b23bd47b6305826aa3d70df408f858102b947a61be811f0aee05728f3c70903f614ec08f91dca3cb010475f51e3871e0b1c89a51e18b82171c317415d83f605741db51df823e080c1c08583102a05763df87c30eae1d940ae51dd827619945dc511f86ce447c1b44a9982f209b23a0ca990e81476e2c191b6a38328b48e08a228b931724317419782d2065c7fd51d982e20e3c15f8368a3af086c10f8314a2c3182c882415da2c20572779c5a11de61a643ff880ea3ab1c0c38081a1026240d40fb4fe1a0660dec0b38fe0a3a700bc76c9118973318a45cc51d1858e0da28e7c7090d0d43d638187010fda04ca512c31f21e9286e0be839c942f285c50d896d0a72289250bd1cf0a7a14ec50b51cf92c214dc4b351cb866208ec8e540ad8bf602b28e6c03f0265472e1618314a393148c28f81490829471e505831f13f127fe1eb83d30a3d27de4fb89fea38b087c1eb864f0ba1228644e88a10ba1365e1618316815b0c840564d939b2e108c6c951c39d4a14928e0c53b12d546fe0528508a37b03a40fb519b8a4a466c28f51bb810e09b28dcc56f03ca149a8dbc6bd032f1d9c0cb51b59432288425d8a1ca3670e044dd517f8e1245fa8d8c11f033546be19891a8a35b05cc2c6856ca357163c7b64bb997721a1a520ca3f097e29028d4c2bf0fb9469e0a5831aa34b050428551a3945a0c8c4fe51a180a641643ed806aa33f26fc31689e4a33b13542854c1d840e30728cdc14509d9466615f9052a32f079418d519582760c1a8c9c06b0e4f1cdc39351918a1e15ba78ec3771e39463e2b6856702ee3c928c6c13b02b9462e7a1844a9b1710ec2178d8aa31317945ae518780a644ec81d51858fda05328c1c4c1154946068828df4a2ff15fc36150bf805e42fa8bec4010c5d3f767ee815ca2f7044c0fb517989822882242c4851a0d45de350880aa2eb05f40ba84eca2e700bc88c842f00a63b6222ac4551da945c60a58318a2df10d465f516d805e00d46274c29807a30a28a4d149145945ae3ff87bca2d304542765167806a31245a85165806a3124001516382d23f8c7fd441fa2c632ec658841f1955458e8b18e55085a397a8b1c423087239aa0cece4b194605546a8419b8336071c0ce5161839a065a54cc7a5060d26464c88a99064a2aea8afcda918d610ec6ca515d9c5a325421d8e18a28f02048a3515b837212626c7cd8f087e10c46304d8f98ce10d46c75159a2a22c3a8abc17d06d93bd677a8070a2434484124515580a244e28a9c5e714ee1dfe3bf85fca2a326c429d8afaa29f017428b8416a29b00b4893514b8e6a01aa868c01121a1452629a8a26a28f068c060514594360c94505495b8642256a8a1c02d18c145061ad826ea27f07340c9513d8372031a89dcf1f00d51a2600f80c0816308ec18c40ad8cca1a22001c0b1000602b2169c2d3037544e6018806b226f3bd4404513582e20da2773c4951dcd44ce1a28e02a2631f3c5f1512f853a18ba896c083018944ae1b58f8f02f20322894c0310876449e0288a77224b441c0355123840e06ea7e9cfd307bd448600c826ca23f022c136511d853a09aa877c3cf21dd0ade31e82b6939f17544e74f699e563da27a8c2051ea10b362e682cca1bf19c486f4c11806a304288dc70b0d8524a61008928979b3ce45e642338bb208ca486c4f712193efe2f38fbe9de715dc77950fd8bb243f2798c1471e613d561be8f54a23300bc6104b7d8b022df22d9c03d0b651936338864ca0670dec8194ed38b1a3b4a7b7c1ff1edd3d962c58f649f1b16347c648358d6220d2416c3c91059201e10a8806a207046c87b4ea18b4a3a8287ec03d07bd2f8e2ea8be2a1f7010c2498efca1d7156423b50df8b9e173475280270812149286ec46301c212ca7fbc6791fed0c1e3328306a1ab43545645045a11e411286dc1730ad543564a284c315d54276355909ca17301742094e519ca232b420e8ca6a16b07940ee81bca13b05cc270858d0ad5423e84784c3099a2bb2847c93f09822522828c60908f141262f584149fd701640fb4e8d9d1a24e42618ad09f3f3e7c4a484c712713e7e26684c915bd3cc612083189e232a942618a9a9d9729942618a5c995f)))) (q (q (ReplayFast.packedGroup 6 0x165456380ad08360aa44f991911a760a9437a86ed0cba1b4c2ca8ac70caa02b42c484d290ef267429d8ad68b130ab48a891c1054a47b437d88af1d9a21dc91b887b0b123cd429185250196138c2048091004e08ac4f18503115b34446f282751b1121ee25e89a50a762b9a43bc6fb1732213c5e6902710f5140e1b9837d1405134e15682a50cba464469d82a924b202b4457887709a6114422787d3002248aa269c6ed0dea1b4c2b8865d0b2a2b1c92c8e8f10ee22b44f186fb0a46134c22883d90a0522b665c92731c9521de38886550df618945cc884f219221dc1dd90751159464669d86f50dda19743698655015a152480b87f185520a94156841b0dda1bd43698595158e27cc4578ecd0fe127ce30a86fb13e626f43dd87bd0f821e3c3c4881b05151fc637a86ed0a9214a492c865d0da6165456385710df63a3c8c883d9088a149c26991b50a0749cc53787bf0f761fc43c7850315ce2a2c5218a991445464629487110a9247ac8c8922312ee0eec3df882b0d0e199452f5223a156299c4bd91f113f9464637a86fb218e18248c8844aa3d746d474750178df618945cc8401115e008425990eb0a4d2b1e37d90a924ce05f4829920d05aa0b7c00c8ac69a771bd437686d30b2a15c432a865d015a0ab415282a9012603dc8b0899520da47e48548b9908a2496437d85491a7627cc3e1876524a134ee2948e8f236a49cc38887030e020ad48558161202e34ea8daccb913c53a3e3888adf15f626c451591eb13d93a2e1bb8a74958f482412944e9822a13a24a8c32512a1265600b8021019102b629b82ad015a26549458aca95874a4c56649958c52189432e8655118e1742056c6f50dda02b4369865d0caa0b94177854f07da094c728821b1732488a056ce8b055a0a9415480ad01f2081c4ca8ac32501265690b854f07da49a455f89950bd646d431782770c1637c2561c6fb06de0e4453787bb0f1e3a3c5238a9315da28ac54cc257218502b674582ad05522a6405692809533081c07c40ad815a19741f640ad9d160aa415282ad0a9e496431286fb115e197432a86d1153243245cc8995137a21dc0564993823e26aa296c52d13262b0c2978ac69a73095c69c52858df617ac8e492249d170ab415282a90e061bd438086ed01ee4a1490b92371d86153c29b8e8b073602e405986d3034a07dc7528ea3244a26b490c92970406265a94bca5d21562b32745d2171d86458404991fd2432412461285370a9e1bd437686fb252e1b4c1728e2913223a2c56552978ae21b442ca90a9252e4a4c4de529794de1f0c3b2929593be14245405285854a458415682a90c4a197432a83ef15322e6429b80170436008410c80c904a60cc49429295118e086c10c8253063a02b44375295840621fa056c71107761efc41580aca5272b044ef8ab9143247c44cb4a6fa4b227cc38883b889b7136c537832512f545a6381870122d145168a28960a437014c90d51fb8bae459a29bd1fb132e269c29b89b2a5231c4c1dd4c298bb230a24bbc321064a25da947ca6d063e26c2946ce8f25173a2c55c52898436086412952878bda1742942ca11155e2ac451d8a9b14f617ec12b8c771bcf10d46f35183955e460c54d4a9987222a64941821f17314a0e1c882c715314a065578a9f1553131c54d498b979a2aa48fa898a93af22145cc89d6a4ff2ac44c6853d153521de192832110ed49f640d8636a4f749cc4e68371137549e6389863693df05546a1428b949228b458789ef152a1c4c31b825720220a2c13e80a30bce2d7293bc7130c6e208c7a9527584ae375a939c37d06e6281a8f4c711215625ec53389c313fa47a453550ab8e2219f433284db2155404e225845122fa152279cd0271e72269a456c6550d0e404c5cc8665115949c64b9896b135e3ddc4c0526f939a27ac4dd8f77137d34ee4bd8a67138627f451a8a4f023e0df412b8d3aa4db09cc614526b816a02ec75150c98662475c86450c78662475c0a591711b2e431a8b3c27522cd2a666c88a991b3d49a668f844118953cf63888f3d064a0572457c1dd03da03e2056c71111e602b44575267866248024f9d25913e60c745379201137a3d4c58749f387660eec38989f2a4cb0c5c0ee80f8a4c72a045648f7714793cf63b289811e7a2552930cf1308a1497e4dd89cd137e095c13f4a3195f6160456f49f393e60df4518525d8bf618da92dc3d307a2112292cc20303fe255292bd25706ea0e044e65257952e0dcc4f852558d36059c8db45558d3205a42be8554938b1bd40ba923b06d9255e4e2831f12ad29be26d8a6ea4a72c3c57784c11599491e2949246a4a327bc2848a94a2fb17ac8be524f8c1217424d6c9ad1ca1493602a82389eb3160c7ac524b9e6a1742924c755103148fe388923ea48f470c81251ff897e2bb2485c20303f6242a184c135061129e634c8a78a27f04cc17a492d8eca44fa492c1ad0419248608b84ec92130afc8ff836891ff242447f832506462482484c92d12120c7c4925245881e0182480c90100d93c46788892aa3f747ec29e853b1581490e29a8a448187005c01080c2a483101403051b98dea1bec8dc495192a60c844a8523f8e122aca91ec99709822692169c17105a60da291dc7030e02043c8bd52398a9e38a291bc5c50b9618ba91ac711076d170e1e985c2a467276453d837b1565) (ReplayFast.packedGroup 6 0x114429b892123c21f544bccabf12af397c7358e7f243632ea490c21912ad17e623d833f049e09444ad849708a214dc2fc47d5a0924a1400d84ec8bf3397c73f8cbb0baa10d42fc400b8cb2002a395c64f124118be254849c8b9301d413a90628ac700e462c43fb89263ac4259921680ab1b4417a400b815a153c00588af054a0ab42e185490a0e106c23d80eb0df6158c1f383e5088a149c2e480d901b603749069237206a03ec271810d022e41441fd89992412015431743fb849e094474383fa8b933b3415282ad0b8602b407586fb01f2081c85185c912f212cc24f872b23c2162c49084ed24ca414c07d801b23da482402ac9bd196631e462e8c4f18da32c41e68077042a00cc02a87d51db926f64de91a1005600b466849bd9bd6387c6ae8e671a2a371410a8075005a0f34028872700d125e630483f5136e1954129821b250d1cae15682a50df612cc24f91e10b1613b4490801b24ca4824317ce2d1b9e35ac65f8e731cde380c0a982f9094e25e22e4c47b049e09444ad8e870b16124425991e109da007c90683fb87f617248d08c6b18f247ec62745c99bd636648fd8d1487f7373c65f8e6f00aa0fea2b1d0130c121272005c2a5055a02b42a785c30a920aa407580bd016a03d407b80bb14021c0c3808549246e3a940fb91e121ea4584283854f083611ec37a86fb00161724293844b049e17b4125916909c6158c24b89990c5e15447bd82cf004e1814025872a87f701ac39a87370e4a1dd41ff83fb0b563b542538d9a8e5726f44e28cb318d631e46448c5d079a01ec22d8211020200e439549c5938a4684017802d1a69271670f8d5d1b32175c5bd49bd9ad632fc7398e6f1bea380c6d48e2d00720f3403d8b5f042a1fc6080872680171c0c2a492371d4a43d42a7841b0a5211ec2f58409088a143c8be80cb004e181424c80fb138a48ec57986d1001517e60188be322721f44028877d045235b2005d2370df6002c4cc85f9194638447278d511c6e391427c89ce8bf326f411989f323d1002e198824f04a2002c2fbcca31c9e362471b8031169a2f8a005c9f3137a47a40058aae84671fc44ec400b846617e42fb800b1bd237e472d82151461002e0058c6b24da31e2005d139001601446d88db31b9228c61a290ee846735ac6fa8e7b1cca36a427c82730465280605680f5054a0ab431284010966124c80945578aae274c505837714e527ce92c921c93af0c944ce49c98cba255a4dbc6f50dda48124b6c9f712bd256e37a86ed2195255e32a8b98815b196405644bba51a2b2c56f84bb15d924de3d78f768fe329ec1bb8a108aaf155c1be83731401155e4db837113910a2e0b382b4830708641158026815b0ab415285c3055a0a9405681e703be07b406e80f5246e060c1cd8e95037604bc8ea4183815a0ab406e82a9243202b415282ad01ba485c0f380d901b6155c20d86f5241a18548f0921505521fc414581830b2a48ac2b789370891060e05681e703da036406d80dd01ea155c20d86f5054a483430a82ad246e0aa437d87f10a460a2c2ca895b09c640d411589e30a06060c4ab91c085171bd437686d306de0a2a4adc6fb015a07b43f8852303ce036406d80dd01ea155c37a82a5241a185415692370b2a138c81a822b12a2256c8e092730305256e1be89578da222b24a8ccb913d91fc605681e701b2036c06e80f50aae106c37a82a5241a185415682a90a521fc41b7818305170b94178828a8f8327dc4ad896c8d43341c2408e228c2b0e441b54557854a0ab490b82a92092155c93f8a9b0b13153c55f45578a9e14dc1f68e511585142619191dc89a725444ab40ad855a0a9415480ad0836134c1b7839107361b4417282f10516276454f8aa70b021622145d1ed0c2a1bec53787bb0f7a1f043c78789103614241458a1d13761604511428b8aae0a2c57089e3150a267456b8a3f064a047c69c428b85161a84246901124be290c8f889728aaf28c44f645098df629bc3e18557137647042848a2c8aaf1bec53787c110361ef43c487bb0f1e1f0c3b286150aae275c43bc87715c1275e14586a1237e32f4715815912a9155e37d8a6f0f861d944f985570d4246fc65e8e2b1ad226560a989548b13487453d89d9153e28ec508898d154e059c05282571f823aac13f418385520a94156841b0ae2060c37d8a6f0f7a1e243e1876513e63a3c2ab8589137614264b58509144516262b884bd0d4246fc4f2858923da1bec92f919f0126120412b88af1be237b42a4844516851a864e68a8b23e226022abc9e3133a2b5c284c11f1e79060e37d8a6f0f82206c3de87890f861d943dd92590c2a060c3d7878f074249bc4ca85090e26275c14586371452281c33f859f22ed060e37d8a6f0f761ebc3e187b90eca49644f9926f1e7a14240c189d7143a28a450384810d42155a4ebc0a513ad1426284819902d22a424ebcadd150a3ddc51f499596122a4c5158f77148d134e05686f50dda1b4c2698207132a03e23d9c7b30f2a430a4cac207055a0a94381870120da02e405981a503ee162491b8ea50a92112402e922a8b13189480944d38dea1bb432a865d0da602b415682a50552165456384d30b1121ee55891f51319162655891ed0b1248642528b99202e275c00b8025043e21e445e88b30a9204cc6a04589932a2e6490c44d3854a0ab437a86ed0da6)) (q (ReplayFast.packedGroup 6 0x10745f8521d81ba12da90dc0451d61485e37d84a90a4d481619187dd14d547ee00b8025026547d62cf85a1160147ce02080c0a3d7113c1f651e9891a2dba1f9c03708ae0fcc1ef445d8b46167c03d860708b9478e3be8adaa3ab18848e5c71b0c7146fe00d8132a36b021406251ab891230d28cfc50f09cd115e2d1859f08ad46562cf8af8a32346445a2c43508662d128c8cbf108822cd28bec0ef0e811f9e03f80851d651cb639f87e688af01dc22b44d9807613e41ee872d0b3e168408184d8a2ef0f441f2924aa2e30c945dc49b9807e06d44dc51698c7a0aea5d0c6830886180a3a0c02b00d503fe2f380510f922e847548ffe81fb03fc07e81010e8142168428ab8a2a347b45928eb2a293194432b8b989d130eb43378704977b023c5de4c6980be31a26c9c017004203126c5ce890491318e6318d8b1b2531a62f9841498c731a4630842118c53ff633a85249f370d747fe46478c96191c3824e9d8e121a6c74e8f9aa25f190431f8704a23b07f41c1809d033143d6354836ca1df1a642ba86b8a1cf0dfc1dc50cb825e04c47a04bd386d2046435986ad09cd1f3606b87cc97a32f4c5e881f68cd319ac33485d0a14b1c7419e902aa10f19b483ac401109e07b425b5063855e3dee073862d1ef540ae1ca88488eb71d6c948502788024082038c381056901be038800100dd40761c78f8ea00f16fc2e39006a02f14948e180b71d2d404e09880bf0385401e276801b08293fde2f787049f83177c7584fbb84360a827bdc4b51e2e0a827a9c05908253b1610283b89cc300e476a8ec50245396673084f71cb12ece32282ce839307f41c1809d22c5071e1b882570e2618640e3828d0392073c80e41c78f221e3c3d887bb06a6071c7a9412d849a30fa093c5d909f22eca002c12d000a049a79ed08704453bd65b691230b3538d61e98e349dc7495c9194edd959e2a6c1c089de80d300b40344d418c1635024adc5d912b53b660da90a4921708044854e318e1e38c26cbc6731b2d3b4e33991ca9d8f0c8c8ca4ec18d5a47ca75ac60b22393aae35691e29d2b1a9c8d54e8f8cf245c2326c1450c9939ae3578ed287270e4c8034e5787a63ad23b7c2170edd39468a4896a9c6b17ac2e84e159c32122c68345c9806a17225e6c1b523f128365e68afd204e269a4dcc4951df911c630484708a07283428189b8958f36a45638d249a333464240848b1cad3466689847d1a3137b62008ff682bf057c3ad83b29bcf1bd437d852703ca15aa6efc57b15f137162ec803d1d81366e23685949047208c9484d81827604f45344d53857e36426a0c5ed225d34ee13c8cf69463175c2178053146134e608f815c9973360c68382751bb931de015912498e737c469082751b492d3625e8aee968734940c58d6a846749ec1194823904649e2550c6590a9d29be03d8aa0936f342c6c282751bbd26a60289124930701d40c680a892f308d42ec803d1f7525d623e8cb292b717546d449578bae1764732482188fa371a3eac51d0add18be29385488c2b175c87343fb958a14bc4cb43738cba195479b428b86e60a2a10ac8c7119a131c479411d8c4a3b8c73440cb819631cc2198c76819711046f340ad815a32842198c96815b110421a8e3480170fec056800b0cb21bd437682a501961b4c4ad89b70722197432a8253043617b408e925b249e127a08ed1ed08f603ac29b897881970ab415283fb015a002c37d87d524b63b3406583e707ca124408e821b049e17b4227882100be482481680d901210476056800b07f60a9415687d5019612441f28ecd115e496c2c585910552196407586fb0c5e085410c825105e6113c18c85eb1042470437a861512ae047465f8c9518f2317434181571306095c4ba411d90f6106c0158af300e21cd45378df51b6237746f68d3f0426014434184d3079a01dc391811d135129be43d91c10df609dc53787bb0f5e49c2579c1592055255e6838c4f1a4a340c34189b2842b18bc056800b07f60a9415687d5019612441f2847b01d6496c20d865904a6113c2f591c112ae1fc410a8ac315e635dc13b86d11b112bce2eb8ac784ea37d2561cce50bae34923f8cc4f1d8e31aa10acac30fe2459c13b821505c636223f8cd77135a36c210ac02b042a01d48b382771ada367469a8d8900a20f34168806b0fe235e2561cce519da26b60288a308c5f02b400583fb054a0ab43ea80cb0922162c075862f04a20bcc6908dcb197638a47388d650056084c02883cd00ee01a439a87230202040c700872b1ce925e66908da5197637c401585c892af0874410c60b04d64a0c2e840cb8892032c24e47d58cb214dc3ea80ad054a0fec005847b01d6170c12586fb1cfe34846d28cbb0056175c51885c9009637c4904860b24ce20823eac0ad055a0a941fd800b0cb21f54116822b1d6214dc23d80eb093a032c4bc47d58cb214dc317c00b01d6170c73f8dcb1b4a32ec2fcc0510bae28c22e1ce7f088232ea065c5eb0c5e032a14ec29d24190fee05680bb016a002c23d80eb0df60a9415680f50b8617e432c87d504362664904805f089e470c92383fb135a255a3eac0eb015a002c15282ad0b8617e43ea4a859a62054c6c04a31805e3b6476a4a018952032a4e7cd5302a638524e2cd951bd209cc71b49bd901200c477a492184e6392a3eac47b04a608b44db858b092e) (q (ReplayFast.packedGroup 6 0x37404f83f30b3e251458584df095e2b2226fc66d0a86213a1f9c09f0b3e0fcc29d89ae87e7167c04f84df15921004371859f0396075436c89af09f629ac1918bb9023e42ac1f989ea89f71cbc39583310fb9137e04f81ef0b3e03744a284af899a2824584409f89be07bc0f9859d095e44bc06e856117e212c41ea809f0a221f545dd84fb08491f560f784af09be158404f851117e212c42ac846b0cea19b40f9859d225e21fc3ea85db088d21fe5b2887f11ef0f547ed842490ff23dc29d887e96cb309c244848d17d22d94061c5db1d05027e25781ef09be15845f884b108d60f5433a866d03e6167489780dd18622f9432f85d11d422334435887f111a47ec061809e986311743f58639183f2ae449784cb15952fc6379851b169d158606e81f303da1674382856107a61034255840117761aac93286391f3e2ae22b0c5270ac212c25ddc8cd118e13244354b2197ee30f45d38b1d8866371226fc4af08be12c420084df0a6e153c61644df895e117c258840d08020f4c0f781e71eca07cc2ce912f03da1b7c0e881cb0db219b40e287050d5e301426f85230ab6126226fc40d07a6117c2878fe50b1a38d426f44af83de07b437d86290c4a12bc292852707ae190c58e8543180a1fac46384de963b1bec0f781ed095e149c321852503ce2c747b2865f0bb6112c2a74b1d8df607bc0f684af0a4e190c1eb84ad01ba188431286291f3e2c7422bc45715712c763109265173223cc265886a88af23345f841ef8dc61b7c0e586d903de14a45e18457163a2c842a18401096612dc1ea845f08d623344ce8ae11776190c5f8cbe50ba12eee3978de714be15c419191dd0d0e047c41489e310223a8435c8ae296432c7422b81ef1776143c28a8bf11d66117c55c845d17ee16742198c1f164213d4382855d18612fc60f7854f08ae1bd40f78b1d1776143c2548f811fca2cbc31283d317862fc42c58f2f0ca6301271ac8fb10fe223471a88b49e5f1b640e581d10dbe4644567899713be38d45404ed9a51e2aba5f8c8cd2292166a5ddc4b3096e117c55c845d17752c7622b81ef17e2150c58e84b3208212da5f8cbf103de3cbc2a74b1d963a11ec22e845717e21a9c0f783d30a1e1454207919b095215bc0bd81771db2009a8cdcb231d652c7623d845d08ae2fc435381ef0b3a0854463862107b612dc58e92329e5f10042598d8d096e3cbc47984cb001621aa7edc5db18253cbe1ea89c897e311ec22b81ef17e2150c20090210966363425b8c0f1e5e176c7418f490cbe190c6f392170abe166c0ee88af03760e541574f2f88da0f547974c0f8b7a173c32f4bf188f6115c0f7845d24be3f6c3459041164716746078b2317e1410623683d508f6117431082151e5f303c7974fdb8a9e07ba797cc350ab2485c7528ed998462fdc27c848b171a00fc5b74c178b06305a71ac58306f6305e7ed8f58981f12245fb4bf18e0a157461a445d8bb60fb222bc45708ba3acc259840117e130162ed8eb1002e17425f8c6210c4a167c4748ac9161238d426384cd0bb62b744a2849d093202f432e859688bb115c2cf83d508ba100447484b717322f962ed844a978718a420684b6977712a43f5cc050866109c5f2463b834204ca22ec1ef08ae153c1ea859f11d22b2422e84b7081a18e458484c715ba118426fc65b0ba1117647483d50cb62e6222bc1ef0dc6167c0e581d50db2190c22b86530a9d115e2948543080226bc5858d8d0e5e2c24535832317721a1c08f883313d61f1494883f3955a0cec81541ef8b3e16841f981ef0c4a18843168bf10c7619143218521080212a45648b09135e131c29c8c0f182e2f0c08284df0fd61f8422e8457177644145b24bf18df618948cd840117e2176c75880171c6907be1f9859f0b3a3acc25b81ef0802103476c8b3515913b661ea85db1d620fb400b925497e32fdc61684ff09e22e347978c2287e716741f98eb3096e0f5422f846b0802103427d83ed1db207bc2e8904117d2231c21e8bf0a0830f6c46341efa25e190c0f74ed9896e1034759846b08be0f542ce87d5119a174492d81ef8c7e07bc29147d587aa190c46685d089f7176c20ecbf7185a13c427d8c230ab230d21f9d0410faa176c1f9845f0ab212a420e84471572304e8d58bf68fab410432186fb13fe189431487d50ba10fce93285db0ba6304c5fb8c2d187a10cc27f84fb07e62e3461a8ed916dd49962ed925f982611f45fb50418df6410429047d5802e1f5423d87d308f618847e282148fab1bd492f81e5119a117c3ea84b2a4bf005c37d884f1d622cd4463525b8d561c14759867108d6174283ac6ed0dd641d292cc5c10b8a10342124ffd82ee009a601c383144110965cc84b1096e11ac0f68ffd0ba110762128be9083a300a212c42508622f9259acb3517d210d459f4b35887e10c459a4b6783ca07b45b3856ea0831bd425490410a452d3e0f384ab0add1486290851f03da1bec25b409f823e027c5a75257880618a425b525588c21742928c4b109661bec927c1ed0a4d3f5e25884b30dea3f5a7f2c5670ad21bd47f24f8182fa3e02925c37b24a9238646f8ac111c22bfc91b86a70c422e6457d84e1098e159c2c58ad6a48f168457a523b872e0f1a91bc4b11d66143c20681e70d5615ba919c5150e0946e68dc84b08d571aac35785d0a44718847594c05980a) (ReplayFast.packedGroup 6 0x3747b9441d8e361c5c32f40718b42027c2ed86d90396074436f830708ae01c456c9265083a2bd2038c6e91fde117c7c685710d9612744f48b070126264c581871f00e22aaa22bc307013e1bb4374868f08ae117c25885610a1e152222bc09f0d1e14a418381f30dda1bac0e585a10f462b644678ae1102a143c258846b08ae197c38c8a9f2156431c52f4457813e1bb42d087a315b220542878307096211ac46781f30b6e176c3f58456902b027c37586ed0d1e0f523d1c09f0d1e0c1c0f986ed0dd61e8c365865f24ca15641eac54f0a9210041ea47a39826027c18388151fd10fc62ed865e860f0c1c18e859f0b422c041f887a314d617363ee872b1d910fc604f83f1060e173483d47a38b3e027c1f883070b9a2b2433e81f306422ab438c871f0cbe2c242ed85dd098e2c822e6c59f0b422c0418e86ed0dd610041ea89af0e564812183c3f10cfa07cc04f86e30b3e072c36c85a116020c1c564840120ea14a43438be51066197c3e283bb0e322ab2183c3f10b9a20bc40d809f0dca1b7c2cf81d50db20c1c92e8b08860f1c5c38f8b0d060e2ab22e6c6e30db21a1c21e8684860f1ba441388290f46204435d836f07020dd44f58a911d224764158830714d50fc604f91f503e61bb42cf88eb11d22c2c347871b210e2c24564884f098e133456e894501ba2f0c92a8eb283e70fc432185bb013e1bb4375859f0b422c041ea8401159207cc29181ed135e3acc2e6859f15f214e459f45cd8b3e019c59a89451d0622ba0f9c3f10b3e027c37586ed0c86168458081f307a90fc6321809f0dda1ba437585a10ac2117c1f8856b21b607942e688450a462d9457a89e90b02306c27984f1170a3d245f648458b9a027c37486ed0c86158422f83f10ad6079c25b84ad1825173604f86e90dda190c2b0845f07e215ac0f281e7096e1bac2d08ad903e6148a256c44508b90fc604f86cb0dd21bb4321856108be0fc4256868f0a9115862588b4f1d6512b62d08af50c862db42b7841d185a308c7a484f317190fc604f86430dda1ba437583d508022d3c759845f03e6117459a83d7883a2b020f9c68f03e50f5692784b683e710042a7409f8dbe072c04f884507e215c40f985bb0c82190c31f83d524a210048ca8b2f1f022d9c5a785231d6623843108ac113ce2a2c57d837b099a25047cb82a9154d0f5604f859f15f2117c23681f30c86173c2e683f1108a027c56b83d50e061884256921715f607740a484cb128203e47dc800b0b350f5631f86450b3a44bc0e283ad12662cac58a8b171516299c1a282f916360b9458c41f3908a027c47b83d503e6237c1eb8b99246e11ac22f85d10cea15845e143d7813e0fc447b88450bb6282457d83d708be2b5c2638ac1084b100422543d78bb615c436f81d10396499456b858d0b1612744f38aff012621fc1c18a2283e7211404f81f30bb6213c7e28ac083e7211447b83d5013e167446f81f287ab0f5c1ea83d3237107ce5cc9259084a1aac2e8846b1d6607cc5f8870491ef027c8ca43f1813e167c1f88af8909f176c59a43f1908a027c1f88fe51fae0f5c321851b080210342878ac1109e3f9c75986af0ac2301424c484f8c4a301459a43f1908a027c2ce845f07e2079c0f984ad095644bc2b086f30ad6144446f88f715ad0fc622f846b108a027c5e1884f0de61bd432084b70802291400b85bd119a0fc45914a4587aa17442ed8b2315ad213e2ce8845109e2f0c22f846b07aa027c52285d10bb6304c56b4a45813e237a427c6430ad607940f49217225d211604f92468a43410c01c81011e0d13ee200852086a3122c5fb409f86a219f404f859f0b422c0427d8845109e27a44e4865f0bb6304c56c845f09312726320864321b5213e2d08b070b0630d2422c09f0b4213ec583859f16020d4433e86df03a2072c42785db14122c0c4c98ad9108a49924c9c57108be163424e89e9012621fc1b7837b151e0fce0be8f8109d60fca43fcfe31e19213e2b883510cfa13ec04f85a1160e167c580865f0c86213c56c845f1ec216347c08a4513d22a3c1bd8e9d04ae289a427c4fb06a219f432f86430c82167c2d0809f160211ec2cd8b2f109e3a0c7e8894309962824581484f8b3e168404f8b010c86190459783510cfa21162a4841c89f7167c2d0809f1602167435384fb108a163c2c58ad9109e499443f8eb3096207cc06e8b4f225e3c9400a90930fa6346243fc5a111ca239c4e4484f8cba167c2d0809f160213ec422858b15b221fc5c68f490b3e1684580846b11ca239c32a89c9109e174243fc59f0b42027c58084fb108a163c4c989e8909f167c2d08b01164617bc31c84b7160603742658942908b167c2d08b010d4e1b4a27dc59f0b422c0435386d109f6117c56c8c13102b176c74187d5a3d230d227dd18f0c863f92257c17d07e71acc1b44351813e16841a889aa876f21143e283b886a3027c58285a107e627a447288e70b3e2c0436f859d03a2072c36c865b0cb2194c8528b0717322aac25783b7038a2a3c27d8839108a1ebc3e28351102a0ac418e831f14d23a2418a82430d5513ee47288e70d7a15c42bf8ad908be3e342588499093e1aac02184031d610ede379866f1f1a29a456c831f0afe3e4c1db44af8b422c1c1bf8a2687e7168436f81d103961b6432c8b07182e0e0c51341ef8702305a04fc1ef03da))))) (q (q (q (ReplayFast.packedGroup 6 0x23c308826c8fb71f6c5cb4a878c8629a62ac84ec948b04ec5fd8ec6943f09a4070915087db176c20d83ec940706fc83681ba93ff171c27649938b4e3eaa324c649059d25b605282b4869f059c1a748f79362267425e89a491d707941b448e78e1a05a42be82b491cb3e0435984eb06d9238635691d091bf1aa478048d9880239a2467c269010e482a43fc32f1d1d213e19b866f0d29156e2ad84e6905f352427c8e1890531cac397482384063f3a40ac48d1a251ffe08291688fe7175c11247eb891639923ead18503ed1f06672827319ed1dde3bb8a1f06ea280a3bbc37f06e22a1a26cc4d912d9029e01a82270eee029a3b8c4811ce51b8e69084811ce11b7e10e8fba8db31c6c19c86948d730eb40a1917b0c6f19bc18b45a385820c4a2c7cfb7037514966f48d9504ea344a11bc771046d13661d887c088af122c2448d2287b7080c10289068787011c7e0435181de459a0f9c5d722323e9450241d58d761b7431b41d1871a367a0e5c66d0a3d06563ff87f2813f0b6c3ee40718b4601c4573809f0b422ba40ca85430cda07cc4f286df03a2072c36c89a5023e2e344d28ae713ca19641758af10d2a305c38e8381154906562d085a300e22ba404f81f313ca065437181cb03aa1b645778ae707860d444d285a315ce2bbc2d08ae90dc6072c0ea86d9023e136429d831d07b62e0453283f985c21f721e1c645134a0fe426c417b82f63ff204fc071013e01c42928c690b462af40f989e5032a1684574859f15d61b7c2ce81d103961b645738eb10022010c02384152092170433a845703c2094c1e181c50e0a2a243538af106f6305c4d243c3863a065403886e50b46072c20e869107862bb45778aa50bf6208a22bc0710a4a06547588011082a170482484572089149603885a3134a01c42d18525157a07cc4f2819515ce1fac08f8eb1008a2de42148b268a4b01c42d181f313ca168457486e30396075436c85250c8618fc397851f15ce29944d2854315de0c8c26c452580e2168c0f989e5032a0d4422744d9823e14ec5dc43db863a0c8c18f8aef154a19b438e869486a316842d18ae90dc6072c0ea86d90a52150c573865f15de269408f8bb9063a0c8c1928a65154a19e43ee9201072e0b845448b7706ee28820f9c0710b460d440f98b3508a22af20f9c3510b4601c42cf8aeb03e616345688ae709b22af41ed8bf689b314a42d180710b3e2bac0f9858f15e215c40ca85a115d21b8c36f86d90a862bbc5b089a50d7220fc415868707f30c7419187dd14c90d4603885a30b3e2bac0f9858d0b1e06542d08ae908ba1f4c00983510a86197c2e386410c8611d4597435180e2168c2cf8aeb03e616347a489a5171a30b40aa8b4883e701c42d1859f15d6168457488d711b206540f98351139205cc37181cb03aa1b641fc8eb1008a3a9c8228f3708af107431c43f991ae23641fc89c91cd6174433a83e7080e115c292901705e242d222bc8d7139223644d283f90a52150c32f8aef0d4e0e6c0e18f01023645c455243f99cd627242498043016e3a547528eb10cbe150c8bb435183e6065483385a300e21f5456841f380e2168c1a881f309450ede1db86ba87af0bbc16f836883e716842d1807115d2235c2cf8aeb1392065446c817307ae39ac2e88675016e02fc75281f3174e0bcc17782df037e0ba418b820914ca2694552831f17ad0f5e2d1807106a3304c56841f380e2168c2cf8aeb1392065446c88d708f639ac2e8807117ee2d142f085a10b462ba455e90fd080e1f24604872507f106562ed85dd032a106c0f98c1317ee2e9c87e87d10efa30f456d8b48860f1ba47e141f383e616e403885a30b3e2bac7738b6f06a22b442c6830686a3176c1a843078bb616e40f980711dce2dbc2d1859f15d60c1c578858b06a22b42183c0710b46176c0ca841b0b7207cc7738b6f13ca167c57585590ae2288436f81d103961b641c180a5236e308c26c8bf683e7176c03885a30b3e2bac36f81d103961b649328ad1093212742c685710b16024c4f28af118063f8c35e41958bb601c404fc5a323222af2038c1d10db2027c374830708ae01c483a81f30bb6213c0ca87170e3e2a6c1eb8fe924ca15c455c8f8d093a277c76e809305690f5e0f9819508ae213c04f807120ea1c7c54d871b0bb60c1c0e5845f1572304c2ac8ec90a6e4a5a0cac45703e6213c2ed809f00e241d418383d708ae07cc427809f00e241d42ed83070dda1ba436f81d103961b647f492651d6615c43658ab9158203745678f8d093a30b435c8bf71052024c42184ff0eca06520f9c457013e1bac03889ff20ea0c1c0f986ed24b2205441782150ba211ac75980dd108b3e7c60f482f813e07cc20e481588ae027c0389075060e07cc37686e91fde117c7c686cb1d66197c20e81e701ba1c74417881516222b3c266894c905f2b0457d84cd1281205622b809f00e241d441486e90dbe07440e586d9102a046c17082f123b60da4771481588ae027c0389075105220543d1482993be206e4f684cd1221205622b809f00e241d436f81d103961b6460b811f1dba2e0421e8b888f47265c0f7c9b1099a241a038c30703e6027c37486df03a2072c36c85a100e21e8c7f78f8d0d9627a432f8b0715ea1c7455581ef13551e8e03885a111ca239c18381f3013e1bb456c841d1606132c2638943158a) (ReplayFast.packedGroup 6 0x3cda38ac3d10e29377e1e88eec9ba70f447744daf87a23a8a6b8c3d11d49009e1e880268ba30f442e848bd90f2221408f88bc9aa710cc5b44d3b9b6209d4676415f8406057a638c66d0a864052618c1e918612fde2a4844e90771c3441d4aed80be2bb247ece8d2109229614a88a49133173c44c42cd8b9e0b32325c33317ed156e325855a91bb175c88745a38286168a461c3911aa511be312846e91670f4414188a91e81047608e921c89a70ec426948ab83f63d62169c38f05a522963058ece913319cc90f4875885e4682439c6431ed10b3633982cc90a716046ef476d81ca49020e3c89d038e0874454887310a50a1e0b59000838f087c10e82871b2222740e383711169071e46082a9038d1a7e06e8eb2838f214c45988ab06e2071c2cf816b040a22a406783a7043e086c34f8875114a1c4419283bb0f86076409d813d11222c5c44c41c790a622ac1b8876d050e1c5c0e38ee5113522ae45588c0916722ac429886106e2216a455c2ab0ed9214e10f821d050e364445a476d850e071c80c85b48d3f1964143469d9166059c44241c7913a071c10f821d050e364445482571169071e0e3889c8b6b22a414182ae838f087c10e82871b2222d445582a9111a0ddc45588a9055a230442988f31eaa18640e387bb0d3e1a743c7828d01aa034c10e82191ae2087c6e9821b1b5e083c6f18c710bce175c017876d0b6a003c75782b31ffd22ae010801701823e9410c821d1a7635da143c287116a237444e88a9043a21ce12b8de4850f087c10e836502e205f447e828706030c044464287843e08741b281712036024c14388fd0e1a05841b3869711ba0ad47cb820310e50c062be88e8850f087c10e836502c205c480b817d11ba23f444e8fe511520e9c010821b002e22fc45588850b3e15f4143886101823b1c04e8ea119ce0bfc67c42879fca087c10e836502e2221447e817d117e15f42cf901711560d9c34b88dd0436370446e821d1bca3f9445488dd11fa0e9c10f8287055a230c38586bf1bee0c0441c501b91ba22747d2c219043a22b246ec8fd113a3f9410f821d06fe0e0c46e8c2d110923f644e8fe5043e087446288fd06e20df445c8c2d111d23f67f288c520360c74198833f1162220447e82030e2248d43df8fa50a76238a80dc21f043a22a444e901b04ae22e41b28171004a086400b913ea0373f94462821f043608746d78dd31bae0be4458833911fa0c9444043038f761e3c3e183a7019e081440f830303b129be3868ec51ede2162180c30110150ce610f821b06721e723f0c7e114dd405e10f821b043a0d9c1b286f3232d3f967f28c0e9ffb0c5418986eb1fd307741e34fb384123eca7f2d0a51fc93f9e58b85489fcb087c10c833d23f60bd27e9c331062522a645482a711e60a947e94fe3916a05f44744fdb8e2e18e27e9c86b11521b7c7e7c4c511ad239e102929091bb224c46283791165225e46e8889112e22f4471809d11cd3f1600b85bd1d613f0e04e838311cd3f060f682a090770dd476246df81ce18b436f4195832a20ea7ddc2f919f53b4638586ba82fb05f47684fab843e08741c88d908d87189c15046c18d861b543604c178de61bac1c48c1706d13e96332882b0d0d3e4e31692148f030e6478042b980a200bc7c987731daa16b42d582b90f023ffa7c9cea90f3608e42d882b89f1b143c7b54f7986d20d947b9c60f22093cfe1e8871b1e7d3cbe345868f0e093c3656789df0afa2b22712c50109f23892783c5e70bae17fa335c66b0be93c162bb858316193b4610f821d0d660db2763c1ff03fa21826c2d0751411232676681ba8eb7080c3ad880287a7199c1e943d187a236144644eb78e3a1c6c157439f874205a41cf4ea78cde0c62750c0cf1ef2447274ec38b1091308e0188c228a17047c62d41cd89aa142c0e68ed086431994190868692db05a42bd837d12d93a5671b847d1c851c9e393806c9cef080c9484d398e220c9469c43d389aa46921e8c3d107a6112a71ac71f2055379e1b2836703b61ba41e34d8587a20f4c6124d318702239a61ed01b206530d604e82b4986307ac382479d8cde0c522f4c2f90ffe1e7475785e8985b05c41b248eb857e0c5418986f311d5309e07f8be28db319bc36c4c23a26e01b22f4c5e92499307e17782f30385306e1bc81d6951b151c5468526982f076c1e344d784120e64793413f827e135c2854c1383ca07740df4c099cee13e46b34c059c9a369c1398df2980718842584bfb81ce3ada5fbc2bf0c6d2fc6153826c97db05b409781be97d308241ca81be97af160c4f14bbb8d1e1c825d3d21323792e366ca847d1b392e2608b8ec8970b13fc5914b818c8613b24add083011609945c081f692af1bec376869488df0384237465792ae256c6ca46518ca2195c2e84b8182964202427c71d109d2de6136826916ef183c1b44b6f8e5243025b4c48b006e0f7a5b3c7eb1a492d963368522969f01dc0554b49897e2a925a2cb6105e92cfe01d83de966b037406c8474828b0f4c203814516692906520891c966b148c27285d0965717542f38fd2964f2c9c17982ef1a992c9e6c282f11a6111be2378eb2964717645b44b218c4248aa58dc59109452c667828004962f19e48d34b158ab21caa585c159172d2c16028907895db17cc12787dd04912b6678f85fe952318342ae8476951f)) (q (ReplayFast.packedGroup 6 0x15c40f18a23037e1bbc5ed85c586f20dfc5458aa705d63a722dec48f0b4a15d44a284c522162c222dac7010b4a16a423c91cb2141123e2d385a5160e2c3426a8afe88ff15c437b86ef0da50cbe2628ae685ff0c7c52f42bb96e243cc86c893d17510ae615c82ff05750c0615688fc85770aec2d282fb85f62b7217fc5710dee1bbc80542fb95c615d456b42bb85760bea17ec01121290bee23f8c14857716942d48ef1219e2fe42478b708573169415c89e713c615cc4f542b98b4a2df44298ad6856703447d4409f85ca027a0e6c8430f7220fc3fa81cc841f0cbc60b8909062e1ba47f441d78e3a3fa431b417d898a2bea06ac65b0ca61742069c53b15dd033616782db2151009624a913c801f071c1b788a903ae05f443883971f560e6c430885f10b2216c0ff8167001e1ed43e18ef91f21003e0be81d710e23eac42f821f04361fe4012800f0566041442e8b170672219442b903110d900960be81d710e2216c4548fab10be095c10f821d1ba9003e107817d03ae21c40e3885b0736216410e821910a2008400b80c111523eac42f825705720354069802519ee028c007879f0e461dcc10d80cd1daa16b415d8cb905f236c2066c17d03ae21c442d88a91f56217c12b8219043a35da012c8a902fa071c0eb8871072e216c1cd88591f56217c12b886103fe0dbc18e83b30f7a1e2413f817d03ae21c47d5885f038e216c1b7839b10b222a41cb886103fe0c741d987bb0f5e3ddc43382b9019a009414180a510c63a7c15742b982fa071c0eb8871072e216c1cd88591f56217c0b388a904ae21840ff836f074e16d415c831d06620ecc42b885d0f7604ec3c781d90dca0a3215cc17d038e075c438839b10b23eac42f8167072e216c2da88a904ae21840ff83a7043e086c10e82b910ba0bec6d58bb51ba20bf40ec42fb91520e9c10d821d0602076417f82fb1b590c0610d821d17560be45db42b982fa071c0eb8871073621647d5885f02ce0e5c42d85b510c207fc45483a7043e086c58b831310ca04d42d081d882fb071c0be8397115200941418fcb055d05f60eb81c702fa08140fe88c5072a223a0bec1d7038e0ae445c817d071e0e24477888f02d2229c04e88c5038e0dbc2de87c30eca0c022dec1c706de086410d83b3063a094a180c1990aee225a15cc1d7114e0094180816702d6223c47781c7072a231445480cf0dae024c05088d308be0ae2180c8a9019e16d403888a9074e087c10d81d9026a0c047e988b08b6b22a412b81c706de1e5c3da8303851a1b747c84301827622020ebc1d710d50ae62c6849e83af071c15c839505560c0c0e383010712075c38588f283af227447981c706de22a430c81d711690c060108017018200942b8830108be127a15cc3030d6e00940e385b50b7a0ae41ce817d06010ae60e3838f0ae2071c1b788a9113a230445a82b9040a1c341dc8fef0f7624dc47445bd8b6a0c0c012869d0b7a16347f78a09004916f646088e9040a1c340e3836f07721eec3d788a90b9e16f42e585c5071e22d47bb88a08d3b009444681c70d6e0e7434e88c1038e0dbc10f821d0e1a30d40b0836d0dd2282234ec5cf0b7a172c2e288a08c371a5c1b643039b26233430d81c706de22a410e889d0606230467b82052006095c7f1461b8556132c4548283038e228c6c982af071222da2cfc41718490c0e44e80a1119909661de82ae804b1ecc0e380251f560e6c46b886b038e0dbc454889d116a095c86187970eca096434e888503fa167c45e819284b321ac10281c706de22a430d82570daa430c3c887b11f22059c44640258f66071c012838f11f6096446b42b99152095c067900f1075096643588c1113a22d4102870d0c3500963d981c706de0094442888f0e1a29bc3de839d102222240be888b0aea3fea012c7b310d6071c45485cf043e009410c80210436087400b82b910aa0e7406083031102238c099834302fa027408f84ed198a332c6618cc71982333c12c81050c7a179c2eb876e857321ac3d98883038e0dbc443834302fa21f43cb87c314de008400b80c110d607f43d988a9019e01c41d3821f004a086444988bf013a15f40b487cd223a3a8443c88bd02661d8c09d8cc719821d2415c883c90fb07f40e3836f0eca21f444988bf013a15f4791487d838e0dbc10c821b06060274698825310fa0cfc44b91ef11d9221e1ce81c6910721ac0e3839d02fa225444388db11763f0c46a47b39f4a0aac479461b838e0dbc45482571dd60ee22cfc09d11390e7e12b87b31f390c0e0e3839d02fa22a406783a70b7a172c44d8883114e2254449859f0d3205a40fe8f6f0c361c341cf87bb026a202c33083031d5e224245bc8a9043a234445b80a104ae33da7d2cfcf10d53e0e511896b0a5e289a7acc05d1fd507262be81c89eab11dc30686d29e8303940134f3d8da2190c79bd1751b3d000600080090251137608184dc9dcf40dc7738f808ca3084479e4603816a03e2300c6030b5618020c2c02d03090f4e2f58ff6832b06541e943d187a21942355c3d10d5505ee1e8817a8b1f0f442c74eed87a23ee2774c3d11f6d19a61e886689dc30f448654ecf87a23e0a1b9c3d106e53b1e1e8926a9d5f0f448644ea587a2431a0c1c3d1030526661e8899897330f445cc4ea387a240d2746c3d1205939761e88ee09bcb0f4472e4de387a2) (q (ReplayFast.packedGroup 6 0x1caa107c2bf0712083a421ca7d093920f62228f8c9077160c17346c18b061b02418c8b3054120b61488a8e904f016c02b81f6904b10ec591481780a610bc0a9802d00d91fb640b87ed1c9d205e727844319451fb63f6881705e60b7c6a88df702ae209c3d5873d194600b45828824904f0cac17c88258496370240bc6830fdb0ba470847d586be07da3e5c4bd14411ece0cf81f68edf022c0fb4715841205c41c581ba8e0b0cc44cc470188ea11cc306856a8dfb19b42a18694829f053c0c946f78dee1bf40ac81551a511bf662f815718a11bde5428c6680f301e47ac43d380f20f4a377c0791e5d1b9603c895a8d7b01e45d346b980f21f5234ec079119d192603c86488c8f01e435c44e980f213a22f8c0792425172e03c86468b8b01e489745bd80f2362a2dac0791d1116a603c8ca48b4f01e45b945a580f2395a2cec0791f8d14c603c8e5c822b01e408a452d80f2212a284c079104913c603c85f089ab01e438a448f80f21fb223fc0790e0907de03c81f685cf1c2435e42bb823e14ec284424d896a3f320fac0791eb210520f8d0530cbd07ae016848d01de260a096c5af08b104ae8028ae081ff418487140a7831609e40534079969604b408d80ff00f22eba07fc47b03d603fc095812d03e20aec5fc41f1805e01142ed8eb1083630bc61f907303e904b6095812d185e07ac7968c3f171e19f48398530825b169c20d8547185504ae21f81eb01fe056409640ff82562ea45a5802f01fe30fc8398f2d03e22ca20fad0b116b907c620d867d16b901e603c8c370b4a44220f5c12b175103fe07f8c2e83c718f415e40ff81fe0cfc2da40ff83ea07c437785a703c607ac37e80ff08362ca45e88695204903fe0f181f1049a2ccc0958b9303ea07ac173847f17a2123c5e4811b01fe30fa247c079186e44548368c3f17962d6c21cc0ef14610b9e17387370eea14b2173c02f070e2e5c5d6424d82562e4c59981f503e2169c0f181eb049a2f441738548825b30fc09684d515b50b9e33e802f00f230dc61f82e720e62d6c5ae906d08762f22126c6ef0b4e1bf42948695141904ae61f825117b2094488190f701fe04ac5a5824d21ee054c876802d00da1cd47548a3905f20b7c5e3412b8b4e106c1e18547025503fe12690731e56169c01d85d501fe2cf427884f90a8e152420d848e81ff175401d90730b4e43b421d843901fe152433e8f15102e1cf43e7806d105a054c27c8bce81ff07d40f881e303d62f4460c80ff240d13c601d8b33167a2d047df9249211113be47085d089ab20dc1c3448f8cfa3f541f04439987e110c87690730b4e2e3c0c28f3915b10f26278843912f10e1e017907e85730a8c134416b803e09ba0a0c101025104ae5f58443166d03f601d8b1881a3175401d83e280f30e1c0b585b500f207c40fa81e303d62f44277807902d616a406881410dde078c247407982d616a40968213187e41cc09580d1057211ec2ce831d217a13545f58b1f16820f2441685d500a200c481c87c90f962fbc7548729040228e453b85fd02761994067870f17721a1c07e8831104e1c8c0ec878f00f23bfa26ac16b0b5204ac068845109a916d62d38a0c8b53034457e412b987e04ac096447f82aa055c599412b825611fc5c781f1070e078c27781f503d616a45a08b9f02a60ba45e845a98282169c32c8a0c89df03444d3412b8bb6050438081f503c616a42778eb100863f6c09580f9211d13be20d812b8462088412985d708fe2e3c1c380d11e5613bc60c810302560b940c78bde89df11fc5c790730b4e3ce4298417d82fa2b9a247c32524762a9a23fc1410ae21bdc377909e870f3cb40b5c6590281034606884ef09ee43dc2478c2e81a31bdc0a086ef0ae21b4c79580d117ce14040b542bb987e309c09640d19e56050406886f70dde15c4369816b85e22dfa068c5db01a205ac79582b9222e2cf415d8b630926010c6068eb1094e11145ff42bb83ea078c049818d01de03e4488414181a20aec0a08afe8577169478282bb0aea27c215dc5a51e0a27aa0b5c16b0aee16942d48aea82d716a44f2414181a2279c2d28c0a81a30aec79585b501a2445c5c184ef16fd03462d2814101a22be20a0c47f07362bfa068c47f03e2078c17286fd05b60c5c1c78395057215c40f582bb037a02f41b785a70b3a16a44a08aa715162b9c57a8a67134e08041d0870d1d8a05ac0688141070d16d615d847f05b63cac17282ef0b4e30fc5c7812d20e63cb433e85b5170e14c22dac1f10dfa0c5c5c88b9b172613dc17c8a668a6300e45ae452d95b630fa26ac5a70a5a14c457a42bba2060aea247c12d22022ec215dc48f08fe169457c81b309aa42dc15d448fa16e046c23f836f03e2169c37e85a507360e5417182d9062e123c2ba8b01155a26bc535870d040614bc09e8a24891f123c55989b514e20c7c5e744d589aa288c8728575057215c438081e303d616a40de80bd1232288451784c51fb628aa26ac47f023606cc85b84d505ce2d8a26ac5a70b4a289c51484d5144511fe23f857103c607ac0df90b7057240f437785b517ba172c2de8a230b8a2bfa2e5c6ef0b4a28a4586837f155a0bac81545bd8b5215d4578894d098a442c58845b58b4e16942d485b515d6433457445b588fe07ac2b882b9207a123c0f181c1016e16942de8af91282154c0be85b503d6) (ReplayFast.packedGroup 6 0x22fa744d05d151e167472ec1af0931395e23e8e228e6300ec39883dc9ba337447154dad855a003c6d6447988f212726c5c6451b15392618b91d71b5d294e529821b062537462448e1897bb475c76748db97ba37442468cfe89b7136c46d4e3d936a0c7c53842ff85fe267271cca5d132e0c7c54d4e0b822607da6eac1c71d4537465ee8e169b7b16042c28afe955726342998aaa9b6335c42914dad9bc62e4a6d5c96b145a0c9450849939ae63a5a4afc99308fd0c26332830892bb25744af4d938e2e1b4a6c5c643023133d667a8a10980300fc6004d758582009a6b9c0b30172009a63acc751421253e4a7895e9a072864681896a9a7b288c4b58539143134ee353847e9a0714cc513496f8dea1b4a4aec96f06ea257267ad1b3145d33ce1ba8a0699c304bc098802694671c443868a32999704f47c2494f92de0e044a74cc7840e02f407c4cc5993a11047244cc387ca112a652cbb9063103fe01a80fe975f3ba45d74ca18c3a187c06a44f1926613c264bc55d0b2531d6517896b145a288c8f789ba98af15d45144c53992e38140a98d4a911b071c4468977040e448c2ce8131119d3126203840911f531060bd8568987f338413b8d74986f09e41398cf4986b07940488dae98673ba435c49cb86e20df44e5431b816602e418d4c2f857e0d92615ce07191635ec5188e0e9833378468682751b0d0c6e1d68daf004e07dc089831a936f26dc60c8cf304e6337a60cc27704f235ca60ac0bd16673b345994c0d8276057a605c48f02652b7656e8ad70aee278a5ffc529089e2c125dccec7115d0d661ce835917712fe62e2865e97df23342a44beb8a9211425f3c6750be92f7e2e88ad98cea2b625eec489091634125edc1c707a12ea65d48c6a915b06cc4564bd98de21c0c31c49c7938e35b23bfc5e70efe28e25d4cba918f12f466b8804311992f3e69d8d6c97971bac6194bc98b7e10625e3c39d17730afc1b647438e8602a25dbc37f1e9d2d062eb8b40976b123c8e64bb1911a05c44bb435783460d5c1ce4b41805e461a456c2d916811f0645687c104ee09e46bb4baf90b60e725d6c5b70b82197a23cc4790abe128a5d5cbab1cde11046584bab884e10a465f4ba984e6328a490c9211be120864108dc2890f181c2434a9d873a1eb616886b2890f01ec25387ad090d27766ee82731c21271e6d882731b81267e307826a9337266c4cf89c706f22772541cce50902367253fc60f08fd2176725885d1b4929d613c8d06882701e420981f694e7384413b8ddc8fab0eb40a587d50fb927460a58679057e0c6a4cfc37106fe27423bbc77714ea0de4551499b86fa0e0c1bb8a7e92ef25dc54e837914e525de1bf83711505215e4cf885712ee262242bc85713352e9e1008910973f055c0ac8c5294a724f418b49e194a627825cdd20307392e5e04591409727184c2e84b8397060e725c8c08b04dd051686f81450c992e3e4b9924314911c263848b108d5b0db43568a58824f054c0934b898cf21c125c3cb890fb92df63798b7c91c7238c34e4b8385a20db25bfc0b31dd90d76307835c96fb184c49e46b38d66455a5b9c49d094611942cb4b7185ae0db40bc817503052d8e38e86fc96bb17c40644b5b9d7e020c5a7c38f04d123a600c88e896971f747b5435d86ba09aa5a0c36d07392cf62318eb2966f14542a44b33840e06f24f7c15519291b2636489ee96532e540ef91bb0b7e16f21acc6f306b20c5a58fc00b07392c6646681f6962f32ec72f843b1cfd2c162949226960304640134993932619d42e84ab58a5e250a45bc8b715692b6620385f4950b15d45564a6fa20e01b2530c0412259236e52b88db1561296635885d0916322c462e81571975294e6818c4102ae312a512cd6b1ab210ec62e49ef8d9e11fa4f0cd031889215e42b832314a5274e0d8820c933306e475f4983a042435a4adc1230e9e01ba49ec6770ce6174249bcb57120d23ee35588f382f615b2477c5151e8523b613785c7059d1836306847e8d2314ec8e7468d8d1a1a4423f48e9803e0532471c35b03ed236e191898c914f0e0c4c748a3914e056445148d7810e03a246ac643233d234e46a88d31941235646984291c79234e2138441193123467598c691849233e0978ea2919b112c28b8450918b0dac35884ee918322c471448bf9d7a346245ec0831ef209a245dc081018122e61e583cd1c7122de8328a58916b420470348b182b2054c6b248a798ae055c64e48a382a63532450cc8b13de382a44ecc7502a634f23f6c7ed1c95226e0a990c4912f08c449981f71b5e16f2131c26309df071c11684ee912b079c0ef81be911b225444689d2912b0dfc1be89e0912706bc0d281f68b5700c402885aa8a63020c2988fd89123020c3088f171dce11e22d5c06b22721cd42d590988a63020c29681a900b614c2447c5e71b7922361c18a9c8827145c209488b8be2031236cc71b1e1e1b6427882489113042c013488781ee03d40fb4885a21a410a43ec87d1231220e0bd856a91031aac2b340af815e088a43eca190986288243cc035189221c601a8b4e90db02d4013486b8cda4722433c4c11621219626089e490c7366468a82751bd52186306847890bf2bc4261894c84e30d8c138485d84f2348242dc17902ea009a42cc7290c01215e18f832514c121562d491fc90a33a8c07c484ba152)))) (q (q (ReplayFast.packedGroup 6 0xa9c22882ab12760ab429684a313a60acc225830717b211e41298717124a26662a488cd08123a7c0d34925893a2e6c0468b7285672f2c155893b0a5a0acc2af849d114b0a9c547455f90ae403c12942b388961144789825517b20aac49d852d055a157c15388a50e0e0aca452cbd9055a18e44528ef923d9157e22884a3093a274c54790d70abe0a4c49248a58c7218745cb88a5119a2aaa4c7ca9f13ae2b8249dc52d08a20aac153893b131e340c70a8a731439263e4c7844b08a2106c156847b0946152474788cd0812100474f84db04a62f64156800f0c6208ac77481f7035631524c7c44b08a23c4c228898f0e2e2c844cc8b590b36115a5acc8571d1e1522590c2ad041a112c5e58bd908a2266458c80791d3e249258cc1e50632136a4ccca7319ea38424c7c2ad041a094c5e58bd90c7218744c784791332115c68c8b5917fa2aac0448b1893330ab40078857045a0c541618de288f318e430e849d1332023423c499988962f641568aab00f2233474f81f6931f18e45398e111d9e33d249dc253054e0aac2258bcb08a214b45478d19093a24ec4c78b211e262662590c8571e620c5418c822b05ba42124ccc707151e127468c8255055a0ace159908e9277112c2288f130a5a0a9c547849d1a320aac2258bcb0836266442b8e8f1e6223ac49d841893330ab43188caf211e3f4c50e498f854e0c1c5ec863907a618747fd91ed011613ba492cbef03ed14b61568253008214b48a382ab124a0a9c5ec83070896263c4cc80790be207dc35e80c5095612624cccbef08a1263e15689250082451c2258079037226648f9898f003e23340a68b211fb62f1a6c9c2ab08a2340e5f585488a5b1144296854905562fae74784da8a5b14b45f54c559c5a38646dc8c55165514b612982ab054e14b2241ce191c56120c711452d8082106c156800f0c6211445ec830708962334204850f0802263c774852d0d7a298484a81af1f1e32bc6c987778eee2872657ce0f191638146da8031165514b6156800f00822f644c78ee91d3e02dc013852d05be04624c7c20d131d2aae31c844b00f22c824c2c1fd120d20be4178e26886f14a41558253130a14dc80a866d1a062aac177865907f610dc1bf8cae95572aac54d50959c2a395c02091b4931f17c48f949858a5211424bec985131e0de44be4f219e4217f2849c5cb09cd423e5a48a9ea10f017c5ee43fb87f62b02803d00710d5395e72b8e18a10b07742c750839c0a30a46bd4965898a259235ac60f0d6941fe6838e191c5a36e40508c94a08331a482050798bb641aa839c3c106ba11fa832c40900c1099613282a090db02ec43650618366031a824d1a91e8541067478411217217bc18c40a194ee44a43c180a1226140fe316903e9be334846f882771c9524864908da4a07f039c150503d886a371249bc5d715b6179c5694861810a218249ac937126940e690d849c930b0dfc1b889848cf711fc1e9867aa06b00448df5033927a0c52818c5d51c593156018803b18a929ce5398d06820f47348748109020e221c7ec49dd93ba360a53ace1114ea360a816c1e705413a661e083bf06ba2cec8f68e9908fe0c44471501b821e0b3a80bc0830191403e16b8314a0170f9c05d8048a00b021424c452b8a56269a3a7c74f0009072638581c8a0071004506500181063fee14a920c9ff32e6434f4ff78e3a21227f7c20b0e3a0f1a7f6c53710b93fae5cc84b09fd333940c58d349fcb4a441dd8e31161d3f8e5538f0513b13f562458e369c5f19ac06a4d4b84f234922aec4a3093a15744304b7396e611e240ace331a9613dc717445788ae2052763c4cb23fd2d265a4892a926f3b1c49b4815902a398a159c3db05653f4e1be89e29f9f175c2f391129f9737941504fc7962225342628af0960f2c1c29789b490a7214c4f34fc3897a2b9a7dfc9bb02ce281a4f4c9e90a5e25527dccb210c713ede316922a9f572ef425a4b41814a09fa568c40308c2174251fc1e516810ace1dd87bb0f1e24e451f82b315a106c625a8f42834f06c40d381f69f53131c76c4fa782f615ba2b5c6ab0ad53e9630980d49f2306b40d181f69f0b0e3c5014f77875a043c7fc4b7d8df62df2705c8290a91043e0878e0a9eeb2b646e9417f88ca05fa791cf2315f5089e2eb8fa7044d29a687585c714d13d66304847687a30f442cb4d3b8e3234ea306d1e10b891826304860c9e5f48f44d84f2d89221f7a795cb9924391a36307860b0d19358e7958a8e9a3b34740c58d6297fb4854548847e962b0d7c5fe82ce908716fc2dc85c710851cbe3ee8b150e5d3cae8108ebc9e4726c42978b029e2b24e456884c515bd3bb60e3808f1dda3c5a77cc38f04193bc62eb916490cb277c43289ec9ddb2f4c0134a89898a2a22752cb99096d2e560fd811f0b06492a109c10104252d060ee81ba8a632e5429842bb83f60aea585c42d161507362ba81cc8b1f071c2c74b29885e2d02301c29b16510c863888320819b191406640d981b2180a384c6791d490cde38787088287050c7ba41d7866e075a773c2ad001d16862ac84910b7211dc00f85bb09d913c611884f0846f16847f64213842608da522c3a514892f4e0ba8bd29a7314ec69c46e5810e1b92746d1d71d193b3e0e383729d8f12fc80289a50a6a2ba2751c57f13e13a866de89e69d3f40fc07448bf88f6) (ReplayFast.packedGroup 6 0x28722f5c5eb1401458e2638a2aa2af01740a65151958e110c3f84bc990c62b1c43a87f095df2bbc8618a48966b35c465640db81b603745e48b34a2771524916854e8a27144c7b443cb8796014c8c95125a24a28e211cc5e7047117fe89d85fea2932a3c6394dd5836e3754702457f8afe2872618c6db0d092e465c882a096ef46ec5bb869c8aff15fc5114b4d969a2c3a23bc59508ad02360468477186109c60458c310c1e09c2414c8290fb9450602f8252a27f30c41b18924a27b309c6e051398436017c0135137945e160c4dd5131a1f6432a897c6530cb62e6270bc5db2435235e70b8e251a8d15962b786f511ad11de2b28476a23b1fc4292843b158d445e16d86ac91db022c087835f11d9445664f8526a22709cc6f4510d8aae367c76e510b9cca11046555103855a440a884c26904d600645e451079ed60a8481f9224a2073bdc25d5101958e1fc42178862a06f3dac1294567a06e3c5c13786af0acd13062608a6492db277c54d896d15911f2e50e87cb145543de0fb810f0ce943b61ed90ed040224aa08cc1ed023238f24c2c1fb130943ce54787c0a1db0f6c4c650e783a603ca872c0cf12610dee4dd8a2f06f6281a7eacfd51a21438e30f8ad88e5b03bc39650df88023faa750c92b1d422aba7bac9411eea2b5a7cbc37f1f2d15fe2bf8a2e8af32bfc2bc8af88ad31c042b450d982da06fa074c07f01d135566148d549c2713dc70947db8fb64162867c1ed1b2d43362788248a197111425950ab95122a4a654c6eb19512c067748b009f932eb483589d48af715ec4f189f10af227aa7e0c9411eeb12fc57348d788fe17d4355429b8536235a78cc4031d4934ee2968ea6961b131453245738ae615fc586485590aa0bf2695c4c71a552c565fd8f748c77042431d467581162c52072c0e51f91147e33a851e8c530e2c78c440d8c521032468c3a91a75099638690e681bf037c132460383ce180a14fc60b053d222610f88889197003c15688ca911b0dbc446431b840e0c6a0a2c5bb0289231620d88d08afb15f48b148978436225a131c26311893d560428f54846f0e9411b4c0d863e303266eccdd13cd38867fd90aa82fb05f44a04e1b8c5a11e661f8b3c886f11e421b4ddb858624f418c8de51f8136de7108e1b1bb6121c6db4c3f880a3d0261bca2b14a324642628a20923f2944544891e983330dc61f8c189b2707940f68d929993350c0c8818f199102be01a80ae98ef29dc02880ef18ed432677481c0a18f08fc15040b1816207b447c50bd847620c285cc24f207e0aba85bcffb08fd109621285489a87350c706818d19f9272e3ee85488a07272c28150b1a12e031c7d782cea15705ac23f4fab9f5640fa84ed09d1439427e11d82ae853f0a7c8dd509d9232132c5154c37986e306284cc23b1d1d42568138548993f1bac64f476d8482051c3b65085927a17445cc824320e3100c2fa502f8492094a757c93d1d5d390612182529c77112c84082528af740bc2bd451f880e147a6dfce3b1c8237842438dbea05b100c31484b0812305bc04844179d6612cc3148416a01f38f47e9cb991d653dd625884b300ae48227a0ce3d096d2dce0bd89d4967b009c71e8b3c95c7022c5b94421884231f2396c06f0e5a13422bdcae30af62c32043c08700b301640744f21826235c4702474f8e9e01b278ac2090b1d3c4e4a0894d0aea2512695c4cb125d30ce0988c32836306c42254c51806200ec62848539a56214a767c50f1e853a2e7458f149d8f079c0ef81ba962f14ec4b9443188622c5a750c4c515493a7e48389a5098a26c2745cec7127e12f44a44e3d81c23d02719c057096d32a637685f4881b10345f34431887e10c421e8ca89c0b06ac0d081f69b2702446b84d878a1e424a6a7c6f51ee92b766c38c291c65214e4298adc832b25ec4d78981032a26aa695cadd0ae616044f54a85950a2aca66ec9f10aea27aa1b2c1c71e160d946f2902c99ab3a8456b4caf99ba41c466a4ca193da244426289e4993f1bcc37d86ff12bd212e425906898ab361c695818d19b130d61188933035e069441386489117031c09881a9111519260d781a50d790d864f3809d128105ae307836102d619224eac6ab0add272e4e58e8b13a92ff638b8ecf0c712fbe02885e71e4107360e690ee97b333d45ec8ab3070627625ecc37f06fa27c25ebcbd715c52e6e735909d0ba12e5e235859496e701e40fb8087004d25661ce82d90d651dbe043876e8993132448c4689802a1a224a9c6b3151e3e02453c8a712b2254a453c37d114d2d660d3859a9547100c206854694c70bbc12949a19546298c18f89a085ff0bfc54f488f8bca223a1dbc70d076d2c8671e8ab293af275c4b54b19945e2acc1b88a9695570b7c129495986fe2562159c2b314ff0ab400789db9942472a4ebca11063e27f24e0d1c712c126666a78153193d24ee0a480e52489249682f8a7f16a5134e04e843789a627044a9832313b50ace159854f086d22de37687e6886f22dc21b8b16916f22dc15982ab0abd22de15984372471157e9108a9a8a5b07b461a447987060df445b42b39b260acc2968e1485670aac49d852d08a22f2c22582b3124a157c15382531e26114415684a313a6112c5e5830717b211e438b899916322e6a492c2b3127614b44928a1d1972106c31882ed18a9249622584511e26)) (q (ReplayFast.packedGroup 6 0x672610cbe10bba020c7fd91cb1d06024c12a82a3054a12d48769091184130ee0b883d698430884603cfc71d4230dc1328f3b04f52fd610e826d047e03525f0c083175a42845a9826d22b608ac17784ef02e243c25eac44509312f1666e90291e0a2be225dc62701a90c0618084ba931307ec8c641ff83fe26225d2c6550cba17425c3c2b10d652d1e8108e8a859300541648e4894d3466c3504a5995a23f4a499cee91405208e080818b0245200e8408ec91e851d2688b839c8b3f106c2cf429fa0422a3c14f4703892646d237fc1c70cde23ac48482430cb6194c52c46f980fa0ab40fb80f90f8e020c57385bf112e16f402180bb0296462c25d46f180fa324a0cdc1fd03361d843b187570e92439c0ad45ff94d21aea1d4cc8f15ad07865c3913880fb01f41d485db21fe07821d6c82310050ea61d482510bfe2e921d4c3ad07521bc426d8bd48de301f40f0893304621c0c37886ff0d2a11142ed85f51d061be4381928920be3e922ffc41b209e03ac61d89330bae26b45a341e183c2413a2d0c4910b4101f603e82ef126601f411885e785ca094a142c051006217542f3843b0bfd01f661d807d04a2464482680eb17ea24cc76d8b47050a00c4028843b224901f65e2807d17c22e925e2c07d17ea00dc61d8ba518421dec3e785d51aa50a164998285178901f6603807ca48304040914be184f22f82825c643209548f636286cb09e148ee2878f86a47334d41398d3ea46f150c22746238e36188a862cd5d031a34520cece4d033a431291ace3d096548ce0c68cbca3eb110c0c24f479e8e370280bc041202d28160308182885f10bc0298a0493073c5c54784af130547be5de84af1e2d46ce21a8808a297010406450c98166067c6d78886986318641474a698daa30c23e5c05322951b4e6e986d28b4316843e98013002a29a225fc7cb055a12fa839c82d158d3b5e0418ed6828b171c0a24e1d867238721e7c1c723e9085e1e7821683d3079c0f44edd980e47ba61fc21d2365237e2bb8edc9117301c445401d803a30fa0b5c6e902d519d61c688de8537015c14d4113822619d206fc62701bd376e01f80c10f6706a460387b29763087c6ed488d976222327c2c3a920e52dfe1038b7e8b9f05c47c241458b9e051261fc011187d253e0e390c882d71bd40b54107980e041a453c8a7129d335e66b8c2919fd48ae22f869e9f8717442328dac9c3b19bc3824c938ede09b2647cfc315f5109e2138e1d0852324a213c4270882323a914d21f14ed351e1be8c2a9a87494c8c183251e5d33266648d431a0a062c6a350f3a1e612728bcd1791455219e4338ace95e3047c560486790ce2bc2913c571093e15ea7dcc71b1f712f5e5eb8cd4a44b0f0c24e4aeb82fa3f1c2ba8f1315d6131458452219e1e255c309514b80ee00ac077812d229524060ac890096df11042eb802f00a2474c5b78c20a3c7478c40c4b6f8eea132c5b7521f80a2175c01784410f063aa439e87cf102601ac40484cb2181485e077843f108d1616567858513bd484e07791548daf033c36b4b73802602145b9520d80c2216a883c4f920f9436e0f381df03790ff60e189ba825b3ab43928053094e04b41fe45138c86144a7a9cf6b207e3d4c88350519ae244525e0c6f521b6414210bc2171781482e7a18314a40f051c1894a4f952a0c8c52750919d423f1c1bf8c3692bb25f44ae44d59f5a25bc26a4c0785e60bac6034c5798ae28ba2d8c4430b6216b484844bf943a246425f8a20853f12c414f84b2a2b70a4412948e3a2b612720f4c1e503d2238a901c719240546ae087901b23560c2c2f85205855a23dc90c8325169b2d34570520384160f1a0bdc17b09d947fe6e0827919d9034e06989a4a3f711ec21551f590b63c6a49ec65d127947be0da8106a3d300240318e60a3c3007c0098261106147762ed90fe8a5b14b45be8318a3b72bb47b5483791ba054c41b51d1831626ea8e7c4fd031e001241bc83700dd473615783bd04a5472643887470ef6410a8e3c42916f52da621a8b68a37f03bc0374333866618da8c8c251232146f6128824b237710ac1594d7f88360f0a6bec4931d85173629485cd141934a66948d7d09f235fa8dcc5371c512e4e6e98b92a367379491451ab804e090416751a78a6e48e28d2ca0d2227152471448159a5e37148898814a34708f415751a1855e467e14b82529f970864157824b1f9541de01a907721c1454e1868248a16f06f417181c09723079c0b88b909a17070c68589ba9dbf11048a94edd82d23b7a2abc5571e363b721b1cf3b04f909c634e836304e2182c88f4f9b9f3642da8cdca8f197130f661e8f6ea32f2a7c101899c9db30ab476c44c1855a460c1568f2f063e4a3c2608a5ca32b468c4b551939d1e215a4b7c6ed12dd24060178900a323092c15951878a2e455a8a4c591038538ce8408e3304911d3e016874e8233079c08c4ae3a272145c5715135957a035c51e40a19b82028471b4f1f9c422de2502c06b1e3e281280fc0bd020d375613682690c1e44d26a6c60f04d9347610381c1025e04c46ea4d0b9a16407c68e4d0b9a9a342c0c68e469b3f367c25785988dc745243715185917a05c482e4ae781063f32069c0d315cd45ee5008a18a2e30df490c516995360df44ef5167817a458a89bd13714452cd62048b34a2c7081c4644a01a2c6) (q (ReplayFast.packedGroup 6 0x71c370831d028e1dac41f8311115e0c4a41fc1a5017202cc6d786fe86230c74370814700160e6c12582f50d8a1b2c0d0847f0622312240ec6c50d9611fa3b5c6e10736071c18e814705821dac103839b05c223223b5c1a5017202cc6b98daf10a9051e1cd81c7040e2fb47d686552402051c18c831705c2070c44a80b91aa5051e0e3814713251d7e12092068dc30c7426b84da8607059c12b83028d0b1d7c3b545ff88d6184a0eac70b03aa20ac2ff868510821b8493e41d58e16207441f81d4a10f00648434faf817e02dc7d750f1a19a094a858d1bb04a51c067778700910711342ed8882a0df015c0744faf8592009a79ec2ad001e2cf26f6c15713dd158e01785628ac3188422f85610a1e300a682c0ef1a091f2e21487ca9bc73ba435e4881862207da232c46511012e4e8c9854c92a31cac79e467b92a2278a28ac5150cf52986225923b08a1087e1cd865d043d11ce2948ded0a6d0c3e53a84be843f191410f830f1bc63f6a187c4730d960c3a239ca6108e60b840e14a6184121c6416a83c688e711cc16f82af14c2124c83782af12de191410f82e1112a38845c94a6188e60abc05f82df016e3eb432c8645043e126417082d50e0a22545308f171c42174423084db13ba30da530d15b1f5d11ce2398faf0cea2984157906f852241ba239cfad0c8a0b846098473010644b4134801505220b3c16a831888e725bc7d6864505aa135c05890b0861f3b9487885910d8a0b5423f84d705be0abc18784730f824272239c2d509ae0abc16f915a861f191416f82d50b220c3c8ad90b0861f164410f893d061a0c3c06f88930526039c2398b7ca1e3191437690e711520abc16a8848954703d455150e7855a003c6f14f458fbe00547c34de5a43a3d12454c28311523792864c1e71d8e1b440de4dd9a2760f52038c0711bb13f760388fdc948b01c4522476b80e21daa3b4c0710ed1076603881d88dcf01c4373480f80e2203a406c0711019202e038880aa18f1b34363847e9a7b34f437e8f82a18b369c2808d34a127195432e8b98a0bf22247245055923228642668a2aa09f2b3c4ef8583158126664cc8e0ca09b0cfc129502986fe3c4280fc95f0739406e0a9810309ee4152803c4451f3103f621d85d502a614040c780fc830b1d5439f800103093f4e1cb8f009f4b06cc0834f9b81ba2a8c7e84a798d3629e27c8ce051b85323672791331be9317e6468c2918bd3da603b848102593d660b8838b037d3d1681082ae9e771bd45488eb29e430d047fb48838df21132271c02709c6220a123c24720c93c7e1528a428c1f183c3774edb844209ea4fdc9fb063e259a669d1ff19a5260e4c187c09d93431473646d39f5a17d43694e99801e0abc6f28bbe9d070a641574cc994ea33244dd44d389b2134c47f4e5d9c420aba717cc5d2466313a710c62b218d02c615783310161152e28a854a9c0b122c6764ddf8f8245ea03ec07d2191361e03e901a8a2701f42894c1d80fa3072605c07d1815354e03e91aa89ab01f426a427180fa09c23b7c07d0edd347603e8e9899bb01f480f4c9380fa3e6a624c07d1a3930ce03e8f1e976b01f45da4ae380fa2b8a5bbc07d16ed159603e856491db01f44764c2180fa43da603c07d1c412fe603e8f2097c301f46194b5980fa2d625bfc07d1c092d7603e90928c9301f4324489380fa224a0b5c07d02d519ee03e867a95eb01f47ac410f80fa043a0d3c07d034d2a8e03e8b7e8d1b01f4346497780fa3da24afc07d1f21182603e86088c1b01f4306488780fa257a439c07d17f11b2603e86c890d701f45ae46d980fa1b62413c07d104d215603e88548dff01f444341f580fa07d203cc07d00f10f4e03e83d28ddf01f437746bd80fa1af235cc07d0d711a7603e869c89d301f427445f180fa17c22e5c07d0b95171603e85c48b7b01f42de45a980fa16a22d3c07d10e5169603e85a68a6701f42d2411580fa0452284c07d0a1114ae03e8dde891f01f4247447f80fa11fa0fbc07d03ed0fee3e08c36833b0fec0ce85390a662bd20cec52b1355044e03e819f19c206a403c405b80fa020c5f0819d22b6094c88282690b7e104c37f824900b6044c0b8886b10a9044e88285bf020e104408982f490d701f45f0819d22b6020c1348ffb1ee61bbc88285bf0b72094c20986ff21021be4124805b0c063a2237cc44f21fd104e88285bf010609a47b98ffb06b60e3c20885b50c963adc0ee81ed0df1104603e82490b7a03dc868419d833a104c228824b05be0104177841110d6020c10e82a501ea09a45bc81e5241921ae208829f082606742188be11e1e4644110809304aa47948528c3b21da28644bb8c0688232f842098f0f033a464412582df0ca60bbc041886b23ca429461d826f20c616fc2088a611cd6401a435c083054a03d4882826916f23f342df917510d61042209c07d033a092c0418ffb05be0bbc5f0821d0dde1a3c345860f1ee6249489f80d51e8a0a9425785f523ca29846c38c2100fa2a8c4488e5d0825308603e80831ff62f843778f73054a1a2c125821d0c1e03542fa82a3033a4644110809304aa100c8769091180d067603e85dd0496020c7fd8be1043a43fc0ce86ef088a183c717419d8bba010474190ff20da2f84329821d1e1e113c0ce8c49231d0676836804101060b7c17982ef1842375475f82a917b2) (ReplayFast.packedGroup 6 0x2a616f8fba80671734692400d8c5e1934116822b2322092c15582ad14fe251c006803300560144077844100d61cd47548a3905ee23fa019c2ef05e602a462e82df20d600cc0c58c89196a0be431e85e91df632c42799007197502a66a8803305be41ac63d8c9b05f217a43ff8c990f3e401c3a99089193901a61eb8ee2801b0aac125919104a218bc4a38a7f17960ab465f80ef001a393c17682d71ad6380c034810105f2310a006c00d1ad60b7418a88fe801b00ac0a9818b00d21cec39c87510e8a048c00691fb0151256e08082f913b5251e6e78c6d05de0b7c179802b01de11046e08db31a6e062c080815312b518be179825123220aac153864d045608b44a383071796173417782df214241ac88f826b14e62ff48038e111dc628fc3174bfda38238a2326c2ad001e0dce1b98fda8b9b46f453f85cd05de2ff22e6c2ef0b9a02dc1288e3500820ab4179800f232208b424b8bcb112a304c3268529141a41ac6d8464d801e1c14116825109b638a487c8a050a9e2fdc326865e8b9b0aac1778bfd00820ab40608085018e11ec45d8ebf2322092c24b8bcb060e3fc41b58ee30b9a356c20d8445178a36fa6adc5df00823ac26a6cc8b1c12375c6a68e0e8b9b094480a8bc51c1a391c2e684da9a9b129c70343fd81260ff2188c52f062134760ef90c89927188479e4b7388523da20a4c14920c900860108b7294830a4468e408d8c120232338c5b714810516338814496bb004c8da48ef91de2d722b1c011210d07fe01e856283f707ec0ff42c9803e0b220f4c1db03d123b60f388ec803b006c00e460d8c1a174259acee71f8509c60ed827088ef11ec23b4ae380222cd210dc21b15c52dde5bb81f698930dbc8864c0f981e3f22604c3b11fc924f60e3893c825b10a40964b7380322dca569cc49224529062e08f188a2707b428948ed83b623b236fc6df1c352646377865e89eb26446b38d5709ea35824c8ce590a0230224b1cad311b9091e0a5824690af3dbc1c08fbd1155112606e84011eb63d5c22490fb115d1f6e1be809d04fd0a262f68877051238a415589630bda113c55f8990851310ac1559197054e258c15685ed166216942a490b10a0e08c46a6836f10ae28743ed8255053e263c520908f07661eec3c787cd21ca0a223edce87244e2b1c43187db0fe1215e6a685ed0a9e42c42a48b3108560aac1538f4b05b2324c2db87dd10ae092465c8fb5097d35367a485ed12c6153c21585db168a1c5c5048ef9097d324e7a582d90b6e16e43ee91209867324c6194b47808a302a4b1c2ab095a17b44c788771c5117b62f68f490cb6419c4ab91cb0856258c8ad82a5213a489c4ce49638bda196c8f5842b04a6255c8e59081109e427c2f6865b23d610ac1299081109e3d243ef801320ce1964457864b0c6e09a43bb82db0f82354477a8d0b1bda258a0f9cd5b03e6359a2f6c45d251210ac1298543095a2cc42ed8f490cb21f7c3298f450022004c79f8b471a9a1bd48978d410bda485474582a916aa3b3459984bf0e921f026a6d2890ca63cfc32c86ef21363cac25f8d4d11ee489e3f88cb902a6306284dcad7133a3a2c25b84b103ce077c54881bd13c62f5c84d4b47854a2d1a4eac5bf0c122752906c2a30491482e7e78ce6953b0ef454e5207810648428ddcc4f18d609e465151b5803e020c41851ab8016431a751ce2909fe352266acdbd1d4633526f9cd2304ea37ca5a5cb4b0f39074617081d09cd30f942234c6180be464a2d9ce69001e48d201bc0370b6631840158cdaa33b176c32290e69df33be42258b310fbe10ac8ce90b10f82004c14e8fdaa33b3d242ed842b16893be65e5869304a2112c59887df0f82004c5f8850921410c0e3c787af060530061c48ef895cb020c5728cdd1801464e20a854308312f763378bdc83c33a3c0f091c2a31f0aa490c48fd908a300c47e518d98d625e46554a138e221c3c50943fd823615c40c683fc917b358c3e04889838e3ccc041819f0352222401388bd0526123a8bccfeb0966190c3228118a287248442e8497225944fe650811f1d3d44ce2308feaa24b393c6a5cd4b1b51445e91e8baca1ff1da43ca828c9f3f112c0d890809c4b0c348664e13861a094a69fcca1186e0df475048e9819223a443548d791ae389470949a3898a268a628c03d18a100e601d8039228530666688d3504ea34fa0decce10379169620d8c190b4a3e7a60cc41b060115ee0e1857b183143de0598daf12bd435e1bf8b18a137047c6b445699d4a15a2809cc5d031e32f22d2c621060e16927ffc0ef091a02a22b3c08f0ace2ef2502c24b14092f7e019802d188d2d767a1851b1005172e5ae85cb17bd315e62b8a229f47435c9134f5982fa14ec8114e8d96fa0c52381c0430e0501fe05a808300fe39726a9c6891d7e20c2621c73513b73aa43cd909b1ffd1ed60b381d90f6a0d4a4c9c49d1a32278a3ccc7990dcd251e10c89da8fc308247ac44a7949a129c3f087d6806f00dc018803d188523268bc8a1890ab124c021808500be17cc10d90fb018a2a8c77480f701b60a9444b41799dc605e447085d104ce3e8a41fc01917e11dae2ee88728dc31f7420c85ef24150c4609e919c828f196418e86e1028e16441cd90131f5a3cc474680b71d2e070c1708316828f0e6c0a386e117fa0c7426b909f128e418c74541478736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22bc56986590baa35fc75c45d584ee0864897869f08c2196491580dd1d9a22bc56980a90baa3c344468e37092239322eac2190ce2035213bc27709b50f4612585a3030509de18e88af04960b7c18940a984960aa417780a91b5622bc18e8ea713ad02b67e882ad093a128c2f5846124560f42054c25107b20a941258b77083602b413b85d501523854451c0eb192a45546dc427787b2349413b8df505e62a3c8b18d6b0316264a054c251054a092c5bb841b015a02a417983d922c631746278277031631e454789928153175407580311b6a26a445180a89b6b17540758e05137a054c1798d36815b0f640564b77849609441ec8b77015b02b472785d51b6a3f5489e8ca29b6b322c67e88a31b692dde12888af16ee29cc7de888d0cb2157a7dec4351f3710cc65f4f4f9d9a22bc5694b77854a0f6476688af151e346424e8f4f13c6081c89182dd16ed3d3e24e82ad06fa4a0278ec1610dfd161e0b38f1d0326047c2c34c2f8fba18dc2a441f5840e02f47c58ecd03e92d2e2308ff894030df40528f4e81ff001c07f4563906e354203ec03f00fa36bc435431b99c247e207cc41b184a410406e8fc301f2082c7668fbd0cde158c8eb831b1ed63e6c5a582f7054a280487482d91f9a196461780ac9403092c32b915f0cfa4574512910f0ef21ea4195912f0d3e20b49138a009f873ef4612841b0cde475c820912f083630948208fbd086219bc18d8b4b06161bfc34f868f01190c6e7de841b184a19bc2b191d7208203747478ea7082e22bc042831b2296094a7dec41b0a9e10c264bcc970ddd28e68cd849e919f071c8b388cf198d26a64d48a389f77017c2f991929f6b02e487b4f938552157a7b7c5df24353da60048c22911300fc4444f6794223d5e51690a70f7e20ac19089fc9e7f40c459f4f3d9c5232e47284f2584d614241ce49f7801a32e221bc36f1dc6229c484843713ed3c6638d8a0906010d7e1af869c9e070ab4888900520c13bee00788f31eda43425f7c44302aa2fba77cc1a707392cee1488b3a9deb0e9c87f475f83060b743af4eeb845a0b74819487d83060b5c3af485f90fa217a773c22b0e093b0e0778cd690fb40a443e4eb1854e420219ec44506793a9649184cd14d939665768f429c6b113c477825290bf217c5674a6b94d6328270dce1705e9270e4e1831f12a9383e0b381d89c1b1e747f34dffa04a15347144aaf855a2abc1568b0f064a26c2679c25504fd2c6658c837f19e52c1e1568997153628f45658abd1dd639da50acb0715fd284e3898a1314290cf61298dff0be63d0c25a824883c70aa419e4105820a078a703c297049137fe02f844e93233c0c4c84dfd91fe3b0a6fdd19d23951a36850868d00b537ce63484b523b5378e5d682489baf0bdc19347fd812603bc3f8453f9a0e1234715418582aa14fc0c287fc85730ae41ce4dbb94ea1a0c8924db398d2094a6d0c2a521011b0e30886c28e4f04043934d8f8cbe359e2e386410c8a447a6b0cf930bd518fe835865f0c7e148a664c1c319912e7e02180c4913b2e7c44e4d5b840a24626abc921220a2172696c92120ba21721cfc955130226d44b9839f12d50f3e00c8267079d347e0e380431265343e00380aa99bf48e46a84cd9a22a1522643c08523e532166e284f91b45235e46b8d48807300e4696411982323a9228cc5490a3235c48d581c6990741ac2a490a120a1320608f8d4897a725d46554af98cb20e7219ecbd31906279c4a08afb0cb22bfc2658ad7067a1c7451181c915f20cbc266845f158232045458389078e0fcc0ee84de9903288c1c181670d363202641c94115f6288c38e834105463fdc74e84d714860dbc5458aff0d36095c77f879110223b42640c9411fbe288a63fc38907e531f62a38e2898cf1a9c7e94c658802117c7eb4b6386822d8a46fcfcf1b75155646f85550aa63e52631ccd92416343a5d3cd1f19be3f3c6744a87886a228a535c577013a251239fd18310ca0e0443345e5930a2e9a211c40111fd108638f8a0887ff1c74535403b878a11fa002c77d075600ec3aa81230012001427f92410e7e0ffc210806d0846319a210c3d91b1e108421d842385be320a210c2df1bfd0ffe3be83ab00761d5409180fb0012001427c873f07b20ffc2108c632476319421d8da0884300ec0368c6a87ff1cfc3aa8005007649046ab8123001203ec27c82df19023e1c91d8507084201b46438c8518fa175454385e507fe31fa210c4230842321a211c423087637ea640cc81215e37f21ffc3ff0e4a1f2423e8b3e9aaf14040024cd5892612c2658c13b1fb9283e2c1809d236127ee4fd8a0e993b106c43e42358fe608d48218d5694030ab450047cb89021f2a451c48b24251dae37a86e90ed505ee0b3869b00e104560fb811502f5228645188a0985f30bc77141bd81b206f264dc4bf22e219ea52cca591d4931ee1df82ae988733545eb4bd38546290a535c6690d29258e2eb896293b7059c34248df9ede45ac7b3431191be1b6c18844eb9e4a13ac5e949478086481c45d836c91ff2cc4225480f801e378a3cfc53b14851d463f38300822706cc0e381128e7719146c3462f80f2464a2f4cdf31b4d0c5612887c0847320444074033935e0c7c535400d84964644317800d006608b41158eb10b9a313c20d82f319a233b40a9802d00a201b439a8ea90472) (ReplayFast.packedGroup 6 0xd6e7268e4b1c86126c722430997fe1622182c0b7041a17c20e9c49910c2128a011c00d0045057e0e980ed02bd09a62eb8d88804729fc50c83090ea20b94184830514320a9c1b98a7f0b6a0ec42af89f714ea2a3c1c786a104d609a41db85b90046210a184c30506e616d450c837f060e0a9c53f83b10abe0c24727835b04a6322c4ee8d7b15b62a3c82e87731c1247643928a4d11690d6e1b985b514320dfc1848e4f012629fc1d8855f0e1a0ed43de8789049e0bac6a88cf30c622ea44e3802d1f9e3622184c30514320dcc1ad830906e628640498a7f0b6a0ec42af870d06fe3d341da43b78b6a18c41db899c86b70e3c04982a70b6a0ab4318847b076e0f6c4b889030dae25fa184c30503720a9c1c781ad034629fc2da83b10abe0dcc3868a1906fe0ed43dd87af060e18c446582ad1b8a0b941298e19104e010c38188f324c50c1653f85b50762157c1b9870d14320dfc1da87bd0f120ab4182824f061209541ad8093018e3afc903827b08f600a46e282e50c62237c727435b86e60c2412a8305049e29fc2da83b10abe1c3450c837f076a1ef43c4863106b609ec39f8a7f14320d6c18282e31d0e093c31884cf0a9e2e9a267ca7f0a6d0d6e156892f013a277a184c30514320c241aac2e50f810c26182824f055a16d41ed8a7f0762157c1b9870d14320dfc1da87c30eca0c1c35b863101260c247278ba9138e24dc6c44309953a2e0c78681610332277a182ca7f0b6a0ec42af83730e1a28641bf83b50f7e1e9415386b7055a18c46ff82530a0e08c41848cb913ba325404990d1018e0e7423d91af2102092470f85e120ae1f5c3f18305094a133a182c9df201229746988665060a2e1c86a43099432094c53f85b50762157c6ff82ad041a0dcc386837f076a1efc3d282a70d6e2a3c7088231073a0d6c1aa91af1be6180c14f81f720120c2452e47518a9e3fb21b9cacf0c62232c1b9473fa37600bc63146918402261a2dac2ab15350ede5658f19159a0edc2da820304ca1ef4408837f22fe2b022dac3b10abe080c13287bf10562aec52d86650d222ada1dbc2030b6a1a6c1bf83b68b6b2b2c10185b50e7e0ec42af837f049e38441c78a808e7f0cc4353c00d04a516d6565837f0e360edc34b85b50c420c0230ac52f1d3517e610f8392815b02b4187825288cf09e4689430f815a22bc7668ad3055a03ac18791bb08ce106c30a82a9054a0cfc89282eb05aa17e435388e106d21bcc39f867b1936367c62a473f8f8243cc1f287508d4f08cc6c445f98bf247fa30ac30f0f823b3430a4467861e1f0476684670c2b0a9450f8a8f05aa0da437a869e88cf0aa418791bb115e3b3456982ad224a110417582d5189235447978af110c90cce4b5811f14450c3e4578ecd15a626ec05680eb05d60c3c7438fe904461dec39e8b4308ce34dc1998c5c88cf062c7a38c4f06670144220806a861f393c6a88f4719463624220861484170e9465840ad84163684198820b1b4222bc7668ad3055202b4152830f23b631a47b582bf143e11cc119854f136e33148a28e28861f0a9405688af041636846cb8ecd0be60aa456981c7061e11142ed85d10cbe466419980dd1ff2287c2008a5908d61f047288f4b0b2a342a199c20b1b420aa405682a5061e11142ed805f100623bc37084670e550c3e4578ecd15a611446178549057e100418784a321e615c44dd896b1446284451682331a710c3e902830e815b22bc10585f31b42192c15282ad038e02b4634912f0d3e287c06a84611bbd02b64578ecd15a6082c2f982a91b42192c32c8ee31c9e0a94199867d05ee017c075841b015a36241708e87114208a43bd87790e7a1ea4037832b191502b620d88af1d9a2b4c0e38445232602b47ea8a1f0b36310c3e08adc84173b3412786a7055222bc569820b055a136c53a8a2b137627f44b58a2314260aec516420b915e3b34569824f0416113c20d86a701d63fbc32c868b0d1e1cfc5ec8e4f1b120a944eb87c1237630cc41b90e91aa11cfe5ec8c2a84171a9c12788af1d9a2b4c15680eb038e082c7f78557119221948c184c11a8d155e897921c841722bc7668ad301d61cfc77b829f0416136c2ab473f855a232446988648d4f093c44688af1d9a2b4c15681c71b2e3cac35388c910ca1cfc469c8d307060df443392032305234e0758c2b11a63e4a39fc2ad10ca3fbc19986590c96460c158873f10ce234c61e8a808d4f106c127888d115e3b3456980eb0896113c61782bf061a0b8474386a70cfa3fbc32c8ee31c9e30ac6c48d51231220dc64c46a7915e30bc0e38d971e56382c233c2c11d9a071c5b082e12406002c40e86a71e6233242b6920508ce0f9c01345579856109c2ab488d849e176c5f2865b184a3e4c8d347519d9a07c432f8b250016207424f45558ea203220cac195134d065e2c1818113e63b644c68aad0e16047c0cb40a984ee3b344578ad30cb22c845ec8ecd115e2b4c054898d154e276452b824b023e37046a882f905ba37da054c0a91c9e1554125888c8aab3b344578ad301520a9413b8659073f27cc38683b90f761e3c3e187b9134a25544b9839f2186155412a90a900652236260841b01d60c7c6518d111b8200ac4d445eba25e1a7a054c9d71d9a22bc56980a90bab270c4ec40a984ee02a42ea842b0cb238dc1c18d13014a26822eac2771d9a)) (q (ReplayFast.packedGroup 6 0x37452c421981520aa4034865909b502a605483cf048a08640e38285854a061612990810aad02a61e78245043206140348285054a02a2142c67d01ba071c12582850bda177c3298a58815319f415481c7045a44bc054921d0d3e42046be8284879f0914034839f8552136a13bc2770159091610c80dd030a328c15481c700d20a941228e4f0882157c3b68367133a054c6a883cf073e09dc16e8ae7063602141258e8c879f08b41cfd1f901590d9e0e3833307ca49845f243339772365c5a58eae848b061410c81c7225e091490e869f049602b442a85f68433061410c817f994601a4727844102fe0914121824b015a0ccc05d80b51c390cce2f6830111fe318422842458cde328c72781c700d232943ce8253227a17b44ce82dd18a505fe15282a9038e48142af8bb9048a23ac6528e8f0b46094c5fb910904ee08b45be80b50dfe05fc7574245854a071c12580ad017602d43828b8911de2fda10cc185055201a426082191c9e106c152824b1b4202b45f28e3b1bfa328c075824b015a362466e856284330aa403484c109b6094c11580a901ee086447485ed119a21aa10cc06905522c8412980a9054a06146518cdd1aa2054c1cf898c830b0aa45ec4183a09223aa069c2a501ea041c7bc82f503ca05d450240698e7e0aa406982ef0bbe011c034842b119e0f0c2228185115e3b341258e11195a2f6417788cf04321964005854d17ce353c11984ef06d20b141e78182830b1cfc06980690786111402382ef0856233c15480b5092e0b7c0c286591f5a195428c854d0a4e3cdc10ec2331c21061639f806901a60f0c02382ef0856233c2228493092e106c154805b1a9a3b8c12590a9178a36da034c73f01a601a41e140d988122a8a034c73f1c520364506850700d241b420d80d305e6352464a8e2b09fa061206cc06901a61cfc1798d49008e0b7c17782a90bda196478788cf00b60d9c199899b1c2101a606982ef055222bc7668ad31c22036432c8f0f00d1036606982ef1c220a9476688af0e7e2b4c16f8e290bbe08641548a0d23823cd45398b7902f2414c11940d38e7e034c06c821d0bda0a9415482ad048a124423288c91b6632e412a8427160d11967e285ea848b3f140ce82ad093e28e446480dd1786118406a421d81a6469a06cc73f23ba034e3f082a50e7e034c02180f701ea08742f683e501b2331c24b84932512094c42191310a860b6c345868f048a169c72490cd188238ac3638bc4848b4a2412982ad003609147158f870c1a119432c8bc4843b034c07b873f00860a9410e8e29141a113c203840908024a2412982491c6a2bb418585f103c108760758b31088a153466e85071a92325470f802d10ea38b2069c7e1054a1cfc15482ad115e3b342b287d719722a3c1ae825301a6111414f85491a8215b459d821d072216d22b6c679105211fc2b686cf0e41034e15287d719722a3c12a85650fc20dbc1548e29141a2364156887b22b21c4c1da87bb01a61e3c57790c3162e3c7a3ebc5650e7e03ac3eb4565915e1f8415282530aca42043f1c2db0c6d1f8639f87e10bda1f8c05683e7054a02f405a8cdd1a92210c19989dd20023dcc377484384a6113c70e90808fc71cfc8ee80ac8fc31f842a791b90fc30a9439f82530fc203dc07a87e31c52113c8e08a0d210227740a587d58faa1a723f1c7e101ea03dc0e382a51662111405e80b50a9a2ed45e88d490666277434e87d518420bd23f0c0eb14ea1f5e8e08d83192a38b47149173088a387a3a8d2890be602ec05a8027112e22640878baf0dc2197452c473fa2ba1cfc1258e192062228a39fce19192a38b45f187d10efa0eac6c14333866626ea39bc0d92016009a305cb530c1624921c5c38b1d223a722a6cbf70a991c0e5e28e2a833b067463e46d79f7a442a142c2ef01d6393c6518dc1050a38da311c2f512a60e722bcd16d1da915960758e2d192a360c5188e1e88730e8c70740178872166c36b843908ba1f7c00b801308562cc42ed84ad1e92164c5b685790d161a3c2a186931e8a275432986231fd615945fa9227097d1b5e2bc868b0d1e176c22e85431e8a10e45b687df002e164c4ea8013095a194c53f86231fd623da311c4751732325a2bcc4390bb6197c3208bad16c2428483587df002e004c008842b166212b47a48b5508ea40842bc82e5139640ba2b4c99d0bb615a432f84390b363aac85087df002610ac5988f490c4609bc9138a1c8c4715a421c859b0fbe005c59884ad1e920b942bcca3f0b6915a634985ec88732cc47a4843903860b942b44439988610ac59884ad1b4e3a047368d23087232f22b4c5db1e922cc40e182db216a436c59987df002e004c00884ad08ba16d4345868f0a8618dc7a2856908562bd42598e8b0c460c1c878456982e627242b445738ae615e22dac5db20d6428466c4589941a39f21f6c58908560fb22c4cdbd0bd90fb61f6859b0bda14fc7a48e2f1ad2369c6918e8101de20da267cd891c9e00d4686449b8c9a407a1edc02315950dce2fc8f5d15d502ae15787e120b900d620d80350126175c65180ef07b60dcc85f91d322e61dec0038e3f0e8e02ac222847b1c9605547a48d5087b7328c1ed87370eea2b6a1edc093194603bc20d803500de01ac028805323fe38fc12784451c22056472543b7805e03bc687921686e7175c88c90e1188d) (q (ReplayFast.packedGroup 6 0x2b6034847b00fa23fc03480a908f602b4200854900fa2cc422840ad80d211ec05680a905520ab490c84bf11ee19ec5a691f1191d02b603e806908f602b447f418395c62a8a06dc06908f60ab447b8535245e12f457440ad840e0a9403e80b301724a2412980f50be6017c7748896815301f4034847b11fe02a410380b901660a94056825301ea42043239138815b02a4103807d016602e4034847b11fe4a2415682ef085611442a180ad01b635841258bdd0306101477486b9037e3cec377418388ea3bbc2df862e815b01a423d842b08a2150c177807d015202cc05c88ff05520ab474a8e57028e02b490c84bf11ee3d0c1bf831f17ba29c2056d2890bd502a603e928900d211ec15482ad211647f405482ef0082009c042842b1d2a17ac64d40a980d211ec03e88ff054a094c840866f0be647f494482a9055a196432d80d50ca6419c2289193177618247fc407d815a02a405682ef251201f4009801f10a2081c1528ecd115e01a4154819508de061468c8e15151e136c0c183590cba42120c2c07d002601a423d87de83070aa46cb84da815b01f4009806908f61f7c944807d0026007c4288207015a01a423d8d191b36115a03ec07d03063d3c056c06908f60aa41568c9b1faa10ac056418380fa0a9476688af251201a423d80dd1fa23f34338818309be061422b8f490bb63d142b584d508560fb42bd89ba830b4a2406e867100d211ec2ca8f3b030a18942ff418597b6166a0c1c2a501ba3f347e88ecd00d211ec15481830d4214fc548836b0439060e154827680fb0a94766928900d211ec15482ef00fa02a40ca80dd1fa23f340c18d1908ae38540248a9109b62f1c3b68d7500a9060e15282ef0152065406e8fcd1fa23b3445782a90306112479e84db06b23b3403e80a905de06547e882a501ba3f34034847b0552060c94484491e7a136c0c2867100161a7c5d28a0d08d6214c73e418581ba0bbc034847b05523cec5e380550016384c364418385de02a40ca88af00d211ec256818503050656152806908f60aa49028a69097d0616034847b01ba48740058b58830702a42a4806908f612b44579289055214fc90284db1712365c1f48f2a81530bbc15288af04a602a416d86372102113c32c806908f6005a054c8af00d211ec68c845708a2112c368854301b62d6203ec2d905de02a4457928900d211ec15483170c6e19cc0c1807d14a6481410c8ff908d63d2c23b4183915e0bbc05486370fba0a942dc826d055228348d2854918e636aa054c2a51d9a22bc034847b04a638ec02287d30b6e09242d4903480fb01a423d8f4b1c2901a69448183055201a426d82a9030602a403481850df606f40ca921d0d3e124c03e855f0a9610c203ec195032e076c05481bd030a1bec90e80dd01760a94154807d08f21db43a885a2837b3b340ca8197830a1bec37980a9054a0aa403e8f8b06661a7c547865d178d06560c2806903060aa40ca8679054a01f417785491c6906561568d42830b02a45dc82a50552060c03e82ef00d20ab4798831705820b6415f886d030a081c1ce8b1f0d92128c24f8a8f032a1c1459e84691b563abc91383e51e5d065615280a91e622ee418b82c110da01f415f82a9030a081c1ce8b1f0d92127c54784a305b2060c1778069055a0fac80583330abe23248209100830b02a47988bb9062e0b04436807d05b20aa40c182ef00d21cdc77b855f20820c220c1c183055201f4177836f00d209141528253210248dc0ca8185012603d4083841301ee0b6c32c85a7073a2c842ea8623178a06f436a869706da058415a8196837b09140ca807d05de0a941298185020e0aa40c180f501ee0b6c32c9081246e169c3118bc500d2275c2ea8b2113e60dbc7cb8197832e2a9a0c2c195037a09140c1807d05de0a941299081246e113c0549289030a0ab4766849f050a0d746a086ee850b0aa457c839111ca165a0cac1bd048a060c03e82ef054a094c840844f0a5248dc0548e3b07ce01a4154928913ae081c05e8cc7071e214424f8603025e15c42c69227032906f6122818300fa0bbc15280a91c760f9c1f2928909260fd44578ecd050a081c2d481bc850b09140c1807d05de0a9471d80a909262a3c03482a913ae094c84083e707ca0fd42f488630fe241cc33e80eb05e23064743842f158606342ea4245a5120aa40c180690982060c03e82ef0509060e054807d06722ee43f1417f8552192c57c40a9933a05fc2f6818315ae01f4054833908a20bbc72082530896318410c89e3023e19645eb859b05e235a210cc0dd1f6a3f420c1c0a902fe17b407c8ab882ff0aa44c7806881530aa417f806880fb02a4069806900fa0aa417f407d80d202a40a382a9038e034c4ce807d22c602e40598e1d0e0a36bc90286f30df6307490e91d91dd21ddc202805f1726228203ec207026204bc42880b300f9034e467813122cd02a615480a904320f3c32c80d32402060c1b3823302fd060e054821901a64804798865900160aa40e38069240a26742818ca302a609dc6a887e70635034e054800b079e08640e3893d0ce63eb432e80d3048a2e5c34f40d38152086449e82a902fe08cc4619199057e060c13380d31d990f3e10c80a9055201a432c855f079e08cc90088eb057e46a433b82410496386c2cf43cf80d20aa405486590abe328c2208e4e848b) (ReplayFast.packedGroup 6 0x470a103c00f0e09080e0078b9883eb002c8a341cf801641120e3c00b1fb106f60059022833b002c7994199801e14aa0cbc00f1ba506560058ebe8327003c6d74189801e35c2062c00b0189030600580c0818f002c063418580160aba0c1c00b041905fe005890482eb002c4344027801e009a0b6c00b122d04760058918821f002c48940f98016249a07bc00f0ba103d6005891a81d7002c48e40dd801624fa06dc00b12950366005892e81a7002c4a140c98016252205ec00b126102ee00589388173002c49140b580162502059c00b120d02b600589108153002c49540818016245203ec00b129901a60058944801f003c005c069001611ec0544069817202cc034800b08f602b2034c0b9038e02cc005847b00fa2cc447f80c901b21522005c0690102002c349808100fa02d405e80c900fa01a470b82e522c502d604080a9801601f410380ad2205002e03e82070a9e002c88183ef0191002e29b854f001601f455f81f501522eb2040c08100fa01a417280d2810301a419f8080815b01a4598869301910206154808100fa081c77b8b3124c223fa040c069063a0ab48cb921918121efc4158b4d10ee0c841988a5e80fb01a4156807d016a020405689e315be2cc456b80c90d262b8438782bb01ba297a056c0b500d201f41568b31015a03243498b8b0a9210048c780b5055a01a403e8b3101922e2c05686930a92100433d83a901022d348f884be810302d4034807d055a267447b89b1010223fc2008b312166032205ac06905ca036c15480eb00fa03d407b8069049e02ec1288693038e02d423d85491716233457186ff10da05d411985f6817701a434981c700fa02d405d84970bb63e648038c830a922f4457186551f5a045429340eb80d20cfc03480c90bb601f424b824f01ea03dc0e380b501763e640758bd115c6051431f81151f5a36c2075c07d00d2032487d849705aa0a9407a80f708f6283407586b70caa25dc7258d651cfa39c473a8e01031e13dc0c440eb80d209448508d5718e90376198806881b7041c03e40c988a210c400540b985ca01a2059c0b300d102b6612844b00170ab40058aca8103131c005c2ad0016232403482a900160c0404080a922d20ab4432831d23063cbc10192910f861d943df87570f76231c560811f0c2a2b140568093017602d40c98d711e3902ce128830e815b3b3403482a9060202a48b482ad10ca0c7415282d5226a28f4583830304aa43d454040a9817a164458d8e17182902060058069063a0aa41808081017a0a941288b0704aa0d52040c00b055a01a41549183063a3cbc10192910f7a219c1bf8811209e446a03ec07d00d1002e034800b00fb0944172830e801701a400582e5038d002e005809300d20aa418e8ab9132e2a6c7c580b5040639dc50c89df22d21f0c3dd87650f5e01f4564816915e2064a03ec4a501d613443f28805143201a41548ab91f1645a44ef8a9b132e080c06e855108be3d841268a3d010215c47af8a811f3a161a005c09300d20aa418e8997155239dc38987c30f7a1d943c4800b00fa02e450c89df22d225b45a08255010216045604081a52a1eb4854400b88f60aa4040808501661f9c50c896d0dea002c7bf407d80d20aa4554831d132e39dc3dd87af08f6286406480a91ae201f2054c0dd040e1bfc2ce817302da047493191391f5501f6562847b0192081c50c806905522aa418e89971cee1efc3d287bb01ba07946d78a5d0cce3fcc158807d204212d47a9853323de3b5c2b3407d8e260e840498ae7147a1864808880b0c362a02034c2ad00d211ec154807d060245ec940821501ba02a41038fd1017202cc1528093015a131c51e9011150216746b88daf1c720672056c06908f601f418080a91fa20aa41ed80ad155e036a056c07d07b601a423d830101523f4405980b9055a0aa407c80ad1ed62f747d480da815b01f41ed806908f60c040548fd1016602e41568215055204740b98c1d1b5e02b207cc06908f601f418080a91fa20ab410a82a9154619b4798840f015b3ea421340a9855a01f405683db015226c429c8afa815b01a423d82a913e60ab403e928122f6131c389916913be25b41dc8a01014a1f0c3dd87bd04421d943c78789168209541528a3d20222a048548253046230c40e7819907221612054c06908f60ab4154807d22f60f6c4f680a5015202b40878fa907de03e2087c06908f6036e598915c815b01f41ed806908f622bc0568c451c5210d42148cff095a3402056c2ad00d201f41ed82a9155e192c7d440a980d20ab423d807d22f60f6c4f680a505524a041be8301152602a445782a5148e287c12b8cef19e22abc0bf8fa8815301a423d82ad055201f4940917b07b627b41be80a9163e155402180f91f524572054c06908f60aa41568b3101f23ea4708407d80d211ec03e80ad008202a480b82ef01b603243f386f522560214154823316623a52054c18501b61004202928901ba19c403e80ad00820bbc054809305520ab410380b31ae63ba415288971eee123c0878ae7185a0e7c6a481832382262c9188b8f202237b44c0418381b6061420080a92225036e05680a900fa4a24034847b05520ab45a69205032a092c0c180db2225060e0598182832b0ab4034847b055202a45a68e3111ee486410184bf015a0884500867a830b01f4034847b11fd)))) (q (q (ReplayFast.packedGroup 6 0xc3e084841b0566114422588cd1d9e0acc1558307054e0c3c0f380590cee02242b78420861f003432b82a705660c1c1ea882d165e1084263830f1d12235c2b544219cae127417d85930176341464843d583020f5470a8cb919ae12fc5118c5f01de45942518b7f1a510f56263895f1ba23e3c4ee908305932c64508410b92be0fb2084c10b08a204240858d85084247545068e291b56188400e91d502163614227840302120a9c0068253141a38cc1838bcb07aa109414483e51926007c16482cd143e109c6d6442588f61b8c3f3877687ab0f9c02186e3051104260858d8523aa2834085845104a2042420d824f0c4218c408687e70eee030c2ea84971d660b9444a410d9d0e2e9c65d80ef023a0b9442e410b821a042c5e591d50c42111460185a107a904368ea8424821747540858425021211146c68c030186436a085c3070c423f6c8ea810b178a15242b08c42821700345e591d50c42042c2a483d5080244ec601829f018617a2085d1d50c423f6c2108c74821328248ea810d20ea283426884bb0e3e1c5c3748621003a14440228c93003e04240858369054e0034696857918e91446086845089a3282437591d50c42134428883d52146011489d451189a2282438b859b1886475483a858889a3144425d8a090e2e475431085790026007c07084d124461004047846d141a15246f885930afe39f22bcc621003a18ba288c6210fce00fc06244bb8976188400e8a090e3e0b8c37591d5054e0034129810d1b0a1144227908120be007c07087e708f2488c1448a8f1e7a36ac50686e2821b12ec50486eb23aa1884212844509a204341ea44bb94124754310801d008a00fc00987170dd618843178eb90b36310c22b88771bb239f2246c1a703ee286c2cb448b9956122c627418d8e2220cc332868680533d2459884ad085600a4053cac31d0e15e46724029831a10ac22e8b311e9200a48dd8ca318ba19c48e84029891a063421585a508ba12b47a480ef005200d42eb8279108e45cc00380a71ab912360c6842b0b4a12b45988cbf224a36a473780ef00a62bda0c6c743085612ec00b86d11e922cc4256848d10a235ac0c68e80891b1d0c00b86d11e9232f462e848d15ae144427b8cb490a303bc5188e6d1d9212344294743885612ec7a48b311d0e12b456185799a2a34946278b390af1144656b87df002a005c7c3851105ca0e6c86382890cd21f8225dcb3119ca31ac014c85508ba11146cc80ef0fbe00a45988f491b1221447f484bb1b3a01dc5b9874290ab3d2469a80170da2369c0c6c48d031a214e1cd89e290a311147a48d89117a3fa44dd8671802e11147a48d1d0a96363425f417f897612346d385a11b4631ac0778f491a6a36940aa84f302fd12ee5c68b31150507fe25d865903fe152228dc96f0ce112ee598864d08a213520ffc64d084500e662881ff0071108e26a8423075104665c0851b11a1003e007811886e7003c25d400b80160dca055c00b01550c160058304908b002c4a345f9801617e2421c00b1111206e0058a6a901f002c72e480b801e3baa402c00f1dcd1e8e00587a28fcb002c42f47e380163bea3f0c00b227d1f5e0058d5a8f5b003c58047a58016321a3bbc00b173d0166005805887ff003c1ff45e5801617923a8c00b19391d260078c8283df002c0f74115801e0452306c00f0c191cfe0078ba48e6f002c63d425980160962382c00b101d1bfe00588fc8de7002c84843fb80160fea0f0c00f03c11b560058ea48da7003c8bc46cf801e44ca364c00f225d1af600592068d73002c60046ad8016450a355c00b1a7d169600585a48b97003c2e546a180163d6234fc00b1aa51a260078fae8cf7002c5ad40e9801603a233bc00b20dd05e60078178843f002c10f44d38016134a339c00b1d050d8600583608ce3003c36944e3801e138a337c00b1d3102c600580b08cd3003c84940878016021a325c00f0e91192600789328c8f002c82a4637801e2962317c00f19c1188e0058f108c37003c86f45ff8016376a2f8c00f10b517b6005909e8bd7002c57545d5801648422e8c00f20a116d600591cc8b53002c8d0452d801e14b22d3c00b2345167e0058fca8b3b002c5df4587801642e22c2c00b21d915ee005888a8adb002c4c2456b80163dd22b3c00b123d15960058ea08ac7003c6c94557801e34ea23cc00f08f1155600790328a9b003c757454b8016427229fc00f1f4d14e60058fc08537002c14d4535801624d2299c00b14a114c60058f128a57002c55a45198016206a281c00b1a5513be0078bf889ab002c42244d1801e3d02264c00f201d131e0058c348983003c71e4477801e2f8223ac00b1d3d11be0078d4e88cb003c64f444980161322217c00b0d1110a60078b9a884f003c568441380161922207c00f0d590bf600582fc87df003c7f5412b801604aa1f6c00b21a10fae0058b48879f002c7e343a980163a2a1cfc00b194105f6005817c8723003c6d8436d8016423a1b3c00f110d0d660078b7c8673002c4e94333801e23ea18dc00b23e50c5e00591e4861f002c2984309801622ea06ac00f01a90bfe005912c804b002c01242d980163ada15ac00b0d790abe0058c36855b003c8bb42a9801e1aaa152c00f1dd10a16005909684ef003c3344245801e3b8210ec00b20c50866005890a842b002c5ab420d801e) (ReplayFast.packedGroup 6 0x1f344ae879702a2076207ac06b197e00bc01180af054e084435380bf016e0604716847b037206cc0d181ad1d0235ac41380f502a6009c6fa80fb00f6398409185ad0e9a3ab43f48459121a129473d81110e0903d641380bf016e1f1c82e85bf0492225c34485110ced02be07a8e4f1ce6008c23d80af1a4a124c09940af914a37d4139802308f601d405781911d021244099c23d1cc903d6011847b1ce622946fa81330926349407a85c8826739cc011847b1cca04cc6b5907d1b8a140427f84f91d0239fc73d855911aa3092099ce651ce62294011847b02660d548b78c288267125478140818c9a00fc184858880d7008c0408133092639cc05e80810266010c153806b0cf607ec35e406b8266008c1538211197e00bc0358e8108f637d403d822f1c9e09cc19882230ee61e14756825f08b60d0c646855320d239ea117cdf50102008c0998cbf049e373c0358e81092611ec1718d6b045e106c2438e6f17aa39fc168c4fd165908be04091dd026508463028607230104ce0358023093e349403b802308f60a9c5478cbf01de17246fa4077801a36a2035c08100460034248849708f634946d48e73197e03bc03582e5224a21e48e485d3207235aa035c081004612447398cbf092e34943e58e6f049e373c0288077079a00346d4821101de45b423d841b07ce11141fd806b1cfe060439a87390e461d1407d8871026644946b582d1045e380a040c0810b9a36a4159ce65004611ec11ed03d197d02f61288da8810309446928e650cae0aca011c0bd01021734063802305ca0a9c7278da904e637d40fdc2d52309020611e808103f6106c01182510cae39942168dc519c510b601182b3849e373c5438cbe810308f4348802304a202041aa9125054e0acc0398b4e8567008c12882b306aa0a9c89281fb01022f2c1688e0308e615a40118c4d049e33ac028823d02120d5475e8d17079a338c892842d1cfd11ce1c9850904d510b611e802f0422106c011822f05c6333a1fdc02b121d0ace0118251049e08f408483551d7a07ec0408181083636a47398dcf197e00bc03b805101de243a117c1550e4d07ee11e8109017a0d5475e822e817b1a4411e4081847a04240408d25090239cc75e83550d61020605e80811a4a03d60778cbe817b0aac4f181fb153e008c12882a7047a042418e8ac71a9609541d987bb0f7a1e3c3c487db01ea430c05e423d997e18c41ed823d087e39fa11ec63107b62eac65f863107b612b415940238c6208f41ed8023197e349459882b3886a3992011c631047a0f6c3538cbf004639fc2168e6f00be31a4758867108e5008e01187eb0c6208f41ed84ad175508f6011823d02120acc353423d966208f21abd07910050ace692800d097e12048398e72847b008c5b38357056604240118451047a3b3c1538f430cee233429c857b112613d21abc023018e2d9a1aac00d158d08be3b88d2480470aac011841b05120c04310915d2396263a011c023021208bc144845108960aac7dd898f1c5908f631888ff07b62cc4612412b863a14a42c28f6704a20d5454788bf093a2a7c52f812b0cca42b20dfc3a9016e073c089844e82330abc0e581cf037e0b5411e818508ea0d4c228844f04a6176c8408f4306163504401884f0582046431f43539242337c0ab89dc847b06fc16a82a3047a11d40e5817d0fc2087c37988a0847b15940e58d491aa20f5432c86f2837f073c22883a9039e0f9c2ed81cb05ea0c74157833f06760cc423a86a1037a15942c2885d12421ab485690a704aa065436d86650f761ebc0df81db047a3aac0f8423d855e159c1b88e4a837f173c0df856702c20dc41a941cb839e0bac11e8451089e072c17082f305e2094c72c915b12420aba11ec2eb05e6094c1d4823d020e06a40cf8827080d08f617582f305e208f40c282af039e0b841ab844b008a0ea41fd8983093e18ec5bc90e9214a135c1c58465a14209aa11ec253075208f48ad83fb080f041c05b862e86af094c8a086e11cb23eec8ad82a309b6277415741cb82fa01142ed81cf075214a423a852f0d423c3c1ab82f30ca6072c79190bb0a55072e0e783a916ca072c28f81dd031203dc23482530dca48821abcfb1208e428c214858d080e3fc41ab414f82ce053c21c408981120162106c46504190b2e3128612845f0a2415941438eda18b4073823b11f212d492b821d0d86023c0a18027059608bc8ad42cb81ee0b2c2aa46b188f6152c348c109097d1a1e05480b9181a02ca33cc5a9101d078e15581e289d73ca4275427183ca09c2338c2a70db115ce76580b885f7227463742478ae60bea071c0e3048d081610286908ac316e42b0451383ba144a320c3990e323b921d1c3a30f69145628a847e82f30dbc0bc42a985522cd2138c1e904e116965d885548b132b94456430386ee0c0a2bfc02b1ffd11ce2398a0c8af3014c8e341e18cf207822b0c5c70d9d069e0d3849e8a231bac50444d18c1e0352263c9df013a036225dc3950412304c38244278e222c3a212d15b0309108630c8acf15021c2c60d43d5837a0c9423a4373815202e418f80b286bf18ac1b943578cda0832187c6410d6203da0a5c44b061e3ac40a587dd055631c4084818306ae31d40a582a7001a32e404387d486af0aac0c1805f0b9a0a9c15a816106be0d5c4ee8a2f144628444b588571375)) (q (ReplayFast.packedGroup 6 0x15aa03dc075054e003402e810901021a9c33b807b0836193418384450186010c8368b310fc6022405b805b1b32008c7368c570c6237ac1398e3f1f4a07d40d68d5d112e17844b14089860e01d4061804320da1f8c006805d088a01ec3268bc51cd901ee03a8081001a017420d864d004618c41fb806b089623fc1f2807b0bae022203dc47b0086030c01183f7001a01ec05b808b10261c9452a408b804618c4300867d0e9101ee061800d0046175435e810700e6367409684a70e6a35bc40b8d2680eb0034035800d00ba106c011863100ea175c03d8089a3c640ea03dc08900f63452044c02300ea175c006805d00f6112c04086a70212106c153863101de2ca470f88371aba02245478863223242fc0878775064a2162044c0451cce120443c828910c609e424f829b011238fa03ac00d00f601d46cc4089836e0ce46054075854e003402e841b00f6112c67280ef0056193402987cb0e821ce46ce80290e8a2a3c23d84911aee369c03a8b510afe14c40f587c1183206044ac407b801a0174222807a81030204006806b049e017420d80230c620b941348dc1218220643be8adb1b11020653f800d0c9a01dc18382a706de0b54850911f163101ee02e845100f629fc2a4407b80f60174228854302120a9c198812a80f701742288543119a112c03b81090c9a0a9c71d86a7029646a403d84bf131e435c22b8d191faa02245ac407b894612740448ef921e636aa03bc05d0212106c32682a7004618c41b683eb142201ec228844b010200dc87984a3093a2a3c044852516562f3c8c58fbb119a01dc35c848c8103017403d844b08a2042450883eb06da01ac20d864d054e008c3188a7f131a15244668409080e00e404086a721420b9488289c51656271a040c05d02120a9c20480e90c9a093c840814b2352054c82e849b19bd01ee53f805d02120db41f2864d14220a9c03d80811b1e0b6c83c838f12a63f8c869849f151e17a2040c64d00ba04241b68aa707ce284418382a70186125c3f18a850102301485091048103193402e810906da0c1c06183e7092e1f8c0498ab1247e2acc1b7838f13e627642be8aac80f7193402e810906da2a9c1f38a11060e2f2c15380770186125c82e87e3150a30141ce81f5016e06b41038bad05ca16f435340778c9a2844153807b00ee0e7203dc4650f8101de326805d0212284418382a700ee0b941789227131901de1b78ab1156628441b68a8f1ee246b42b88a7905ce20e43c78a7b154a2a6451d406b80ba1934153806b00ee01ec53f8081071e022c0578a10811701dc326805d00d601ec53f8081071e0dbc04582a7015f11943f8408b945e1f5c51983b90f7a2044503869b0d7502060848ca3237628bc25f8a1107ca0dd45038eab0cbd01ee03b806b00ba2f2c153804300f6458417f91cb092e4174041838f040e461426d82c5192a009c12782eb112a05242a48a0d197501ee03b864d060e01ec6518ba91f1e0b2203dca7f00d601dc5e582e50086325459880b7040e136a03bc06b00ba04243268307054e29fc03b808107ca022c63a807b0839022e035864d0d7a022c65191bb19e9022e02e806b054e0c1c326810901021af4547849f0b2e0f9453f81e9181d020606384bf0fe246ec54781e9010101de02e81090c9a0c1c153863900ee031c25f87f1151e3fec04580819efe2f142cc8cbc80ef18e402e864d14fe27cc03583e521ce01dc03d8a2f142226ec89b83811f2a328c1ce8ec1145101ee3f88ba90186125c1ce82c701f501de31c82a7151e45847fd808b093e303c2cb406b94fe0174084841b004618c46558c6b007a01dc03586a718da2cac23d84bf05ca2ea2035c05d195601ac03b844b02120a9c127918b210219dc64a88cd1b562ea48d4849a80ef31ac20d82a7151e2f4c6e2406b98d6017420d848b1b89017602e86212396008c31883db088210f42a78cba80bb017432687e50c461c1c011863107b6110421e8bab18d21a9c18e83b50f7e1d5c19886870ae6130c49489a480bb18c41ed86390ea2187c011863107b61104035900117522eac20a920f00ba042a035c61d004618c41ed84411756187c20a883f0fe1008e03b807b1a4a01ac65f8df5004611ec07785c880d701ec69280af08a601ac01186a7054e32fc159811101ea0c1c04087cb235a04247378e59088a1cac401411180461c5c50482b3197e01ac15386a700f634940578bcb060e3f6c04087cb0a1213c47fd91ed07ca39bc07b80191d26396207ac2b3197e01ac15582a70d4e01ec69280af00462f2c3e58e6f0be64204040810907ce0f942228e591e86200c0f091c502f2099c7928e4e810301ac35382a7197e01ec69280af0f9639bc840845318d237cc15f8a1e80f701ac326807b0d4e1a343e3407b855601ec21780f50c9a008c23d839d010235ac16d86b30222125c5c08e65220e39ea088c07b015e114c01180fb860e211424c4081860e020207ac07b0c9a02bc72782ab01ea37d41398ee314fe0d0c7858f090f0a1dcc11285d30cbd03d60358e4f055601ec3268221004611ec77186bd033a0bd415f8e650d4e0a9c84080d7984a371203dc64d187201ac71680af004611ec15580b70d4e0a9c65f82310422161407a8e4f00f637d482e8dd514fe0afc26d407b805e01ec13982230ee61e147568f09100e11641a1834b01ae) (q (ReplayFast.packedGroup 6 0x6fe26680da811719642a786590a6e022c8368da51cbe39fc0db847b1639022e3688659037d003e36286cb0da21964045847b0922125432e8339001e0d2c23086690e7e0d9c1e98545204a309442e83559b4a30a472f434b867204ca007c33902660bcc16f86550cba022c36286cb08c219a439f836707a62e74115800e86731b2c362808b09220ce41e9844a86731cfc304865908962cdc22841bf8a6e06fa108cd951bf20adc72d41bf90ba099a045c6cb0da2022c77280c7011606fc21581b7032e19a4235881d0e7e17bc22541bf8da21b2c362865d0caa06fc6b183d314f9022e368859503fe022c175814705e629d40e7408b83fe165410f8bbd0d961b4468e821101160152108c6550cba09444248210837f1f040e7400d801a06fa08cc00d0231072e00681ca866f00342124315801a19e2183c00d084d0b9e00683d485c700342114143801a050a055c00d0155002e006800a85a7003440d42d1801a203a164c00d0f450b1e00687e0856b00345dd42b3801a2bea0f7c00d03dd0abe006860c855b003439b4259801a0962155c00d14550aa600686f2854f003436a429b801a1aaa03fc00d00fd0a3e00686a0851300346f2426b801a19ca134c00d0cdd02c600680b084cf0034323425f801a42aa123c00d0bd908f600685ea845f00342da4225801a16a210ec00d0b4d0846006859e83f700342c341eb801a159a0f0c00d0ac9073e006854a837b003428c41b7801a13520d9c00d08e9069e0068c08833b00341e74197801a0ea20c9c00d073d05f6006817c8323003419b4185801a0aba0bfc00d0439052e0068d40828b00347184133801a073a096c00d037904ae0068184822b00343904111801a2c0a087c00d13d904360068b08821700345364109801a26c2064c00d019103ee0068a9281eb003452340e9801a23d2057c00d11e102960068b0e81230034588408b867600345de858708e21672044c05123e9021e0678201148902060cb861301ed01ee0c9831280ef1774785865f05be364203ac40108121c12035c181085e48ea02ecc431eda091a02cc5c507e1008e2338cda8043031c172895f0a2e40da006c2ab0019004e14d882711024332006c00d00ee017403a844f07ee1144035810908361934153858501120c7412780130042442402c802300f60204506863105c60432040d1cb1f7200647fd407b860e2f2c42e8a0d0e3637ec138836880b30a9c34691048043004c044800d00ba01d4227845102120a9c02c804300420fb40c1842f06120ad4198915680b3004c044831d0b0a003403b805d00ea113c1fb806b0c9a0a9c0118c7314fe2832011c1090836008c3188a2f0e1a0eec7c187bf0f761fd43c78a2713ea288408e8f7d0f9a03bc561877e8043004c044800d00ee017403a844f08a201ac084864d060e0a9c061804305d6008424b91ad01163e3c02c8c571f062c6472340599a5a337c1688c0480430c1c17e84bf05ca3ee4152836b0a6a34b2009c089001a017403a844f08a20424326830717961024009852303ca077401084bf00b201ec04082e500860bac3244081860e0034326807b049e01d402e845100d6008c3188bcf18e60c5485b81b71d0e30640aa8bef133a175c0bf8ac280f72e0c063831480b3003402e8109004212fc03a8bcb0026148c0f681dd03ca1144035864d060e0a9c547856f010201647d185991cfa01ec0aa8b471ad101ee4ce8955014a348a02cc0751796004c29181dd00b20222010c0751796004c29181dd001a01742278409011211443268307054e0f9c1c88021151e020c24f853f0b2e01661728089049e003403b807500ba1144035841b0c9a0c1c011863105a62c646c4802f006a318a010c07500262f2c006805d08a20f9c1c883e50a460794044824f21c601ac20d864d060e008c02c81791706362401a807b0186125c010835a80f700bc318920a80b307b40ee81e5016e02441fa90b68027003402e8075089e1024044824f21c611440848307054e147402c801307ca0f9c03d8429054a021c05784910c8636b2057c307001a017403a84510112093c871805900260a9c084844f0a3a01ec1f2842908120f9c152808701d2022c05740e987ce0f9406180b7028a36b2057c00d00ba01d42288059089e1474009807b07ca022412790e308120f9c15282a7060e04242148087081e01dc326831518ae2c64267408b85ca0222043ca8f010e022c4af81a681172de41b4801f13fe09aa009c00d00ba01d422881090c9a12fc04585c70b76138483387d30b26091c0098bf10bd1022e006805d00ea114432687df07d229fc32f4059801a017403a844f0a3a042432682a70306016406384bf0b36310c2f480870de21a740fb85c722e901660c1800d00ba01d4227851d0812022412790e308a2042415383e507ce022c02c81450229022e0c1801f0ede190c15484ec8113003402e8075089e1144084864d17960a9c80a835704a50206041877680f7193c3958e6b055901d603a8081001a0174084841b0c9a0c1c5e582a7004618c403586a7046219dc03d86570896462c71d8e59228223340a58077057e0b0424d808915b61dec3ba873d0e5218042fe8681064a178c037895d01da3b143dd878f051e25ca044cfbb1d9e022421b8d88811319dc2098089010a02dc5c6898e811344e42ff80bf1a5e) (ReplayFast.packedGroup 6 0x360c1278391029a0e7c249803922ba352424a8e2b1c32140423d83dd0cae3e221cfc82d07220cc418e92270166042426687fd073e1fc460c814d08f62b0c67281d31b8a1494248883d0bd2406c68d439f905a0e44198831d244e1fc460c814d18e602cc21f87fd158e339482d8b8509fa149424885e8872320b40e5814d08c60e4417887c08723017401f80c10256093c10e80270352467c247414d849620b40a680c70722093c1cc414d8722092c127814d072a08920a6c391073e257c1d4824705fa0a14171814c87530e541c8439f8722092c127882d0733067c17892268727489c0cf43918496093c4168ba90f82277404280c5007e337c1c0c153033d0da6042804101890ce61ca80c68663093c65c41b5836e117c0994025804a112c1f78132833f0a4c4ce405780ae381a02ec107001b00fc17982d104120bac1ca8ff7109204bc79386e90dda0a8c00684c10cee094a006d05d033e00fc0fb805d0312044c2a484b7001901760da82f3016e021402e8c05039d0c7e66f8ba902aa06ca168c38905a10ba6101854885a30cec166c2d1054605c474e86e906d6441479082cd21410b46083833b05a20c5c16f8de685a30cec168871d078e077432c82a307da083c0f1825300b643348408f0f2152002c6b380c708f610bc5e2859709da0ba44dd896b151a047c20d8d551a650b4619d82d10dd20f1c0ed82a304a60b341078bad08210b4619d82a307da0c7c18b82d104a61bac7128c16863f0fb41668de706d60b7c0ed8253078e1bac4848de285d3337c60289dd11362ea2168c3ed062e441412985bf12120922166c38d0d523c042fc838d07da0a8c19d8f2703b63de478d9161062e441440e82530b7e454a101c45f0802494425884e11986080a149c29302110aa63418d248527132c05941778366117c7b2858b15aa05dc6328f8684d33a9c3ce825305ba28fa12cc2f304a508f60fe817a84272aac3ce41fb8d323e5a0f6c4df03da3d6a0fcc3b1025507ae1d286671de5074e68a8d0719ca313c2bc8cd0837b29dc0288a6e83471cac3ee84e9219e139a0bcc6a50cba0bd438486a282e71f443be8e2d2232360a08bc2d7045a168c43e84690aa902c68108184811b35ac74089b91ce5006e00d86410732135c104800f0f0225bc04680b1018602fc17581d321b211e2058c2eb229102361cc8fad12de190438c82091eaa02340e0401b801e05cc06180b102f2045c2ee801b08a105e604280c3050a29843804117843e045c05881cb0736197432a889504d20bd20b9c117183e05cc1cd87c082e702c40c241178bf23c5a058c12b204e196410f83931e2e07ec0a391a480371954005844b0cb204ac454801b05b60e6c17286c70d9a0fb43708514803704ac0058499089622a4058904b0a2648ec2878015003610bc08b84191dda225416840b18016126409588910162004400d805f106102c67d6800b09322244058841b08f6196420384db030a05f446b82e9102905261f68fb70d3d02ae0a485488103093c09581f5032a2e0c37a869e80f712d4095400b80164772016c1bd07060242005c07b001611145988497010205cc016818502fa02ac7d686750e32135c0e5860b058e337a0b9c173005b2cc4222807b0102002c016818482e70a8c041c33b025502062498497008643742d984b30baa077c5f6407b8016111459883e50926010c03d8cd521ba40841f780e504b208bc166920880f7061403d800b088a0e5c016407b8016111405583bd02f1002e177807b00162cc41f2824b088a106c040407b80162cc41288445092e0c6c03d81471c550206249847b092e020c05b90dd1b7e02040c9818507060672005cb3107ca092c22282ef0016020c05b90dd00e6020624984971f5a25bc32a85f5010101ce19c817c8017010c128831b05e62cc41f2824b0442111424984970a52024c44a8c1321960184502800b07a20a945f68be903f204ac0f0818500e60ccc11e831f0cb221bc4b790a705421ef485682550f12199413d837103d501ee021825106360bcc598824b0926125c03d88951826432c03082a517d20aa44cc81b280f70c6c1258251092e010c1ca82d7071e05fc03d831f1c5502ae59883e50186010c0f88369166205f424b80ab016e041c19c82c71ad102ae12982a30baa082459884970426209c0cf81a302e602ac11e8c048427175459884970086101c25d41f1a05a437481083ef01ca0b34817417984a200b6095902106d2112c47f83e5005901ce095862b0cd62b645fb402da0da093c349802d19522eb4172851a805b0b5434982eb20da010c0958529012600b405b807304aa0a4c172824f063a304c03082a5004e19246c581f903c204b40f883310e2242b41dd86650f7a07ac3c4837104fd01ce12782e5112a304c13480610c861eb2016c0c30086093c09585d50d7a1a7c172807302560a0c4b78cdf138e2ea40bc8051005a393c45c8df7111e084a1bac64b06db1954040436991fe112c23d812b2042030c129915b048e0da418fc1e103660c7c05c8b0d02150da664a8e1f1c4638b42538ddc86cf1644137c2c702f9007e28986430106007c2dc826f245a13aa1adc6c902950a7614e860f17e9007e289864320d6150c7c3855b09d6007c61f86ee85cf0b9c0f0435786623a3a1a5c2830255024603e84cd01210ce60c985830339))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc01180d90cfa157c47387c5098a0e84387867f0dce1a6455e81b71ec22b22085c3db004619f42af81d48207001426385f902fe04ca07ec6db1da1029683d802380461b5c1e1800504a60cfc05240e188ce3652068c00504b10296011809f837e029202cc2d10e2900ee1288020807300141294023959a008c12886590041009628183da80472b34002904c804304cc1108005004204ac81f825507b62b3c3858a9b01b20dfc1b18ec48043008c82782ef036e11ec010402385de06dc23d802105460f6c51e802305a21082011c1b707863ae2010cf21000a0f0c2a78537234e397c6e58cbb184e39fa00ccf210a9d004e12b827f06061e1a002c24b01c200ec33e8021004a0e5c1e083bd002600e400280fd05320162002c0050032027c0118c19002611ec292911d190a034207ec5db0a9e2eb4850844507ce07c415740e180760064002833118e61a0c563409f807619f40108025072e41e400280130072127201dc03b000a00640118c190662008401283bf077a0ec4009847b00721fc49138e87065a1e9c3d587a91d5a1d4c39e8779013e2d7c036806f10c6002402585f30246483404e81a30aa232bc1148ac6813f106c00c8005220245447b5850f18e500ee04f80050032008c60c8331004a0ec401d832d0f561d4c74281290206368c6f782751a35034600c8005158e008416d8023183200941ca801308f600e4250852501a241f43e48d791b461fa431e84dd0aa2434a04fc00500322b1c0118c19066200840128395072e0ec4009847b007200ec19687a70f561ea4756873d0ef223746d184f70bd2165c2a887f1195e11043fe806e8077008401283bd004600640029226804b0064127824b00460014913812b052e09ac01c8eb30365008e1788021804a00660108b3b013e0a44127812b0496006417a84af0716305c011871904e20742011c0050072004c2cb849e80330b840108b3b02d60a441258005013e04ac01c871500761bac866804b003209b42dc80230cb20a74336885d03c60fcc50a859713d23c141c18e4c8047027c1278005049646ec53a80e10522027c12780210c0600e484086fb0972092c59d8005237629d412a801308f614a42a78b4508363eb42b8802307b20d9c0be81b3025a141419187ef0f1e28d405c8eff0215008e09587150cae008c07e8153016602744aa40fd9ab2371469a40238046371461181531981008e0118d0880770084148812b11da00ec1e2871d0e322eb42de403b82d60a448668019180d008604f8291049e04ac125802105ea0c2c186820f1d6a1a744cf803a80430a4404f812b00420b840eb40218496001404f91bb049e29d401080e190ba36ec0ac89b28043093c1fc85488027004c010809f852201ee095838914810086009824b049e00141cc4013800a00840cb801305224204095820f143d004e009829f032d004e0098025800a008612587c08027001401c8013032e1bfc58a84b309620394127824b01c21bec1c9844b008a417a009c291053e0d740f4812b055a052c1e080131f090016002802106720084151800501fa00e447182db09320fb403d809f15da09242db85c1004901ee00290d301fa01ec2db85c10be6009203dc00500420b44520807b01fa00e42a4854701aa462c35782ca804304ac14b800500f603f41258039024a031c4af8021119a06c2010c02117f60c02092c0fd000a04ac11f829104d600e40c388e30249061e00280fd0072238c0958291000a0b6c35980fd0072434c24c4125873a19741b6407b80f603f4228407b8496093c03d8291066e0b4482e407b849e092c01c807b2442196c06a83ff062901ee002824f01fa00e41788125030e35242af8c2500f631a20c3c24b000a093c092822504d60bc407e8657007223142af8c951c3238a4751815505263da43984125800a0b6c07e824b05460e5c1ca91db018e0fb4612847b1bc62c1472f8dc51b490016127812505a22dd4092805d04960bd432280fd0cae0b441d889c513ba337c0cc847b1752061c0a988090fa21ccc0028181085e375c1674199824a092c02e8cdf13ba0e045d441879752271421d8e4f1bea09cc8af412582560a44125821d007227745d484b5032e06cc0a9840719bd03f61258039001603f4092818702560a4449084b5063d061e127812501fa002c836824b05a20a8c82e8d2d06a6301466f814d89fa269a092c24f1662010c0fa85db001641b401c812505a20efc5208827029a061c121884f06b20ccc16d87dd1c92283405b8e7d072e2f120c3c5db0016420437c414d85460496021824b007204ac135821d048e467c11f82911f32010c0fa85db0016220c1ba833d035a02dc0cc40fd8072017409584b5039501ae05f80b7004d00e6125814d073e124c1c880391ab205341cf849300720ea432b8495221639946558e631b2a416c5bd88370af2406c27e91e91caa396c0358e5e807305341cf84930cae12541c8847b01fa00e42808e8108662cfc3e8877d221e431201cc14d073e124c32b8391007211ec512812507bd03f60a6839f0926195c1c8803908f60f8c07e8125872205341cf87d10efa124c32b80391daa34d207ec14d073e124c32b847b072200e41f187d10eaa0ea424a809320fa457c6d48c6b1b4e2e8c0a980fd137a308c14080f101da0024027878d024a061c0ec43a9849e) (ReplayFast.packedGroup 6 0x19403183030f1605a40b1816501f609ec086872304aa204c854860105da35aa06ec0db017f196403e409f87061b043b38a0e80ef00ec03b810f015a001426589e30326009e20090dd0ac224ec206844b07ca0f9c07b85d109ca009a03bc543013e067c0598109054625cc05589a508020ba414f89af039226d403b898106ee0a1a03bc2d1071a01dc3e040ab82121314059409f8ada150c01d80050156047c04f836f06ee0e0c43f833b01ba02fc52780d11a9102fe151800510fe00ec294825305a202fc5258a7100fa033c1918d49041629cc87482dd02c22de205fcf270d5202fa06ec005152a2c4c3548f27017e094a055cafd05661c3c05a83610ada0014151833b14863a3c1d38619019e299c191813b0cca02ac1cb838915fe05ec54540ab81560ddc1c18a8b15fe0b443548f2714ea02fe0ed83d68157290c67e82d120ba49d4545409f8076047c04f833b1a9201748748e11072e0e2417682b91971027e08f8005063a00ec12982ef013e041c6a8409f800a0c7412982df194600ec002831d04a60bcc6a88995076200146a881530166027467c8ce712b60be43d3832680eb00ec12880051a05010601d812b008205ac0cb404180760944215812b050600142a48e8f09b641fa01dd0a50a9e03741ca803b0412010403a82f3037501d610481e502e20a8c34e4041808203748528005045601d405582a480eb0374020822b045a0e5401d90a5041207040fb85490ac60fd4466404181ba0e5401d82f31d8d00ee151800b0412006c02080b7017e037412890a520561bac103803b013e07bc8ae8323054d00ee01d844b0a9202fc05b818900e9010602080dd867600e2020c2510082031481588b7032d006e00d90190255006e07e801b096a03740cb4037806e131408b80a91cee1efc415812b01fa001484a8529025a0c842a489d114c9045e01b80a91cee1f0c3b287130b0a04ac07e85290176065c0af8a8901ba064c081814f1ea1037600d85910932002c24f40bb800a3dea054c31d028604aa01bc0c90b0a04ac07e8529000a02a4389817d0a86034c32c833f00fa094c1bf82650442016c11587bd176e1e2401b827d04aa40fc06e8617097a49dc05d818706e6155c08b8268830f04f409580fd08360a0c0028ccb075a45346dc417d815214a400280db064a39dc3e2854906ae063405c416b896a08b409580fd000a40fc31686111e2e2e4413b907102fd0576159815d025603f419f90948297052c0b5833f136505ae09580fd016619f40848549098a409c4d2414b81662634084810313e6131438983b90f7a1e240a589a482bb0cbc05a414b8256001481f82551db6456a081c0370206052604e80b28207255401bc149020600dc1288361023e35241768e108293040c01b8251192a03bc0564037806e02740c980e3825603f400290272166094a01bc12b01fa00dc2229021020614a40c9819702fa0f941f3812b2042078407191df0339038e08f80a303060864049812b01fa00140f083b30f7e03243ab87130eb618544c4815d026a034c5e480b90ae20b4c3b780e308de138a01bc093025603f401b841b050600140a487eb1f22449c2454149825603f420d8149195637146354149812604ac07e803708360a0c00281491cca449c6e1414982560a0c07e841b000a16ac6e28d6c8207001418e82530256051c0958129063a0014116865905ae040c269414780b603f420d8283000a393c6518d11005637040de805b19463444094865904a200140a9814709a5028600280a082532f64094414781be3542094c2ef1c9e04a41798d5081bf168c40580df0ebd04a6651805b01fa106c141800517be054c0de8dc0824b049414a862704a2001411688a90b4a194c26d4125852a094402d8a7300f30014085405b8082016c063831b01fa048c005844b024a2334151830480b705ac25a82a301fa048c0c3814b035e069403c8041037205241288147033204a420c8fb70b1a16dc2e0812304a2001416f805b06ca26420c3c16b0292048c1288041030d0666002854317d5061e00580fd000a112c24c828505fe0bf409488b31c42464c5f5414381fa0b9c0a184da82d70da4091800b01fa112c3d2800502d612a42558461207e495c5c88f1702ff0e3c131416b8f4a03f400d80930442067415181e10b0a1c345db4149829205ac24a836882d7048c128800b1cae0bcc6a48e1901fa325420d82831e7e1f247548e2d000a29dc6dc414b8016112a0a4c12300160524316862b0c4e035489d82511ba20bcc46b8ad7093202145e087a48293048c00580fd04a201040028b5d0d3e031424c801b00b60104002869f05e60a8417788948253001414282ff05fa3edc4184125800a0522091c0fd08a2094417981231c5232546a48155033e02cc08480c3092e12d471584fd1345048e12882f3008200141778123024a04a432c835f20da016c34f8895054104a615184da824b048c06185df04a20a8c02080051da6168c45488b3217a2d741268e1d05cd048e22880fd814a03f42e180fd024610fc65f4123887a03f2085c2e514c5040e2d1887d01be155207ec2a301fa2a6c1bf8acf06e245a42fc8a8081fb2a6c06c80230cfa157c1ed800511ce1ef43c480fd159e04cc81f810319e503f61ed80230cfa157c06c88e70f7a2044102810b01fa42b2085c3db0216)) (q (ReplayFast.packedGroup 6 0x2bc1c48980817f25ac38e884912aa1c7400d86950cc20424059803b013a26d41c180af1a220b444c0409f93de38a201dc1f901ea28ec04f8a43007602fc5258a490e1e25cc2fc89bf0576083c51a403b83f228ec04f89f500760e0c4df805906760b841c5403b81a6290c0fc8a3b013e03ac1688d11013a26fc01d8f211c962c5c52440d383f228ec1c4809f92e6027c52589f501ea03ac06984cd1479034e19d8397146e135c4df837700c6027c05f8a490f3e392a05ece2913ba32541798af2813f28dc07a809f017a42944df40bd8e162e54521409f81d627d405e89bf013e290a05ec33b149228dc4fa8379000a00ec1ca8e4b1c222e3c191887f146902862a181ed08c6100422385611cd20f9c106408f8b16319a00cc019035604c409782eb011e406479083c70a921bb405e8401098211e405084b8817b006400d8184811f006400d812f05d604ac1228b7f017a094c123808e817b04ac1228b7f0032006c09782eb0496037c047d1870161006609782eb0a52046c047824b1ede006403a812b048a037c5bf81350176461c61240bb8556282c4e0875b12c1023e1758253026606840d588270c5e04c40978edd011e3d8c0db408f8982023c2d9821b082d02862cd859308da13ba049cde9185235da046c26700eb03f4095405b848e136201bc3a50cce203201acbb305e900ce2a49027030900ae00d802b00631114058812a805700ac00d841b04a6091c32c811d09b2325470a8ec28057031c23d801b0836094c32b82470cb2136462f81731012386200dc0050066094c19f80630066007c0158093003600c4071829a80630c742c2801b0a52052c0ae80e303c2064c16381a7006e0c1c02d402b80c6007c2c2801b006604ac002852900621114129802b20420c74081803503c206cc0c9812d04de069c0a2805b875a24b43e14031806200d632c801e8063007c00d8063006200ac0959095032e07840d98193025a128c0ae85711a7100c60198038803f00cc031812b0506001420d82530062007c67280bd1ada31dc635401f8062007c02d80751c9e00d4688405b80c604ac141801f006201d47278ca301423442018c00500c600cc00f812b0506002c32b805b00ea393c6518e371b8200c453b40758066019600285e680c33714655404182560a0c020405b84a60b946c440318062115200fc033000a106c1b782530056002c00f8ba919560dbc6358dc505aa11ec8f78bd2803f00cc015800b0cae018c0958283000a007c6ca8dc31cca00bc020c45514ed007e019802b0016195c002806304a604ac141841b0082007c05e8edf14ee44a43c184cb0f9e46ca00fc41b1b8a018c0958283083600cc00282530056002c0209229091211f4046848904e6106c0318033000a094c015800b0082195c1b7812b050626b459184cb09f23b7c73d8df5003e3a02020c36f000a271c6b68dc508f6208416a91ee8057018c095828306de00ac019800519a646ec6a58a771d52204c3c1873d0fb22b0c672916d243e200407084451a2900ae1b7803300c604ac14180050836024c13c91bb1ada00ac07791271a9500ce031812b0066049400280410cb201e42a480d315b20b7c39f883504650106019806300f2034c77182df095e04ac094825100c900ce00d80630256016c0208061022a0b7c2c682b50bba00cc0888251000a08ac0858a3f14e60a5443985c50dde134435a866b081647843d640618bba018c095805b0082006c83586430a86139c2c68c1e8067018c095805b183e018c095805b008216342b8801b04a20014030838f05ae02ec70681e10b0a00cc0fd8b2080c30b7c08880630256016c7638a3f045a08ac020858d0036001415a806103b601d461d883506ca09840bf86f50ed6172c3d6840b0cd501d600d80630256001403a835f0dde194c35a82a080c30444031812b00b63b1c51f822b008200140dd900d0b1e05bc05d806100ea11141af855d0ddd0456031812b00b6307a088c25101a103a608a887281a7040c03bc2510256016c0a38cfc80cb165c381406380c60a8c00280d300ca0d0416c81e304a601dc32c807d136a2a5c04e82d107120f1c0ee8ea714e2341c08f807d013a00146768cd105f20b7467d407780ca0a8c0318077017f1964525407781a601942b6806300ee03e407480cf017d03e64da8377016604240cf828702ee26ba074c25706ee03a436e8619074604f408840e984ae059c1bb8005051a3bd43c881351b021ec419a831305620d3a069c03b00c627c432c806480c70a8c03b803b000a018c08780ad137e15241a082530442028c4e683791fea095c4268790814702b44f382d101a6028c4f540d38d6e15442ba8597197a03bc69140a3815a043c05184cb13c502be30c83a70e161a6c3cc8ff48147043c05684c513ca026622f8c7e80c715b40314069a1522a3c1f9406380c6019603b854880c70e0c1518077000a106c294867d0682078c12985830442018c3858065013a0264051814902ea034c08f813d172a03e403488ab236e1d8436d87570fea143409f83cb02b501a606981750e1608841c1816902c601a4057878b04fa09541c490a8815f04f43ac88410fee056c35f83cb0db61432032c58307060a043c588412235018e11085830706044406480af01d203d4084809d141e0e9c067811f033604f43ae87630d0a) (q (ReplayFast.packedGroup 6 0xcc5c5401185b60094110825305c219142ed80110386087c5a28ff70256091c135915b047e03dc0158f0f203a00d400a8f2d0c2500ae2ed8221168a3b1c002868f0d161824759818480230884129800505c23a1c11187730f0a0b6c015801105060a8c8ad919f047e08ec03b8645004a176c07b86050442094c0028659030644dc39d83432152096c2cb82fb114e3782008c2e1005608840128253000a0b6c0958079009208841299081000a1c744ab8f0f078e34f486681df1a160044796844f00d501e6170822104a6001404a402b804a088412980790546467c11f82990476176c040830f0dde2d840158aa08103060c39d407984420094129800513760b8474382230ef21ea416d812b12d601e484080810a9e007408e40818442094c00289bb05c219640f19137023e026c1bd8d5080f300144dd85db0c8a0b8417b830b0a9a01e485086a50a9e1524780844510521cbc30d808f097d01de02d8bfc80d73acc099405b800a016a02bc253000a099a012c2d505c20884012915b05b6094c11d805710960884129800504760a8c4eb882e80af009415180570442094c0028979047627ec70c405993f202ec09d896080af0094110825304760a8c1108253000a015c4b38c9500ce05b202bc00513f5009604182e1004901268e091951c51009601282210132094c0958057039e0124840807680930b6c160824100d6012202bc0250256082402c82db1e420884129864500ae009416d8f210442094c16082410a92012403582e2809308840248f1480af00d46c38bed222e015a03bc44d04cd009617082210132024412990810102107c2268961004a30a403b408185b6088404c812b076226ec11a87790f6e0244129908100760ac44b5809d01021adc32c8385023a059c4fe80871459027616d83b1137608d43bc87b70442094c4b5808106f60d0c1c291370136288c4fe91e71459026e33e868b0d1e078c04d811f0b2e07cc62d409b858a03341ad81c48133088401c409185820afc16d822104a60014186812b0122025642791c11c5222c44b540918442094c00289bb055625ac040837b0cb2152438c817908fe19a42994081994635447278c53023e209203cc3b10cfa078c1948c8080ef01dc64a8ca702ae316203bcd45139d01ce1ec80d680cb1c7403240699cbe1a0c7324065a14a078c5b1852b1a7a003c4f440478cc604f411e40378736087c17a402d800a02c200ec02d001e06140e78047003a4654151876d041e287c115822d04960f44231852c803b003c02381cf030a00b40fe81810142288c4b5811f0cb208ac3648a2f226e007423c82a30076033c0328797001e0aac3858a23144e07f401d86191dfe30c412a82310b4627f417c803703d63f8434b8a29140e2dc40344065944e04f451187f90f7210e41888a07013228a2016c00f03fa0604129823105460aac0c281cf007602ac30c83a7019e207c3c987970f2a1fd43dc8047005a28b40508a27144604f4188876914523efc1c48068805b003c33e802d2329011e64a80ef1a0d00b63a5800f113e07f41078a070872054409b813918d603cc04a809b0ca1003e002804704a60604007802d008e019404e807300f22f6468840738302003c016804700ca006c1de885d0682022a032c01b08a200e403283bd00ba031c00d86bd092e038466f8921029a3012032c42f018e006c095845107ce1af424b86df010201cc6024047805a003c00d818108a2113c2ef804700ee100c2028065018e10bc3d2849708f20ccc3648bc5011639f2032c00f00360944016809d030202441518064812304ac0948d0680ef003c016809d030206741c180bd012201e403b40bd8036094409182f3062e00ec09580bf05a20bec12b825e8123003c00d802d013a0a8c1288065817e03444f0402d801e006c04e818100ca0bcc128802d054602ac4f0831705de22c405e402d801e006c032825105e6106c04e8005030204ac141812313c20bbc6928077005a269c6748ccd189604840de406580ca0244069800e81c324845d4815519bd034e00d8181023219a43f385d508a1024632c800f00361f0442e809101a60a7c14740d38cb21f0400d885d01222834200828e812306cc801829e8117113c5068401051e06ca016c65906fa21ea009c2a30075003e00980230cfa003c045825105e6153c8d388b10591003e0998075036e00140c0800f0932128c3d2833b04a5003e07e8075001e287c00285db005a35f41e1822f0f8100b68ee849e801f0b4433a800f244a022a009c0fd0076033c03a809d005a2b3c1c1801315020b441c480d2805b03f401d80cf00460604266802d0122038c07083030d3620e441d82b281c7133404e81fd00ea0b440488181005a04cc0db8023032219f475c857d021a06d483c8f8081c32a0426680fa81bf1f5c7ab40ab817e25ac80c89550cb2006c0cf86b7007603e44c0838d0d520b4433a858b001e254405589a5093a039427d83e7141a17c41eb885c817f02fc4b5803b000a042430c80b3033e0e9c4da89b30e16037c43f897b0cca02bc4c082d101c225540e481b3040626ba070c6290b1a269c4d78699047243ba06fc109136a1c2c059819f1356198c057898105a20e2406989550c5216344d38f39039a26ba069c09d1f4102fe01d810901660d0438e80bf12d6006c34a8661136a) (ReplayFast.packedGroup 6 0xc11082530cae001476a877b0e7a1d1c3e78051009e011401782210cae3b543bd87cf00a2000c12980110836476c14882210cae0d4406540559bf2085c72d40519a262f8c692404d808a00bc001822104a6195c61280051daa37143bd8d130e7a1d1c0274045800200bc001822104a60014111877b0e7a1d1c0228e170836013c110800304a60014155800105e200bc11187750e521de43d4877b0ff61cf43b9879b002234946908cfb1a0e344456186350c66056448082a90b6201bc1958009009a03c415e854106920d1c11b404b99f61ffc68d4045805e08840018253000a088c3ba87290ef61d1c39e87730e4a00040228e17200e106c025804f81de343c8be404b9a4a345456188008093044c0e3404180060884129812b04d608fc8ad836d01d100d68ad803a8003000c01a8049052600d40208431000237147324001800600d40248293005e0884001801104a60014111877b0e7a00d40248041086201b400485d701661dd439487790f521f3c3a987730f362f8c1aa8d591c3237e48f480010d0616c45d084fd065a0af438984c50e5a0a2a020c003006a012401782210022094c00282230ef21ea43bd873d0ea6176c0208e2d1c0635ac73f908902822c2c73d84fd1cde190c74085f301ee01542d090a10cfa488419683b1066d0106001803500920a4c00180350082012657988c0808302cc4ce804101de00bc11080030022094c00282230ef61cf401a844100da1d4c00080b30bae47a40fe8181009e013402580090bb61dd439487730f360bd41b7804907ce113c2f9805109fa13cc02b906d092610bc1998b811cf1015e67d8b6b1a0e1a142d88167057901462ed8d2120da124c73e83330aee25a2024c0030442094c0028960808300bc110800304a60014111877b0e7a00d4220806d000e267405985d70eea1ca43a387731d5a35246b2868317420edc11384c51d7616bc22c8d5e806f488406a403580060884129802f000a088c3bd87cf006a00dc23d803d800608841298005039d00de1ec90fd17c6106c8ae8c25144a3e340938e7a806b000c1108011005e094c00282230ef61d4c01a847b002e356470c8df902a6148492085810302398c02a859a806b00bc11080030022094c00282230ef61d4c01a8df91ab238640a9924103021cf473288171caa14845f986570ee61e6c17a836f221600dc41b8b7b1a2603b4078804f085e48ec72d810509ee276a01ac03d002e002c1108003005e094c00282230ef61cf402080351c5a34940a991be806b08840018253002e00f4020800b000a175c01b81d3088a00d2020c003000a004420d8441175637cc7168e03107a12440a98e7b1d0213dc290403d8442000c0058253000a33446b58037805e088c3bd873d009203bc07f40318442000c12980050891005e110800300220bd422e8017072e00c201ac2210006094c019c005143100c6110800304a6001401840298442015c001c2eb006a00a41d5877b0f9e00f42ec800318ba00cc65d84ff08620f82019c035067600ac62e803308f600a4001833f197e122c0ff847b044225d42448433010a32f48c684f9214243ac65a403585d6000c01b84310676114403a8034806f0bac19d802b006e00d60148b23049e00cc23d833f006a07fc85080411ad613e4280847d1cf63a043d08e72808300a4591803308fa12245b78dc71b9a34dc3d084f91b9100d61278033000600d201bc435005100d67c88b6f16cd00ce01483ab0ef61f3c87e8f9b207a00a619d80031956093c6e18e65005e088432b804080070b94001906d00520bac6518cbf001600442eb8c89197632f4809807918b900a617582e50022000c83680291c9e002c127833b1c06373c73f8e811ad604040288155031e13f4442874f083601d2014c2eb049e0b94001800b15b61dec39e80290ea61dcc754833b006a110c0198155239e0e1c6e64033806634da01ac24f0006002c56d87731d520cec01a40299aa237040448e4a8007000c65f82eb0022000c6448c4f049e31b48b6822105ca46ec3f987750e521dec3a985d7194631740c581011822490401b8cbd00ee117420d8f070a7600a465d407788f6124483b8cb2806f000c62782e518ba08848dd83fc80070b940088221005e00dc8928e4f04461dec3a987471c0634940018e7f01020bac6b540039a4a393c1758d6b0052062c077847b000500de175803680d70cfc045403780ee00dc56d877b0e7a093c19f847b08ba01fc045806a810305544114077806e11ec014403785d600dc56d877b0e7a0b94127807f15b61dec3a3873d0bae01da03fcd2119da0224668403785ca093c19d802b05d601fc01b8d3701de3d1c7784037867600dc56d407f8442029c2228b8a80f313f4729407780ee09e41db806b80d6372a03bcdc100d70144024c44122f900de3b98ea9006500d66e58033869629da015c01b00e9004616a8010804b470401540118442009416d8011006600d4095825322b608fc17080c3001600dc32285db01ee4884850403586760b3402e884904121bac5018d1f0c8a079c7988d8680670b5400880c7004a010c0608033054601fc1848195085e0b6c11082530476041c01a85db061e0daa019c011004a010c21780c305b60884095833b059a01741298035000a0b0c2ed84c90309004616a80108057037c5084015867e)))) (q (q (ReplayFast.packedGroup 5 0x67c31b8964801700046c140098002000c1298005048e13646c1400780023692001c33b000600ac00a812a80070cec00082511b4a0cfc095806b01fa285a000c03d000211ec00b800700060044110800d0012012417a4009800e125c24982210006094c00685f300be010c0088df307ca0ccc0058009006e08840018253000a000402091c1072e315c65b400d8442000c1298005000e002c00640078052001c110800304a60014000848b143900a6003800108f6005e014841b00c1001e00382a30059001e00380170442000c1298005000200445768f83197500b6110800304a600140008c95048e275a00bc4450051001e00180070442094c002800d889e099a004c0030442094c8ad807a800f001c000848b000e00040398caa800f001c7a48016800f000400482f11946000c1108253000a3254008802d039604ac14f8de7000e1964852837a801308840018253000a000400882f500520f9c2ed818514464084369812b09220e541cb80ab137644dc285400793964652000c00900060884129800d000e11ec0178001006200cc22880111be500ce01f808502263bf2018c00900060884129800d000200bc0688431006211440018221002240dc8ed87dd05462702018c001000603440068009000e236c70c8e29090a0f241d78e26805f0034004841f00060884129844d006500360188001000e11ec001822104a600bc01f91f7001a04bc2bd8247230d00be01780090442195c76a877b0f9e1dcc3cd800304a600c400082f1209601145b48005002233ec6888d1b00960adc17b834521020a4467b40458442195c76a87730f36000c1298005002237e471b82111cb60d143ff8de905ee456c8404031806200042948009000e11ec08d80030442094c0028045007e2f348fb800d0352031417e8247044a021423b80590906150c02d4045800e0004004802f0442195c76a8773008a01343bd87cf16d10136004802f0442195c76a87730eea1ca43bd873d0e4a34944008d14808b1c9401780111cca344c72a80531462416404b85071f620152018c031000d0026003847b1e920002003c045009a00040178003002208841298657000a3b543b987790eea1e143cd87a90e52013c02884311b8a0d5470c8df91cca240403481590b62001c004822706560af42d782f70686420459d828304ba024a028c2210006094c02f80050cae00447d285f72096210c028841b1b8a024c6fc8345042101462f991db229e0a5c3d98106809f00bc022804d0442195c76a87750e521dec39e87730e4a30946e28e6510023952026c001009a3d24024c049016e43a2026c00b211901160268045005e) (ReplayFast.packedGroup 4 0x99c08e80098456000c85289bb030a073c00e86c9085e11e2000c03900060024009800300220174000820920560e5400c81310dd615247d98e97129e411c8a08526800300041298231001625ac0a8811d000625ac2f289bb05561864067881f232a1e5c1078439140d00464b580010016054c0124009800619f400480630045002600190a50cb2094c4b5800905e20b84874829d1bce0dec0194009800642944dd81e3023e0092001c003002e0234008800900360052008c0090696005c008802d2349005e00480a91b560026046802f192a00ac11680090cb2007c7148f0f05e6194c57980171c2225f461d88a6802f0d2c00b401f805608b404686590696007c3298017830a073c00b8636805f00ac04680090cb20d2c017801f007a3c3c61d82f30fda22c44be402f8056275c12582128057002c1298005069600bc01d80350056275a01dc35f007500f6094803a806f0a0c0554001800231aa019c0011b1100c61418d2c805f467c01d402da13200ea015c8f9007500a60008b26804b000469a401781ce00ea00ac08b1c510026177800880231364012400d813e3522004c00304a60014004800d0256091c135823f0022150c129868b0d1e03543048f9e802311141448184801b0004004800304a6001432d82f10ca61bdc05982ab044a)) (q (ReplayFast.packedGroup 3 0x40641ca80170042019c65d4017800600c4168885c801f000c004800f0002004c33e8f0f0cb2255c38e90a5004611fc37e866113e2000c007810f015e028c4e640098012047200ac2df1ff9002600491c100060024516801304ce00dc0008e29232a001c125801520560e543758ffd100a0c6416e8a3f016e073a00ac00310fe289c09e8663041e281c155870f0402033c30c83a713763efc00a80711dea28bc1a6839705e62282004c0030026099c01b800100ca002400340018002000c03180a48023003c4ef84cd021d0006000824b0022153c0088185039e009c2a4401580060aac387887f041e289c0238a068023) (q (ReplayFast.packedGroup 2 0xc002807d0022036c00c80d9006e001c10a835701720c8c00582f30019006606485fb1cfe14f40594011800619f485280230166078c03280ad023e0e0c014400f80060004009800f0022022c0018037000f38a400382f31161004600785370006002400980010046004408489970bf639fa008c0030022) (ReplayFast.packedGroup 1 0x1833b0006004c0008009001e001c35b80dd0166001429d80b4800b000c05983970d6e03740028e29002e0c8c00a80b8800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33200 : (runProg 6 (evenMask 217) (s33200,get4 s33200 0) p33200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z5353 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1796,Z6582,Z1796,Z1796⟩,⟨(R Z2672 u20 20),(R (R Z7625 u54 54) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4118 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5668 u48 48) u112 112),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z1928 40),(R Z6812 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3089,(R (R (R Z7849 u54 54) u116 116) u118 118),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),(R Z4740 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5853 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2154,Z6973,Z2154,Z2154⟩,(R u127 Z3260 127)⟩,⟨⟨Z671,(R (R (R Z4998 u48 48) u76 76) u112 112),Z671,Z671⟩,⟨Z1516,Z6151,Z1516,Z1516⟩,⟨Z2366,Z7233,Z2366,Z2366⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R (R Z5393 u48 48) u86 86) u112 112),Z864,Z864⟩,⟨Z1821,(R (R Z6666 u54 54) u118 118),Z1821,Z1821⟩,⟨(R u127 Z2840 127),Z7663,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z263,(R (R (R Z4300 u48 48) u86 86) u112 112),Z263,Z263⟩,⟨Z1181,Z5723,Z1181,Z1181⟩,⟨(R Z1975 u118 118),(R (R Z6836 u68 68) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u63 Z3140 63)⟩,⟨⟨Z477,Z4827,Z477,Z477⟩,⟨Z1401,(R Z5943 u116 116),Z1401,Z1401⟩,⟨Z2237,(R (R Z7029 u54 54) u118 118),Z2237,Z2237⟩,(R Z3316 u112 112)⟩,⟨⟨Z704,(R Z5028 u76 76),Z704,Z704⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6222 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7280 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z951 84),(R (R Z5484 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1837 40),(R Z6713 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7708,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4538 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u40 Z2036 40),Z6884,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R (R Z3202 u54 54) u58 58)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1438 84),(R Z6012 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2267 u48 48),Z7102,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3366⟩,⟨⟨Z721,Z5116,Z721,Z721⟩,⟨(R u88 Z1647 88),Z6418,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),(R (R Z7351 u54 54) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3617⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4006,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1063,Z5623,Z1063,Z1063⟩,⟨Z1900,(R Z6754 u68 68),Z1900,Z1900⟩,⟨Z3018,(R Z7763 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5812 u48 48) u112 112),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2121,Z6913,Z2121,Z2121⟩,(R u63 Z3241 63)⟩,⟨⟨Z618,(R (R Z4942 u76 76) u86 86),Z618,Z618⟩,⟨Z1491,Z6072,Z1491,Z1491⟩,⟨Z2338,(R Z7160 u116 116),Z2338,Z2338⟩,Z3454⟩,⟨⟨(R u79 Z745 79),Z5156,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1736,(R (R Z6526 u54 54) u118 118),Z1736,Z1736⟩,⟨Z2594,Z7440,Z2594,Z2594⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R Z5361 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1800,(R (R Z6595 u54 54) u118 118),Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z7635,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4162 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1150 u24 24),(R (R Z5683 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z1935 40),(R (R (R Z6816 u54 54) u68 68) u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3096⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5863 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2191,Z6982,Z2191,Z2191⟩,(R u63 Z3265 63)⟩,⟨⟨Z683,(R Z5003 u76 76),Z683,Z683⟩,⟨(R u90 Z1527 90),(R Z6159 u116 116),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2373,(R (R Z7246 u54 54) u118 118),Z2373,Z2373⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5408 u48 48) u86 86) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1825 40),(R Z6678 u116 116),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2849 127),(R (R Z7680 u54 54) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z269,(R (R Z4354 u48 48) u112 112),Z269,Z269⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5736 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2015,(R (R Z6845 u68 68) u116 116),Z2015,Z2015⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z483 u26 26),Z4847,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5960 u68 68),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2242,Z7041,Z2242,Z2242⟩,Z3320⟩,⟨⟨Z708,(R (R Z5040 u76 76) u106 106),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6228 u54 54) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3585⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3881,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z969,(R (R Z5504 u48 48) u112 112),Z969,Z969⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6721 u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2953 113),(R Z7724 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4576 u48 48) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1273,(R (R Z5779 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u40 Z2043 40),Z6889,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z3213⟩,⟨⟨(R u79 Z556 79),(R (R Z4898 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1454,(R (R (R Z6023 u54 54) u68 68) u118 118),Z1454,Z1454⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7116 u54 54) u118 118),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3395⟩,⟨⟨(R u15 Z728 15),Z5128,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6456,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),(R (R Z7386 u54 54) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4033 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u86 86),(R (R Z5639 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,(R (R Z6761 u68 68) u116 116),Z1907,Z1907⟩,⟨(R u127 Z3045 127),(R Z7788 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,(R (R Z4694 u48 48) u112 112),Z349,Z349⟩,⟨(R u122 (R u90 Z1329 90) 122),(R (R Z5824 u48 48) u112 112),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R Z2131 u106 106),Z6927,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4947 u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z6090 u116 116),Z1496,Z1496⟩,⟨Z2343,(R (R Z7168 u54 54) u118 118),Z2343,Z2343⟩,Z3460⟩,⟨⟨(R u79 Z749 79),(R (R Z5179 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1754,Z6551,Z1754,Z1754⟩,⟨(R u49 Z2610 49),(R (R Z7451 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1812,(R (R Z6622 u54 54) u118 118),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R (R Z7641 u54 54) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z244,(R Z4262 u86 86),Z244,Z244⟩,⟨(R u88 Z1156 88),(R (R Z5698 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1955,(R Z6825 u68 68),Z1955,Z1955⟩,(R u122 Z3110 122)⟩,⟨⟨(R u65 Z447 65),(R (R Z4764 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R (R Z5870 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2218,(R (R Z6990 u54 54) u118 118),Z2218,Z2218⟩,(R u63 Z3271 63)⟩,⟨⟨Z691,(R Z5012 u76 76),Z691,Z691⟩,⟨(R u90 Z1533 90),Z6184,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2394,Z7253,Z2394,Z2394⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R Z5415 u86 86),Z917,Z917⟩,⟨(R u40 Z1829 40),(R Z6691 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2859,Z7692,Z2859,Z2859⟩⟩,⟨⟨Z273,Z4466,Z273,Z273⟩,⟨Z1235,(R (R Z5748 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2024 u104 104),(R (R (R Z6854 u54 54) u68 68) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u90 Z502 90),Z4868,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5980 u68 68),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2250,Z7048,Z2250,Z2250⟩,Z3326⟩,⟨⟨Z713,(R (R (R Z5051 u48 48) u76 76) u112 112),Z713,Z713⟩,⟨Z1606,(R (R Z6286 u54 54) u118 118),Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R (R Z7305 u54 54) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5595,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6731 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u122 Z2992 122),Z7736,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4610,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1315 90),(R (R Z5792 u48 48) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R u40 Z2052 40) u48 48),(R (R Z6899 u54 54) u118 118),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R u122 Z3222 122)⟩,⟨⟨Z573,(R Z4908 u76 76),Z573,Z573⟩,⟨Z1470,Z6034,Z1470,Z1470⟩,⟨Z2295,(R (R Z7126 u54 54) u118 118),Z2295,Z2295⟩,Z3417⟩,⟨⟨(R u15 Z734 15),Z5137,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z7411,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4046,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1075,(R (R Z5649 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1918,(R Z6782 u68 68),Z1918,Z1918⟩,⟨(R u127 Z3056 127),(R (R Z7810 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4709 u48 48) u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5834 u48 48) u112 112),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2138,Z6935,Z2138,Z2138⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z647 79),(R Z4956 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1502,(R (R Z6096 u54 54) u118 118),Z1502,Z1502⟩,⟨Z2348,Z7191,Z2348,Z2348⟩,Z3465⟩,⟨⟨(R u79 Z753 79),(R (R Z5189 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1761,(R Z6559 u116 116),Z1761,Z1761⟩,⟨(R u113 Z2635 113),(R (R Z7481 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,Z6656,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z7650 u54 54) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z255,(R Z4290 u86 86),Z255,Z255⟩,⟨(R u88 Z1162 88),Z5708,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6830 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u63 Z3127 63)⟩,⟨⟨Z455,(R (R (R Z4795 u48 48) u86 86) u112 112),Z455,Z455⟩,⟨Z1392,Z5907,Z1392,Z1392⟩,⟨Z2225,(R (R Z7014 u54 54) u118 118),Z2225,Z2225⟩,(R u127 Z3294 127)⟩,⟨⟨Z695,(R Z5019 u76 76),Z695,Z695⟩,⟨Z1542,Z6204,Z1542,Z1542⟩,⟨(R Z2398 u112 112),(R (R Z7263 u54 54) u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5457 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,(R (R (R Z6701 u54 54) u116 116) u118 118),Z1833,Z1833⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7697,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z284,Z4510,Z284,Z284⟩,⟨(R Z1257 u26 26),(R (R Z5757 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2029,(R (R Z6875 u68 68) u116 116),Z2029,Z2029⟩,(R (R Z3198 u54 54) u58 58)⟩,⟨⟨(R u15 Z517 15),(R (R Z4872 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1429 84),(R Z5994 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2257,Z7070,Z2257,Z2257⟩,Z3353⟩,⟨⟨Z717,(R Z5079 u86 86),Z717,Z717⟩,⟨(R Z1630 u24 24),Z6318,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z7341 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z5607,Z1027,Z1027⟩,⟨Z1894,(R Z6738 u68 68),Z1894,Z1894⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z7756 u116 116),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4636 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),(R (R Z5803 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2105,Z6906,Z2105,Z2105⟩,(R u63 Z3235 63)⟩,⟨⟨Z585,(R Z4920 u76 76),Z585,Z585⟩,⟨Z1480,Z6052,Z1480,Z1480⟩,⟨Z2326,(R (R Z7135 u54 54) u118 118),Z2326,Z2326⟩,Z3436⟩,⟨⟨(R u15 Z741 15),(R (R Z5144 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z6488 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z7429,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4078 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1093,Z5658,Z1093,Z1093⟩,⟨Z1923,(R (R (R Z6791 u54 54) u68 68) u118 118),Z1923,Z1923⟩,⟨(R u127 Z3063 127),(R (R Z7838 u54 54) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4716 u48 48) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1343,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1343,Z1343⟩,⟨Z2145,Z6960,Z2145,Z2145⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z658 79),(R Z4983 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1509,Z6135,Z1509,Z1509⟩,⟨Z2356,(R (R Z7225 u54 54) u118 118),Z2356,Z2356⟩,Z3493⟩,⟨⟨Z758,(R Z5342 u86 86),Z758,Z758⟩,⟨Z1786,(R (R Z6564 u54 54) u118 118),Z1786,Z1786⟩,⟨Z2658,(R (R Z7595 u54 54) u118 118),Z2658,Z2658⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z5354 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1797,Z6583,Z1797,Z1797⟩,⟨(R Z2673 u20 20),(R (R (R Z7630 u54 54) u116 116) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4126 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5671,Z1129,Z1129⟩,⟨Z1929,(R Z6813 u68 68),Z1929,Z1929⟩,Z3091⟩,⟨⟨(R u1 Z415 1),(R Z4741 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,(R (R Z5857 u48 48) u112 112),Z1361,Z1361⟩,⟨(R Z2157 u58 58),Z6977,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u127 Z3261 127)⟩,⟨⟨Z676,(R Z5000 u76 76),Z676,Z676⟩,⟨Z1520,Z6152,Z1520,Z1520⟩,⟨Z2367,(R (R Z7236 u54 54) u118 118),Z2367,Z2367⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1822,(R (R Z6667 u54 54) u118 118),Z1822,Z1822⟩,⟨(R u127 Z2841 127),(R (R Z7665 u54 54) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z264,(R Z4302 u86 86),Z264,Z264⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5724,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z6837 u54 54) u68 68) u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z480 u26 26),(R (R Z4834 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1404,(R (R Z5947 u54 54) u118 118),Z1404,Z1404⟩,⟨Z2238,(R (R Z7032 u54 54) u118 118),Z2238,Z2238⟩,Z3317⟩,⟨⟨Z705,(R (R Z5029 u76 76) u106 106),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6225 u54 54) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7281 u54 54) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1838,(R Z6714 u68 68),Z1838,Z1838⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7710 u54 54) u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z295,Z4542,Z295,Z295⟩,⟨(R u90 Z1265 90),(R Z5772 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u40 Z2037 40),Z6885,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R (R Z3203 u54 54) u58 58)⟩,⟨⟨(R u79 Z550 79),(R (R Z4890 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z6018 u68 68) u116 116),Z1447,Z1447⟩,⟨Z2276,Z7107,Z2276,Z2276⟩,Z3372⟩,⟨⟨Z722,(R (R Z5123 u48 48) u112 112),Z722,Z722⟩,⟨(R u88 Z1650 88),Z6431,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2532 113),(R (R Z7360 u54 54) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3618⟩⟩,⟨⟨⟨Z146,Z4014,Z146,Z146⟩,⟨Z1064,Z5624,Z1064,Z1064⟩,⟨Z1901,(R Z6755 u68 68),Z1901,Z1901⟩,⟨(R u63 Z3024 63),(R (R Z7764 u54 54) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4670 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),(R (R Z5813 u48 48) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2122,(R Z6914 u116 116),Z2122,Z2122⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z4943 u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1493,Z6080,Z1493,Z1493⟩,⟨Z2339,Z7163,Z2339,Z2339⟩,Z3455⟩,⟨⟨(R u79 Z746 79),(R (R Z5161 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1737,(R (R Z6528 u54 54) u118 118),Z1737,Z1737⟩,⟨(R u49 Z2595 49),(R Z7441 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3765,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u79 Z792 79),(R Z5363 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1801,(R (R Z6596 u54 54) u118 118),Z1801,Z1801⟩,⟨(R u113 Z2739 113),Z7638,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4170,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1151 u24 24),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1937 40),(R Z6818 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u122 Z3100 122)⟩,⟨⟨(R u65 Z440 65),Z4757,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5864 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2212,Z6987,Z2212,Z2212⟩,(R u63 Z3266 63)⟩,⟨⟨Z688,(R (R Z5005 u76 76) u106 106),Z688,Z688⟩,⟨Z1529,(R (R Z6162 u54 54) u118 118),Z1529,Z1529⟩,⟨Z2382,Z7248,Z2382,Z2382⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1826,(R Z6680 u116 116),Z1826,Z1826⟩,⟨(R u127 Z2850 127),(R (R Z7683 u54 54) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z270,Z4426,Z270,Z270⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5739 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2016,(R (R (R Z6846 u54 54) u68 68) u118 118),Z2016,Z2016⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z4855 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5962 u68 68),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2244,Z7042,Z2244,Z2244⟩,Z3321⟩,⟨⟨Z710,(R (R (R Z5043 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6235,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z7294,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3586⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5505 u48 48) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6726 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R (R Z7725 u54 54) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4578,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1274,(R (R Z5783 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u40 Z2046 40),Z6895,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u122 Z3215 122)⟩,⟨⟨(R u79 Z557 79),(R (R Z4899 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1455,(R (R (R Z6024 u54 54) u68 68) u118 118),Z1455,Z1455⟩,⟨(R (R Z2292 u76 76) u106 106),Z7118,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3397⟩,⟨⟨(R u15 Z730 15),Z5129,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R (R Z7390 u54 54) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4034 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5643 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,(R (R (R Z6762 u54 54) u68 68) u118 118),Z1911,Z1911⟩,⟨(R u127 Z3049 127),(R (R Z7789 u54 54) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,(R (R Z4696 u48 48) u112 112),Z353,Z353⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5828 u48 48) u112 112),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R Z2133 u106 106),(R Z6929 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R (R Z6093 u54 54) u118 118),Z1497,Z1497⟩,⟨Z2344,(R (R (R Z7170 u54 54) u116 116) u118 118),Z2344,Z2344⟩,Z3462⟩,⟨⟨(R u79 Z750 79),(R (R Z5183 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1757,Z6552,Z1757,Z1757⟩,⟨(R u113 Z2632 113),(R (R Z7459 u54 54) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5370 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1813,(R (R Z6623 u54 54) u118 118),Z1813,Z1813⟩,⟨(R Z2750 u118 118),Z7646,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z247,(R Z4270 u86 86),Z247,Z247⟩,⟨(R u88 Z1158 88),(R (R Z5702 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1957,(R (R Z6826 u68 68) u116 116),Z1957,Z1957⟩,(R u122 Z3113 122)⟩,⟨⟨(R u65 Z449 65),(R Z4788 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,(R (R Z5871 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2219,(R (R Z6999 u54 54) u118 118),Z2219,Z2219⟩,(R u63 Z3273 63)⟩,⟨⟨Z692,(R (R Z5014 u76 76) u106 106),Z692,Z692⟩,⟨Z1536,Z6188,Z1536,Z1536⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7254 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,(R Z5417 u86 86),Z934,Z934⟩,⟨(R u40 Z1830 40),(R (R Z6694 u54 54) u118 118),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u40 Z2865 40),Z7693,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z275,Z4470,Z275,Z275⟩,⟨Z1247,(R (R Z5749 u48 48) u112 112),Z1247,Z1247⟩,⟨(R Z2025 u104 104),(R (R (R Z6861 u54 54) u68 68) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4869 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1424 90),(R Z5984 u68 68),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2251,Z7049,Z2251,Z2251⟩,Z3328⟩,⟨⟨Z714,(R (R (R Z5052 u48 48) u76 76) u112 112),Z714,Z714⟩,⟨(R Z1627 u24 24),(R (R Z6288 u54 54) u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),(R (R Z7330 u54 54) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3959 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5599,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1871,(R Z6733 u68 68),Z1871,Z1871⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z7738 u116 116),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u15 Z314 15),Z4618,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1317 90),(R Z5796 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,(R Z3227 u118 118)⟩,⟨⟨Z579,(R Z4910 u76 76),Z579,Z579⟩,⟨Z1471,Z6036,Z1471,Z1471⟩,⟨Z2300,Z7132,Z2300,Z2300⟩,Z3418⟩,⟨⟨(R u15 Z735 15),Z5138,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z7412,Z2541,Z2541⟩,Z3642⟩⟩,⟨⟨⟨Z194,(R Z4050 u76 76),Z194,Z194⟩,⟨Z1081,Z5653,Z1081,Z1081⟩,⟨Z1919,(R Z6783 u68 68),Z1919,Z1919⟩,⟨(R u127 Z3057 127),(R (R (R Z7815 u54 54) u116 116) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4710 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5838 u106 106),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2140,Z6941,Z2140,Z2140⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1503,Z6110,Z1503,Z1503⟩,⟨Z2353,Z7197,Z2353,Z2353⟩,Z3488⟩,⟨⟨(R u79 Z754 79),Z5190,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1762 u106 106),(R (R Z6561 u54 54) u118 118),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2636 113),(R (R Z7484 u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5380 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1818,Z6659,Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z7656,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,(R Z4294 u86 86),Z258,Z258⟩,⟨Z1167,(R (R Z5713 u48 48) u112 112),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R Z6833 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 Z3128 63)⟩,⟨⟨Z459,Z4804,Z459,Z459⟩,⟨Z1393,Z5911,Z1393,Z1393⟩,⟨Z2229,(R (R Z7025 u54 54) u118 118),Z2229,Z2229⟩,(R u127 Z3295 127)⟩,⟨⟨Z696,(R Z5023 u76 76),Z696,Z696⟩,⟨(R u90 Z1545 90),Z6212,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7269 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R (R Z5460 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,(R (R (R Z6702 u54 54) u116 116) u118 118),Z1834,Z1834⟩,⟨Z2912,Z7701,Z2912,Z2912⟩⟩,⟨⟨Z286,Z4522,Z286,Z286⟩,⟨(R Z1259 u26 26),Z5759,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u40 Z2031 40),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R (R Z3199 u54 54) u58 58)⟩,⟨⟨(R u15 Z518 15),Z4877,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5998 u68 68),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2258,Z7071,Z2258,Z2258⟩,Z3355⟩,⟨⟨Z718,(R (R (R Z5084 u48 48) u86 86) u112 112),Z718,Z718⟩,⟨(R Z1631 u24 24),Z6331,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z7343,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1045,Z5608,Z1045,Z1045⟩,⟨Z1896,(R Z6744 u68 68),Z1896,Z1896⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z7757 u54 54) u118 118),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u79 Z331 79),Z4646,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5805,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2107,Z6907,Z2107,Z2107⟩,(R u63 Z3237 63)⟩,⟨⟨Z587,(R (R Z4939 u76 76) u86 86),Z587,Z587⟩,⟨Z1481,Z6056,Z1481,Z1481⟩,⟨Z2327,Z7141,Z2327,Z2327⟩,Z3437⟩,⟨⟨(R u79 Z742 79),Z5146,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1723,Z6504,Z1723,Z1723⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7430,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4094 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1097 u24 24),(R (R Z5659 u48 48) u112 112),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1924,(R Z6807 u68 68),Z1924,Z1924⟩,⟨Z3068,(R (R (R Z7840 u54 54) u116 116) u118 118),Z3068,Z3068⟩⟩,⟨⟨Z406,(R (R Z4718 u48 48) u112 112),Z406,Z406⟩,⟨Z1344,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1344,Z1344⟩,⟨Z2147,(R (R Z6969 u54 54) u118 118),Z2147,Z2147⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1510,Z6138,Z1510,Z1510⟩,⟨Z2357,Z7227,Z2357,Z2357⟩,Z3495⟩,⟨⟨(R u15 Z759 15),(R (R Z5345 u86 86) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1787,Z6570,Z1787,Z1787⟩,⟨Z2664,(R Z7602 u116 116),Z2664,Z2664⟩,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R Z5356 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1798,(R Z6591 u116 116),Z1798,Z1798⟩,⟨Z2700,Z7633,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1141,(R (R Z5676 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1931,(R Z6814 u68 68),Z1931,Z1931⟩,(R Z3093 u58 58)⟩,⟨⟨(R u1 Z426 1),(R (R Z4744 u76 76) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R (R Z5858 u48 48) u112 112),Z1363,Z1363⟩,⟨(R Z2162 u58 58),Z6978,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u127 Z3263 127)⟩,⟨⟨Z677,(R Z5001 u76 76),Z677,Z677⟩,⟨(R Z1522 u26 26),Z6155,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2368,Z7243,Z2368,Z2368⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z5401 u86 86) u106 106),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1823 40),(R (R Z6668 u54 54) u118 118),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2846 127),Z7674,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z267,(R Z4306 u86 86),Z267,Z267⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5728 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1977,(R Z6839 u68 68),Z1977,Z1977⟩,(R u127 Z3152 127)⟩,⟨⟨Z481,Z4836,Z481,Z481⟩,⟨Z1413,(R Z5954 u68 68),Z1413,Z1413⟩,⟨Z2240,(R (R (R Z7034 u54 54) u116 116) u118 118),Z2240,Z2240⟩,Z3318⟩,⟨⟨Z706,(R (R (R Z5032 u48 48) u76 76) u112 112),Z706,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6226 u54 54) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7285 u54 54) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z953 84),(R (R Z5495 u48 48) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1846,(R Z6719 u68 68),Z1846,Z1846⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7721 u54 54) u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R Z296 u86 86),Z4550,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1267 90),(R (R Z5775 u48 48) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u40 Z2040 40),Z6886,(R u40 Z2040 40),(R u40 Z2040 40)⟩,(R u122 Z3209 122)⟩,⟨⟨(R u79 Z551 79),(R (R Z4894 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z6019 u68 68) u116 116),Z1452,Z1452⟩,⟨(R (R Z2289 u106 106) u112 112),Z7108,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3375⟩,⟨⟨Z723,Z5125,Z723,Z723⟩,⟨(R u88 Z1652 88),(R (R Z6442 u54 54) u118 118),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2533 113),(R (R Z7368 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3619⟩⟩,⟨⟨⟨Z152,Z4026,Z152,Z152⟩,⟨Z1065,(R (R Z5628 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1905,(R Z6758 u68 68),Z1905,Z1905⟩,⟨(R u63 Z3025 63),(R (R (R Z7766 u54 54) u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4678 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5818 u106 106),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2125,(R (R Z6915 u54 54) u118 118),Z2125,Z2125⟩,(R u63 Z3244 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z4944 u76 76) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1494,Z6083,Z1494,Z1494⟩,⟨Z2341,(R (R Z7165 u54 54) u118 118),Z2341,Z2341⟩,Z3456⟩,⟨⟨(R u79 Z747 79),(R (R Z5168 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1750,Z6535,Z1750,Z1750⟩,⟨(R u49 Z2597 49),(R (R Z7442 u54 54) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5364 u86 86),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1808,Z6608,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z7639,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4174 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z5691 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1939 40),(R Z6819 u68 68),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u122 Z3101 122)⟩,⟨⟨(R u65 Z441 65),(R Z4761 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5865 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2214,Z6988,Z2214,Z2214⟩,(R u63 Z3268 63)⟩,⟨⟨Z689,(R (R (R Z5008 u48 48) u76 76) u112 112),Z689,Z689⟩,⟨Z1530,(R (R Z6163 u54 54) u118 118),Z1530,Z1530⟩,⟨Z2383,Z7251,Z2383,Z2383⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 (R u84 Z905 84) 90),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1827,(R (R Z6683 u54 54) u118 118),Z1827,Z1827⟩,⟨(R u127 Z2852 127),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z271,Z4446,Z271,Z271⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5743 u48 48) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2019,(R Z6851 u68 68),Z2019,Z2019⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z485 u26 26),Z4857,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5964 u68 68),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2245,Z7043,Z2245,Z2245⟩,Z3324⟩,⟨⟨Z711,(R Z5045 u76 76),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6248,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z7295,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z998 84),(R Z5591 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z6728 u68 68) u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2956 113),(R (R Z7728 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,(R (R Z4606 u48 48) u112 112),Z300,Z300⟩,⟨Z1277,(R (R Z5784 u48 48) u112 112),Z1277,Z1277⟩,⟨(R u40 Z2049 40),Z6896,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u122 Z3216 122)⟩,⟨⟨(R Z562 u76 76),(R (R Z4900 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1456,Z6030,Z1456,Z1456⟩,⟨(R (R Z2293 u76 76) u112 112),Z7123,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R (R Z5134 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6464,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z7393 u54 54) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4042,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z5647 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,(R (R (R Z6777 u54 54) u68 68) u118 118),Z1912,Z1912⟩,⟨(R u127 Z3050 127),(R (R Z7792 u54 54) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u40 Z360 40),Z4702,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1331 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2134 u106 106),(R (R Z6930 u54 54) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4950 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R (R Z6094 u54 54) u118 118),Z1499,Z1499⟩,⟨Z2345,(R (R Z7186 u54 54) u118 118),Z2345,Z2345⟩,Z3463⟩,⟨⟨(R u79 Z751 79),(R (R Z5187 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1759 u106 106),Z6555,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z7466 u54 54) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5371 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1814,(R (R Z6624 u54 54) u118 118),Z1814,Z1814⟩,⟨Z2806,Z7647,Z2806,Z2806⟩⟩,⟨⟨Z249,(R Z4282 u86 86),Z249,Z249⟩,⟨(R u88 Z1159 88),(R (R Z5703 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1959,(R (R (R Z6827 u54 54) u68 68) u118 118),Z1959,Z1959⟩,(R Z3122 u116 116)⟩,⟨⟨(R u65 Z450 65),(R Z4790 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,Z5895,Z1389,Z1389⟩,⟨Z2223,(R (R Z7007 u54 54) u118 118),Z2223,Z2223⟩,(R u127 Z3291 127)⟩,⟨⟨Z693,(R Z5015 u76 76),Z693,Z693⟩,⟨(R u90 Z1538 90),Z6194,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7255 u54 54) u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R (R Z5439 u48 48) u112 112),Z935,Z935⟩,⟨(R u40 Z1831 40),(R (R Z6695 u54 54) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u40 Z2876 40),(R Z7694 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z277,(R (R Z4498 u48 48) u112 112),Z277,Z277⟩,⟨Z1248,Z5752,Z1248,Z1248⟩,⟨(R Z2027 u104 104),(R (R (R Z6872 u54 54) u68 68) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3175⟩,⟨⟨Z512,Z4870,Z512,Z512⟩,⟨(R u84 Z1425 84),(R Z5991 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,(R (R Z7051 u54 54) u118 118),Z2252,Z2252⟩,Z3351⟩,⟨⟨Z715,(R (R (R Z5053 u48 48) u76 76) u112 112),Z715,Z715⟩,⟨(R Z1628 u24 24),Z6299,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z7332,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3971,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5601 u106 106),Z1023,Z1023⟩,⟨Z1881,(R Z6736 u68 68),Z1881,Z1881⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z7739 u54 54) u118 118),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4630,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5797 u106 106),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2084,Z6902,Z2084,Z2084⟩,(R u63 Z3232 63)⟩,⟨⟨Z580,(R (R (R Z4917 u48 48) u76 76) u112 112),Z580,Z580⟩,⟨Z1478,Z6042,Z1478,Z1478⟩,⟨Z2318,Z7133,Z2318,Z2318⟩,Z3420⟩,⟨⟨(R u15 Z737 15),Z5139,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6486 u54 54) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R (R Z7421 u54 54) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4058 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,Z5654,Z1082,Z1082⟩,⟨Z1920,(R Z6788 u68 68),Z1920,Z1920⟩,⟨(R u127 Z3061 127),(R (R Z7835 u54 54) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4711 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1335 90),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2141,Z6942,Z2141,Z2141⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z656 79),(R Z4964 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1504,Z6122,Z1504,Z1504⟩,⟨Z2354,Z7198,Z2354,Z2354⟩,Z3489⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1763 u106 106),(R (R Z6562 u54 54) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2645 u116 116),(R (R (R Z7486 u54 54) u116 116) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1819 40),Z6660,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2834 127),(R Z7657 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z261,(R (R (R Z4298 u48 48) u86 86) u112 112),Z261,Z261⟩,⟨Z1168,Z5716,Z1168,Z1168⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6834 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u63 Z3137 63)⟩,⟨⟨Z466,(R (R Z4809 u48 48) u112 112),Z466,Z466⟩,⟨Z1394,Z5915,Z1394,Z1394⟩,⟨Z2230,Z7027,Z2230,Z2230⟩,(R u127 Z3297 127)⟩,⟨⟨Z697,(R (R (R Z5025 u48 48) u76 76) u112 112),Z697,Z697⟩,⟨(R Z1550 u86 86),Z6214,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2401,(R (R Z7270 u54 54) u118 118),Z2401,Z2401⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z949 84),(R (R Z5469 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1835 40),(R (R (R Z6703 u54 54) u116 116) u118 118),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2932 49),(R Z7702 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z288,(R Z4526 u106 106),Z288,Z288⟩,⟨(R Z1260 u26 26),(R (R Z5764 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u40 Z2033 40),(R (R (R Z6879 u54 54) u68 68) u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R Z3200 u58 58)⟩,⟨⟨(R u15 Z519 15),Z4878,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1433 90),(R Z6008 u68 68),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2262,Z7077,Z2262,Z2262⟩,Z3357⟩,⟨⟨Z719,(R Z5086 u86 86),Z719,Z719⟩,⟨(R u88 Z1643 88),(R (R Z6342 u54 54) u118 118),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2529 113),Z7344,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R (R Z5613 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1897,(R (R (R Z6746 u54 54) u68 68) u118 118),Z1897,Z1897⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z7760 u116 116),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4654 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1322 90),(R (R Z5807 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2108,Z6909,Z2108,Z2108⟩,(R u63 Z3238 63)⟩,⟨⟨Z588,(R (R Z4940 u76 76) u86 86),Z588,Z588⟩,⟨Z1482,Z6066,Z1482,Z1482⟩,⟨Z2329,(R (R Z7143 u54 54) u118 118),Z2329,Z2329⟩,Z3451⟩,⟨⟨(R u79 Z743 79),Z5147,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1734,Z6512,Z1734,Z1734⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z7432 u54 54) u118 118),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3661⟩⟩,⟨⟨⟨Z218,(R Z4102 u76 76),Z218,Z218⟩,⟨(R (R Z1098 u24 24) u54 54),Z5661,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u40 Z1925 40),(R Z6809 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3071,(R (R Z7844 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),Z4730,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1349,Z1349⟩,⟨Z2149,Z6971,Z2149,Z2149⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z660 79),(R Z4991 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1514,Z6140,Z1514,Z1514⟩,⟨Z2358,Z7228,Z2358,Z2358⟩,Z3496⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z6578,Z1788,Z1788⟩,⟨(R Z2670 u20 20),(R Z7620 u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z6594 u54 54) u118 118),Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z7634,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4158,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,Z5679,Z1142,Z1142⟩,⟨Z1933,(R (R Z6815 u68 68) u116 116),Z1933,Z1933⟩,(R Z3094 u58 58)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5859 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2189,(R (R Z6980 u54 54) u118 118),Z2189,Z2189⟩,Z3264⟩,⟨⟨Z678,(R Z5002 u76 76),Z678,Z678⟩,⟨(R Z1525 u26 26),Z6156,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R Z2369 u48 48),Z7244,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5404 u48 48) u86 86) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1824 40),Z6675,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2847 127),(R (R Z7676 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z268,(R Z4310 u86 86),Z268,Z268⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z1978 40),(R Z6843 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z482 u26 26),(R (R Z4845 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5959 u68 68),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2241,Z7038,Z2241,Z2241⟩,Z3319⟩,⟨⟨Z707,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z707,Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6227 u54 54) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7288 u54 54) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,(R (R Z5503 u48 48) u112 112),Z960,Z960⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6720 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),Z7723,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4574 u48 48) u112 112),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u90 Z1268 90),Z5777,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u40 Z2042 40),Z6888,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u122 Z3210 122)⟩,⟨⟨(R u79 Z555 79),Z4896,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1453,(R (R (R Z6022 u54 54) u68 68) u118 118),Z1453,Z1453⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z7114,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3378⟩,⟨⟨(R u15 Z726 15),Z5127,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1655,(R (R Z6444 u54 54) u118 118),Z1655,Z1655⟩,⟨(R u113 Z2534 113),(R (R Z7375 u54 54) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩⟩,⟨⟨⟨Z159,Z4030,Z159,Z159⟩,⟨Z1069,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1069,Z1069⟩,⟨Z1906,(R Z6759 u68 68),Z1906,Z1906⟩,⟨(R u63 Z3037 63),(R (R Z7774 u54 54) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4680 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1328 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2130 u106 106),Z6921,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z6088,Z1495,Z1495⟩,⟨Z2342,(R Z7167 u116 116),Z2342,Z2342⟩,Z3458⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1751,Z6548,Z1751,Z1751⟩,⟨(R u49 Z2598 49),(R Z7450 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5366 u86 86) u106 106),Z811,Z811⟩,⟨Z1809,Z6611,Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z7640 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R (R Z5694 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1942,(R Z6820 u68 68),Z1942,Z1942⟩,(R u122 Z3109 122)⟩,⟨⟨(R u65 Z446 65),Z4763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R Z5869 u48 48) u112 112),Z1383,Z1383⟩,⟨Z2217,(R Z6989 u116 116),Z2217,Z2217⟩,(R u63 Z3269 63)⟩,⟨⟨Z690,(R Z5011 u76 76),Z690,Z690⟩,⟨(R u90 Z1532 90),(R (R Z6164 u54 54) u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2384,Z7252,Z2384,Z2384⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,(R (R Z6684 u54 54) u118 118),Z1828,Z1828⟩,⟨Z2855,Z7691,Z2855,Z2855⟩⟩,⟨⟨Z272,(R (R Z4454 u48 48) u112 112),Z272,Z272⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5747 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2022,(R (R Z6853 u68 68) u116 116),Z2022,Z2022⟩,(R u127 Z3164 127)⟩,⟨⟨(R u90 Z491 90),(R (R Z4864 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1421 90),(R Z5970 u68 68),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2246,Z7047,Z2246,Z2246⟩,Z3325⟩,⟨⟨Z712,(R (R (R Z5047 u48 48) u76 76) u112 112),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z7296,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5594 u48 48) u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z6729 u54 54) u68 68) u118 118),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2958 113),(R (R (R Z7730 u54 54) u116 116) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4608 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5785 u48 48) u112 112),Z1287,Z1287⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6898 u116 116),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,Z3219⟩,⟨⟨Z567,(R (R Z4905 u76 76) u86 86),Z567,Z567⟩,⟨Z1468,Z6031,Z1468,Z1468⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z7124,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3413⟩,⟨⟨(R u15 Z732 15),Z5136,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6472,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),(R (R (R Z7395 u54 54) u116 116) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4044,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1074 u86 86),(R (R Z5648 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1913,(R Z6781 u68 68),Z1913,Z1913⟩,⟨(R u127 Z3051 127),(R (R (R Z7794 u54 54) u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4706,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5833 u48 48) u112 112),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2137,Z6934,Z2137,Z2137⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4951 u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R (R Z6095 u54 54) u118 118),Z1500,Z1500⟩,⟨Z2347,Z7190,Z2347,Z2347⟩,Z3464⟩,⟨⟨(R u79 Z752 79),(R (R Z5188 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1760 u106 106),(R Z6558 u116 116),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2634 113),(R (R Z7477 u54 54) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5375 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1815,Z6655,Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z7648,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z251,(R (R Z4286 u86 86) u106 106),Z251,Z251⟩,⟨(R u88 Z1161 88),(R (R Z5704 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1968,(R Z6829 u68 68),Z1968,Z1968⟩,Z3124⟩,⟨⟨(R u65 Z452 65),(R (R Z4792 u86 86) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z5903,Z1390,Z1390⟩,⟨Z2224,(R Z7013 u116 116),Z2224,Z2224⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,(R (R (R Z5017 u48 48) u76 76) u112 112),Z694,Z694⟩,⟨(R u90 Z1539 90),Z6202,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7262 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z5450 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,(R (R Z6696 u54 54) u118 118),Z1832,Z1832⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7695 u54 54) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z282,Z4502,Z282,Z282⟩,⟨(R Z1256 u26 26),(R Z5754 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2028 u104 104),(R Z6874 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3177⟩,⟨⟨(R u15 Z513 15),Z4871,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1427,(R Z5992 u68 68),Z1427,Z1427⟩,⟨Z2256,(R (R Z7066 u54 54) u118 118),Z2256,Z2256⟩,Z3352⟩,⟨⟨Z716,(R Z5078 u86 86),Z716,Z716⟩,⟨Z1629,Z6303,Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z7339,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3974 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z5604 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1893,(R Z6737 u68 68),Z1893,Z1893⟩,⟨(R u122 Z3002 122),(R (R Z7746 u54 54) u118 118),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4634 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1319 90),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2087,Z6905,Z2087,Z2087⟩,(R u63 Z3234 63)⟩,⟨⟨Z581,(R Z4919 u76 76),Z581,Z581⟩,⟨Z1479,Z6050,Z1479,Z1479⟩,⟨Z2319,(R Z7134 u116 116),Z2319,Z2319⟩,Z3434⟩,⟨⟨(R u15 Z738 15),Z5140,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6487 u54 54) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z7423,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4070 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,(R Z5656 u106 106),Z1084,Z1084⟩,⟨Z1922,(R (R Z6790 u68 68) u116 116),Z1922,Z1922⟩,⟨(R u127 Z3062 127),(R Z7837 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4714 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R Z5841 u106 106),Z1341,Z1341⟩,⟨Z2143,(R (R Z6944 u54 54) u118 118),Z2143,Z2143⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z657 79),(R Z4982 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1508,Z6127,Z1508,Z1508⟩,⟨Z2355,(R (R Z7200 u54 54) u118 118),Z2355,Z2355⟩,Z3491⟩,⟨⟨(R u79 Z757 79),(R Z5341 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z6563 u54 54) u118 118),Z1765,Z1765⟩,⟨Z2652,(R (R Z7586 u54 54) u118 118),Z2652,Z2652⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5389 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1820,(R Z6663 u116 116),Z1820,Z1820⟩,⟨(R u127 Z2837 127),(R (R Z7658 u54 54) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z262,(R (R (R Z4299 u48 48) u86 86) u112 112),Z262,Z262⟩,⟨Z1171,(R (R Z5721 u48 48) u112 112),Z1171,Z1171⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6835 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u63 Z3139 63)⟩,⟨⟨Z472,Z4826,Z472,Z472⟩,⟨Z1400,Z5934,Z1400,Z1400⟩,⟨Z2236,(R Z7028 u116 116),Z2236,Z2236⟩,(R u127 Z3299 127)⟩,⟨⟨Z702,(R Z5027 u76 76),Z702,Z702⟩,⟨Z1553,Z6216,Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7279,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R (R Z5477 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1836 40),(R (R (R Z6704 u54 54) u116 116) u118 118),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z7703 u54 54) u118 118),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z291,Z4534,Z291,Z291⟩,⟨(R u90 Z1262 90),(R Z5768 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u40 Z2034 40),(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,(R Z3201 u54 54)⟩,⟨⟨(R u15 Z525 15),(R (R Z4879 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z6011 u68 68),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2264 u48 48),(R (R Z7080 u54 54) u118 118),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3359⟩,⟨⟨Z720,(R (R Z5098 u48 48) u112 112),Z720,Z720⟩,⟨(R u88 Z1646 88),(R (R Z6344 u54 54) u118 118),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),Z7349,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R (R Z5621 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1899,(R Z6752 u68 68),Z1899,Z1899⟩,⟨(R u122 (R Z3012 u106 106) 122),(R (R Z7761 u54 54) u118 118),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5811 u48 48) u112 112),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2109,Z6912,Z2109,Z2109⟩,(R u63 Z3239 63)⟩,⟨⟨Z590,(R (R Z4941 u76 76) u86 86),Z590,Z590⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨Z2330,(R (R Z7150 u54 54) u118 118),Z2330,Z2330⟩,Z3452⟩,⟨⟨(R u79 Z744 79),(R (R Z5153 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,Z6516,Z1735,Z1735⟩,⟨(R u113 Z2577 113),Z7439,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5662,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z1926 40),(R Z6810 u68 68),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z3079,(R (R (R Z7846 u54 54) u116 116) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z411 1),(R Z4738 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1355,Z1355⟩,⟨Z2151,Z6972,Z2151,Z2151⟩,(R u127 Z3259 127)⟩,⟨⟨Z669,(R Z4992 u76 76),Z669,Z669⟩,⟨Z1515,Z6148,Z1515,Z1515⟩,⟨Z2365,Z7232,Z2365,Z2365⟩,Z3498⟩,⟨⟨(R u15 Z761 15),(R Z5350 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,Z6580,Z1789,Z1789⟩,⟨(R Z2671 u20 20),(R Z7624 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33200 ok33200)
