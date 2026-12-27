import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s26018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738192) (lf 882808888305942588) (lf 57349)) (node (lf 1540266) (lf 8264925063722461151272) (lf 1540266) (lf 1540266)) (node (lf 62127843434573) (lf 105014500835364) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 9002812825677532119052) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 878307492936286266) (lf 990902975944425546) (lf 13624369291)) (node (lf 101717107957927) (lf 7379562420672666271798) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 936852082962071612) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664395965) (lf 7748434233061047418900) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101165808402580) (lf 783712100156669968) (lf 101165808402580) (lf 101165808402580)) (node (lf 16980123837) (lf 8043708267617806041160) (lf 16980123837) (lf 16980123837)) (node (lf 53332555702301) (lf 134153237332056) (lf 53332555702301) (lf 53332555702301)) (node (lf 3391773) (lf 891813885987192868) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 131948912214032) (lf 1826967) (lf 1826967)) (node (lf 48933703852041) (lf 105015306240008) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007269) (lf 936849882931986440) (lf 2007269) (lf 2007269)) (node (lf 3490127) (lf 7674674294856513683506) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1204363) (lf 131952334995472) (lf 1098981670956761148) (lf 1204363)) (node (lf 3154452497) (lf 8043645199630836695080) (lf 3154452497) (lf 3154452497)) (node (lf 62127843385361) (lf 14965997604) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 7305793435686459179020) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 1135014321366990912) (lf 5301739535) (lf 5301739535)) (node (lf 4362543145) (lf 900822185693216826) (lf 4362543145) (lf 4362543145)) (node (lf 999917328870719638) (lf 107758515585092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105591) (lf 8117414150532183326740) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1080956277062172688) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 113255335444556) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 138553499295900) (lf 882782497342062600) (lf 138553499295900) (lf 138553499295900)) (node (lf 3211559) (lf 1098986069003108388) (lf 3211559) (lf 3211559))) (node (node (lf 319523) (lf 8264898035527627112476) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 134155384815624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892521) (lf 107758045659144) (lf 1892521) (lf 1892521)) (node (lf 3424599) (lf 9002893911361545863218) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 837761900606865448) (lf 936856480538820676) (lf 10000375941)) (node (lf 1089973376620322978) (lf 927833887852838952) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728595) (lf 1098969576328912934) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 909804097791148044) (lf 2105589) (lf 2105589))) (node (node (lf 5570207763) (lf 123158389325900) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 8265042170506912530496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961290) (lf 108858899685446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8657969249) (lf 9002920916466635718676) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 900825483422728208) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926681115943859833552900) (lf 1080987063388209228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942032) (lf 97859890610184) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 120952453791780) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1004413776973873164) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 120952453791752) (lf 16040943819) (lf 16040943819)) (node (lf 3408225) (lf 9002857885863061717048) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205138888510980100) (lf 900827139535339566) (lf 936857580050448454) (lf 9740205138888510980100)) (node (lf 7852236857) (lf 7379562416274619760686) (lf 7852236857) (lf 7852236857)) (node (lf 51133264076883) (lf 105015306551346) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 747678904554389524) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 131954482479188) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575931) (lf 8043744292016778559552) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 990906280049344592) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 936839987327189028) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 113254932774928) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925351) (lf 828755793682972680) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 891803991590617126) (lf 3211591) (lf 3211591))) (node (node (lf 3825541129) (lf 1008892084881096732) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967755) (lf 846758100181942292) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 909804095509135372) (lf 16175194347) (lf 16175194347)) (node (lf 3309941) (lf 936849884811231288) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155655) (lf 105564055535632) (lf 891816086218522684) (lf 155655)) (node (lf 1540236) (lf 7379517376979811090472) (lf 1540236) (lf 1540236)) (node (lf 44535523123217) (lf 122608163455012) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 7748461250260765179916) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 963877535123947578) (lf 1098992666073038928) (lf 15944059559947)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 990895278490615868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153060609606779068) (lf 6936804515414115024916) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1269787) (lf 1080949679992307728) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 981894675970031688) (lf 516155) (lf 516155)) (node (lf 68725718556701) (lf 120953527591004) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359007) (lf 1098979471933243428) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 1008926169741606928) (lf 4362346525) (lf 4362346525)) (node (lf 14027399365) (lf 107764957872136) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1098979471933243400) (lf 1958119) (lf 1958119)) (node (lf 3260753) (lf 7231970451485188653106) (lf 3260753) (lf 3260753)))) (node (node (node (lf 7158066364012550996100) (lf 878297595318222876) (lf 7453376426261984362564) (lf 7158066364012550996100)) (node (lf 7583686673) (lf 900812289551695912) (lf 7583686673) (lf 7583686673)) (node (lf 101553901283135817486237712) (lf 12818677796) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023667) (lf 882782498684698636) (lf 2023667) (lf 2023667))) (node (node (lf 11745222791) (lf 109964249694280) (lf 11745222791) (lf 11745222791)) (node (lf 12416639145) (lf 963872580610654266) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 107759388057668) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 7674728321559367811092) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 95662612267024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 1080977167783411788) (lf 614467) (lf 614467)) (node (lf 778327) (lf 76973061799944) (lf 778327) (lf 778327)) (node (lf 3326251) (lf 1098987168514752548) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 8855220867485170778140) (lf 1466531) (lf 1466531)) (node (lf 44535388921925) (lf 76972189581324) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876169) (lf 108857557303304) (lf 1876169) (lf 1876169)) (node (lf 3293529) (lf 909824988512075826) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1105927) (lf 107213658619944) (lf 945863679793578052) (lf 1105927)) (node (lf 4094107699) (lf 1008898681950863400) (lf 4094107699) (lf 4094107699)) (node (lf 102158438002440724053245970) (lf 936842187357421610) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615723) (lf 8117504218126684389388) (lf 8389615723) (lf 8389615723))) (node (node (lf 12013707411) (lf 113262784577614) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393267) (lf 105558754033728) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 945866978798223434) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050865) (lf 9002947938064399990804) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719763613) (lf 963875879145439248) (lf 121508719763613) (lf 121508719763613)) (node (lf 125357547602052) (lf 1080977167783460942) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564843680) (lf 108856349065224) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 134148204101668) (lf 3408193) (lf 3408193))) (node (node (lf 8486322021408760414342) (lf 85767544733724) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468997) (lf 990896930777956364) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 6567707499954620760076) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 7748515317645549535288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152083120300036) (lf 107214061338670) (lf 990900775847395398) (lf 9740205152083120300036)) (node (lf 4093943829) (lf 8855301942174068244526) (lf 4093943829) (lf 4093943829)) (node (lf 51132995625029) (lf 882806688410271800) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329235005) (lf 882786895388770324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237127) (lf 1008923977362178134) (lf 1237127) (lf 1237127)) (node (lf 8389107771) (lf 9298140903429819285568) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057755) (lf 122609506025552) (lf 68725987057755) (lf 68725987057755)) (node (lf 3211529) (lf 828760191729549348) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 123151745384464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 9298167939321234718810) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 846774590507466760) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1098969576329019430) (lf 3342663) (lf 3342663))) (node (node (lf 10994736881380318601250) (lf 8265123215508996046876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967695) (lf 909808494965243924) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943823) (lf 76973061996556) (lf 16040943823) (lf 16040943823)) (node (lf 3219847) (lf 9002956965054864048184) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 13086851088) (lf 8117477222917199183932) (lf 1138821)) (node (lf 131403384971431) (lf 837761894768394280) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 122608834625572) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 9002839847275296391180) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474236461066) (lf 927848738507571264) (lf 990907372917162066) (lf 9887797112474236461066)) (node (lf 7010591510958326464662) (lf 8855337975369133785142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 891820491177246788) (lf 1761367) (lf 1761367)) (node (lf 1056887) (lf 828743701202665492) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 864783491727163408) (lf 10537361555) (lf 10537361555)) (node (lf 1564859) (lf 8043744296414825070664) (lf 1564859) (lf 1564859)) (node (lf 123709890977949) (lf 1099000919389798492) (lf 123709890977949) (lf 123709890977949)) (node (lf 3522847) (lf 990895278289027108) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 1135030259721961488) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 114355585286152) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 936852081955274760) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 9002857882564526833714) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 891820485607211076) (lf 2483101701)) (node (lf 7583834129) (lf 8855337967672552390696) (lf 7583834129) (lf 7583834129)) (node (lf 132506252353743) (lf 134155384815652) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880279) (lf 7453376395475658784780) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973581) (lf 1008916280780783688) (lf 1140973581) (lf 1140973581)) (node (lf 1581241) (lf 8265123232001670463546) (lf 1581241) (lf 1581241)) (node (lf 12691792317210438565960) (lf 1099000917779185732) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023663) (lf 882786898073387028) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 1080959575597105168) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 123151745450060) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 801722100888010760) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 111057922768932) (lf 3359031) (lf 3359031))) (node (node (lf 88858040197222780681601030) (lf 9297996768450533867548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 860290892316508172) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974441) (lf 111057922768904) (lf 1974441) (lf 1974441)) (node (lf 3473755) (lf 9002956961756329164850) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 1008913530189774888) (lf 990899676335767620) (lf 11208351879)) (node (lf 4094058533) (lf 8855401018067335692328) (lf 4094058533) (lf 4094058533)) (node (lf 120410953375891) (lf 93465736896554) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 945832894810177548) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 1080969471202000960) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733373595) (lf 1004423676739420234) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105569) (lf 9002956945263654748180) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730829) (lf 109956263641104) (lf 121508719730829) (lf 121508719730829)) (node (lf 98530627489893313900199942) (lf 8855419053356566134862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 7248052232) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 828753596807315494) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174565) (lf 1134992876326453276) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 76973062479884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148749317144652) (lf 7453151215494289850380) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244397) (lf 9002893914660080746552) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033517067) (lf 1080959579020197934) (lf 936859779073704010) (lf 5033517067)) (node (lf 11363716799950966112276) (lf 927837185985052718) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 46734814781461) (lf 122607895248952) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852565098911132447113276) (lf 81371108507668) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642899) (lf 1008926174237950042) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 927851479636213832) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398294557) (lf 990907373118521426) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195149) (lf 936846584397053988) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 963883575726948368) (lf 1564833) (lf 1564833)) (node (lf 48933166964805) (lf 105012755791880) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 945853783786012680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260747) (lf 7674692304856976687146) (lf 3260747) (lf 3260747))) (node (node (lf 11745452171) (lf 6715398561528040243240) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297862) (lf 105013293285396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 7674611223571009454092) (lf 16040714415) (lf 16040714415)) (node (lf 3539325) (lf 990893080339775544) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138823) (lf 13086916624) (lf 945859283089244220) (lf 1138823)) (node (lf 1071961176664260750) (lf 864783492532666408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 115455096930340) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 7748479264659274694668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 1008911880586788928) (lf 1098993765584830546) (lf 10537246853)) (node (lf 9076653868811560468630) (lf 864793388674187322) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 1004413780731969604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007711) (lf 7453331363877431509012) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 92364614205456) (lf 12550627475) (lf 12550627475)) (node (lf 4362575929) (lf 8265123239698251857992) (lf 4362575929) (lf 4362575929)) (node (lf 123160135155868) (lf 76968229961736) (lf 123160135155868) (lf 123160135155868)) (node (lf 3260709) (lf 936856480001851428) (lf 3260709) (lf 3260709))) (node (node (lf 1581217) (lf 7084306414808068325404) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 122610311200776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (node (lf 3342675) (lf 7748515314347014651954) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 909834882774548548) (lf 4630618117)) (node (lf 3959873587) (lf 981877083783921704) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773448) (lf 909818390569893926) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577650871) (lf 7674755338759085572108) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 13086916684) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 7600959383852160712768) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549291054346960968) (lf 108858027212870) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445859000902036996286) (lf 9002902902068126203924) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914386186381) (lf 864793387331960848) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115943860034904130) (lf 1135024762163740748) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106390194929471084095537184) (lf 81369766199304) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3277113) (lf 114356457701412) (lf 3277113) (lf 3277113))) (node (node (lf 96218610196615) (lf 900805692481929244) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688525) (lf 882782499154460684) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255283307) (lf 1098992666072973320) (lf 8255283307) (lf 8255283307)) (node (lf 3244381) (lf 9003001997752602951730) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13356032135) (lf 819750800632234030) (lf 9003002007648207601732) (lf 13356032135)) (node (lf 7852154917) (lf 8855446054063609479208) (lf 7852154917) (lf 7852154917)) (node (lf 981902380672499858) (lf 882803389875388466) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 1098955282677694476) (lf 16846315739) (lf 16846315739))) (node (node (lf 5704491029) (lf 117660831105108) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 981890277923520576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 1098989372571549770) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 9003001981259928535060) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 981894675969933328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118211393167559) (lf 1008923970718318676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 936839987327189000) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 9002857875967457067046) (lf 3260741) (lf 3260741))) (node (node (lf 31338833174537) (lf 8855364982673246896156) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 105013292859412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 9002677717688710758412) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 909828285704781880) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624254603) (lf 107214598144054) (lf 945866979670638666) (lf 13624254603)) (node (lf 30239992635415) (lf 1080959575597416494) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 882810542942093372) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105067049149) (lf 6936777493816350752788) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416376981) (lf 1135026965952036954) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 1008916274136842312) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767885) (lf 1098993765584724050) (lf 53332555767885) (lf 53332555767885)) (node (lf 3375377) (lf 97863783039012) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 1135020364117164048) (lf 1564827) (lf 1564827)) (node (lf 48933166964745) (lf 6375637000) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 846777889042399240) (lf 7315693605) (lf 7315693605)) (node (lf 3359055) (lf 7674755355251759988778) (lf 3359055) (lf 3359055))) (node (node (lf 102816082649227) (lf 783718699239850024) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 81371108990996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242064) (lf 7674647252368028483596) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 89620666875920) (lf 7674728343549600366652) (lf 89620666875920) (lf 89620666875920)))))) (node (node (node (node (node (lf 90117) (lf 107214061027344) (lf 9002893916859104002108) (lf 90117)) (node (lf 1392780) (lf 8855220874082240544808) (lf 1392780) (lf 1392780)) (node (lf 44535523155985) (lf 122606686879780) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679251) (lf 7231952416195958210572) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 900827140340645946) (lf 1098989367538319434) (lf 13624500363)) (node (lf 101717107957911) (lf 864791189114060854) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 1004417078730031164) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606975708) (lf 801722103438393364) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12349259924) (lf 864776894657298448) (lf 12349259924) (lf 12349259924)) (node (lf 16980091037) (lf 8265069196502723313736) (lf 16980091037) (lf 16980091037)) (node (lf 68725987057693) (lf 134148203995224) (lf 68725987057693) (lf 68725987057693)) (node (lf 3473693) (lf 936849882931986468) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 138546787287056) (lf 1564815) (lf 1564815)) (node (lf 114912455614661) (lf 97862910623752) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876165) (lf 101160975794184) (lf 1876165) (lf 1876165)) (node (lf 3178833) (lf 828760193877082162) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 131954482479120) (lf 990895279363031100) (lf 1335435)) (node (lf 7583686697) (lf 8265006128515753967656) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192721) (lf 120959097602084) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549861) (lf 7453367388276404027404) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 109962102145096) (lf 5301985295) (lf 5301985295)) (node (lf 1405158271937331240) (lf 7896107285733515526202) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1108007568553951382) (lf 990899676537126980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105583) (lf 846758101054357524) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 1134999473395925008) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231119008) (lf 963883575726948428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826911) (lf 909804095508938760) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 909835981346619428) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 8855193845887406506012) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 860268902083624972) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15503794345) (lf 107759387836424) (lf 15503794345) (lf 15503794345)) (node (lf 3178841) (lf 891810588660383794) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 864783498371137576) (lf 8117504248913009967172) (lf 13221601413)) (node (lf 1089971177395601554) (lf 8265069178910537269288) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007225) (lf 9002920912068589207564) (lf 2007225) (lf 2007225))) (node (node (lf 5570453523) (lf 131952334995532) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 8855337980866691924032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104575551798932480008470554) (lf 1098987168514957382) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969217) (lf 936830092259754004) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 105558217064464) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357748953282) (lf 1135030259721961548) (lf 125357748953282) (lf 125357748953282)) (node (lf 1013431976714698912) (lf 101158828146696) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522875) (lf 134148203937828) (lf 3522875) (lf 3522875))) (node (node (lf 6715398561535624495238) (lf 8265042150715703230492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 936825694683004940) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943787) (lf 7248478216) (lf 16040943787) (lf 16040943787)) (node (lf 3440993) (lf 7305793459875714990136) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605864921497911300) (lf 95668450983982) (lf 8117504250012521594950) (lf 79791760605864921497911300)) (node (lf 3825508373) (lf 864786791067549742) (lf 3825508373) (lf 3825508373)) (node (lf 48933972369477) (lf 97862910935090) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 801722100888141844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 138551552344148) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 8265105220901695832128) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 990906273606893648) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 91265370996772) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 5637767184) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 8855446079352376918102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990887) (lf 936842186350477320) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 936839989206581286) (lf 3227975) (lf 3227975))) (node (node (lf 12416524455) (lf 1134992876326518812) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 882810540257738772) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 936825693676011532) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 9002947957855609290808) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 107215269134352) (lf 7674755365147364638780) (lf 155659)) (node (lf 1433647) (lf 819747496795750440) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 107764957872164) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 828739303156154380) (lf 16443662547) (lf 16443662547))) (node (node (lf 42332338626571) (lf 900827140743299136) (lf 990906274479308880) (lf 42332338626571)) (node (lf 100617327796375) (lf 900819986133090358) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 103361341546556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1139548161054572732) (lf 7231952420594004721684) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 783718697226534928) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1008916274136907848) (lf 516151) (lf 516151)) (node (lf 68725718491165) (lf 122610311331932) (lf 68725718491165) (lf 68725718491165)) (node (lf 3408159) (lf 882808885621522468) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 1080983764853276688) (lf 6509830173) (lf 6509830173)) (node (lf 114362699792580) (lf 107758515421192) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023655) (lf 882808885621522440) (lf 2023655) (lf 2023655)) (node (lf 3293521) (lf 7674692309255023198258) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1089541) (lf 878307490923020316) (lf 7674737355146901635140) (lf 1089541)) (node (lf 4362412049) (lf 900812290088566824) (lf 4362412049) (lf 4362412049)) (node (lf 101553901350691461298487312) (lf 7248535588) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023655) (lf 8117450174931155845132) (lf 2023655) (lf 2023655))) (node (node (lf 13892706439) (lf 963880284506996808) (lf 13892706439) (lf 13892706439)) (node (lf 12416639145) (lf 1008908577555447866) (lf 12416639145) (lf 12416639145)) (node (lf 48934106603593) (lf 122608700719172) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056431) (lf 7748515297854340235284) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 927837185984806928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1135020364117164108) (lf 680003) (lf 680003)) (node (lf 778319) (lf 1098955282677071880) (lf 778319) (lf 778319)) (node (lf 3211569) (lf 936859778536783908) (lf 3211569) (lf 3211569))) (node (node (lf 10773348921001831055364) (lf 7379535384781250838556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140427) (lf 747674510333100044) (lf 51132727140427) (lf 51132727140427)) (node (lf 1876137) (lf 108858899480584) (lf 1876137) (lf 1876137)) (node (lf 3342681) (lf 9002920932959310135346) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617319431) (lf 107213658685480) (lf 8117513256112264724548) (lf 2617319431)) (node (lf 3825623077) (lf 1080956277062533160) (lf 3825623077) (lf 3825623077)) (node (lf 102158438020455122562727954) (lf 990896932791222314) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 936825695555420172) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 963883583041880142) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393259) (lf 963875879145537600) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 111057050468426) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050849) (lf 945837291514511380) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 1008911876090232848) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 114354578292744) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 6936777503711955402790) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707295297670) (lf 963856087936237596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458639373) (lf 990868890211549196) (lf 51132458639373) (lf 51132458639373)) (node (lf 1126030764498567338) (lf 6789068428839538032652) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539297) (lf 882806687940509752) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 963877534318641198) (lf 108858899628102) (lf 1138699)) (node (lf 7852236837) (lf 9298023799943902789678) (lf 7852236837) (lf 7852236837)) (node (lf 64327672045651) (lf 909828286174543928) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792889672658419804) (lf 891794094777729044) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1499287) (lf 1080981569252753494) (lf 1499287) (lf 1499287)) (node (lf 68723570860061) (lf 8855446067257749012544) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555816989) (lf 1098992666073096272) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293449) (lf 846774590507466788) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 131948912148496) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 105013293342740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 882803388063301640) (lf 1925315) (lf 1925315)) (node (lf 3162443) (lf 7231925411090868355114) (lf 3162443) (lf 3162443))) (node (node (lf 10994736874783047434250) (lf 9298140883638609985564) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 936830092729516052) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1098955282677268492) (lf 16040943791) (lf 16040943791)) (node (lf 3391869) (lf 990893079266000952) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 113260637044752) (lf 909830486070214716) (lf 1204357)) (node (lf 131403384971407) (lf 837761895305265192) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 111063492804644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315731) (lf 7231970430594467725324) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 107215269298240) (lf 115455969394770) (lf 9887797112474035109892)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 891820484734795844) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056879) (lf 9002839851673342902292) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 900812289282998288) (lf 10537361547) (lf 10537361547)) (node (lf 1564855) (lf 8265105225299742343240) (lf 1564855) (lf 1564855)) (node (lf 139103053766813) (lf 134153237332076) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178789) (lf 1098981670956531748) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 1135039055815114768) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 115455096930312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 103359999082504) (lf 16040911015) (lf 16040911015)) (node (lf 3227987) (lf 7305793456577180106802) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630585349) (lf 107212853379100) (lf 9002902928456405270596) (lf 4630585349)) (node (lf 1369155862459121680) (lf 927833887450169384) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 132506252353737) (lf 860285396503117862) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880247) (lf 7748524300655548481548) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957193) (lf 1080973874818842696) (lf 1140957193) (lf 1140957193)) (node (lf 1515689) (lf 9298140900131284402234) (lf 1515689) (lf 1515689)) (node (lf 1549291054346977364) (lf 909835982755938374) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023615) (lf 9002893894868871446548) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1135002771930857488) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 138546787287116) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 846758097832804360) (lf 1827023) (lf 1827023)) (node (lf 3408183) (lf 945870276460675108) (lf 3408183) (lf 3408183))) (node (node (lf 88859811084653856798556166) (lf 7379562406379015110684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 846753702135431180) (lf 59928551710789) (lf 59928551710789)) (node (lf 1646761) (lf 114355115524104) (lf 1646761) (lf 1646761)) (node (lf 3490139) (lf 990889780731117618) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 1080956280485314600) (lf 107759388000324) (lf 13355835527)) (node (lf 4094058517) (lf 8265123222106065813544) (lf 4094058517) (lf 4094058517)) (node (lf 133605092909203) (lf 1098983323848310826) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599019) (lf 9002956940865608237068) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 1080977171206242382) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 1135012667535753280) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407855819) (lf 111063493083210) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105537) (lf 990873288056700948) (lf 2105537) (lf 2105537))) (node (node (lf 6936696433977169445004) (lf 927851479636181008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 9298140911126400680014) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 134148203511816) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 7305757421183091310630) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 7896134290838605381660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 122604942622732) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 7674512144379207122956) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260781) (lf 891813887195267128) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9597722763) (lf 1080971124630487086) (lf 8117504252211544850506) (lf 9597722763)) (node (lf 11363716799950965997588) (lf 1008901980485681198) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 64327135158293) (lf 990893079467360312) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792886373586534460) (lf 1098959680723779604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12282159239) (lf 1008926176385433690) (lf 12282159239) (lf 12282159239)) (node (lf 8389107741) (lf 109956800544840) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605901) (lf 1004423677276291154) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 945853783786012708) (lf 3244301) (lf 3244301))) (node (node (lf 1826977) (lf 981897974504865808) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 76972189384712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 97862440861704) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 7674728333653995716650) (lf 3342667) (lf 3342667))) (node (node (lf 15772016811) (lf 6862972514117985091624) (lf 15772016811) (lf 15772016811)) (node (lf 8191291231262545068174) (lf 81370236518420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 6789203536828359393292) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3383707) (lf 1098979471933669432) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 117660831105040) (lf 9002956967253887303740) (lf 1204359)) (node (lf 1071961176664227982) (lf 7600923341861002149928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 122609640030244) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 846753701665669132) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 1008913531800387648) (lf 120953527566424) (lf 85771370446980)) (node (lf 1515577) (lf 7896071256936496496698) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 936856487451033668) (lf 135804116164807) (lf 135804116164807)) (node (lf 909407) (lf 7674692292762348781588) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 963862685005709328) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 8855419050058031251528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 801717702841434120) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3309861) (lf 945863679390810148) (lf 3309861) (lf 3309861))) (node (node (lf 1843361) (lf 756690504405811228) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 7248535560) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974503) (lf 909834881834975240) (lf 1974503) (lf 1974503)) (node (lf 3391829) (lf 882803389405626418) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 1080971123422527516) (lf 8117477227315245695044) (lf 2483200005)) (node (lf 133603213631667) (lf 1008898681950797864) (lf 133603213631667) (lf 133603213631667)) (node (lf 131956429430990) (lf 990883183862710310) (lf 131956429430990) (lf 131956429430990)) (node (lf 2023669) (lf 7748542315054057996300) (lf 2023669) (lf 2023669))) (node (node (lf 82209907356971112272592904) (lf 117660831105100) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 67623924949035) (lf 900825484228100160) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 122608834773062) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 7674755343157132083220) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 900822184887795728) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 1008926169741606988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106390194929471084095471648) (lf 81371108376584) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359035) (lf 1098992666072973348) (lf 3359035) (lf 3359035))) (node (node (lf 127005338443943) (lf 7600959364060951412764) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710733) (lf 1004410478438940684) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 115454627168264) (lf 7315742795) (lf 7315742795)) (node (lf 3277149) (lf 1098976173398786098) (lf 3277149) (lf 3277149)))) (node (node (node (lf 891803995751956615) (lf 837765199141748782) (lf 1098986069003436100) (lf 891803995751956615)) (node (lf 7852154901) (lf 9298167911833444024360) (lf 7852154901) (lf 7852154901)) (node (lf 1089988771729391762) (lf 1004410480989077554) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 990868891083964428) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981046450943836164) (lf 119859854393428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 1008911876090396736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 1098989367538212938) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 1098959680724369428) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 1008916274136809488) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 1008926169741606996) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 91265370996744) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 7674728331454972461094) (lf 3293509) (lf 3293509))) (node (node (lf 3825541157) (lf 9298086840443081441308) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465358) (lf 122605478903828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 801717702841630732) (lf 7584211023) (lf 7584211023)) (node (lf 3457393) (lf 909828287046959160) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11476787339) (lf 107214598209590) (lf 9002956974950468698186) (lf 11476787339)) (node (lf 65424633258023) (lf 8265105211006091182126) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 882808887433527356) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304224719069) (lf 7231925398996240449556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416458901) (lf 1080987066810892384) (lf 12416458901) (lf 12416458901)) (node (lf 16980091067) (lf 1080973869248512072) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 1099000918718709842) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457297) (lf 1098976173398310948) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 117653516222480) (lf 1826971) (lf 1826971)) (node (lf 48933703852101) (lf 14965571592) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564549) (lf 882806686598234120) (lf 7852564549) (lf 7852564549)) (node (lf 3408207) (lf 936842188229836842) (lf 3408207) (lf 3408207))) (node (node (lf 8633913991695749628042) (lf 7600842277067709333544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1098983322371915796) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 801717705391882252) (lf 16175194321) (lf 16175194321)) (node (lf 107212852920336) (lf 7748515319844572790844) (lf 107212852920336) (lf 107212852920336)))))) (node (node (node (node (node (lf 155653) (lf 100066497314832) (lf 7453376421863937851452) (lf 155653)) (node (lf 12617859212) (lf 9297942731852075089960) (lf 12617859212) (lf 12617859212)) (node (lf 53331750412361) (lf 105015306240036) (lf 53331750412361) (lf 53331750412361)) (node (lf 7718199347) (lf 7453313345080875483148) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 107214866579514) (lf 990906273405534288) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 864791189650931766) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045589) (lf 1004418178241675324) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153060609606975676) (lf 801722104780570644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12349341846) (lf 900805692213133328) (lf 12349341846) (lf 12349341846)) (node (lf 1135012671898730652) (lf 8855365006862502707272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718556749) (lf 134155384815704) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490077) (lf 101160975794212) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 981902372551442448) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 103360468844552) (lf 13490512069) (lf 13490512069)) (node (lf 16443547845) (lf 990893079265738760) (lf 16443547845) (lf 16443547845)) (node (lf 3211601) (lf 828760195219259442) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 138549404860432) (lf 9003002003250161090620) (lf 1597579)) (node (lf 4362461201) (lf 8855301938875533361192) (lf 4362461201) (lf 4362461201)) (node (lf 101553901350691461298487368) (lf 120952655151140) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 138554908754148) (lf 7674728317161321299980) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 109964249628744) (lf 11745222795) (lf 11745222795)) (node (lf 12953526455) (lf 8855337977568157040698) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 1004423676336767044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105567) (lf 9002857866071852417044) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 864786790262095888) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 981897974504865868) (lf 565315) (lf 565315)) (node (lf 794719) (lf 936825693675814920) (lf 794719) (lf 794719)) (node (lf 3195179) (lf 936857579513495588) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 9297915703657241051164) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 666609717040283660) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974501) (lf 1098986069003108360) (lf 1974501) (lf 1974501)) (node (lf 3211609) (lf 9002902918560800620594) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13221666949) (lf 878307491728326696) (lf 936856481880997956) (lf 13221666949)) (node (lf 1089973376418857106) (lf 8855364989270316662824) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438020456222141603906) (lf 882798991828877354) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105529) (lf 7748569336651822268428) (lf 2105529) (lf 2105529))) (node (node (lf 10134659219) (lf 131954482479180) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 9298059838636526469184) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 936859779543466058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657838145) (lf 8117504222524730900500) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914654638221) (lf 927847081589604368) (lf 103914654638221) (lf 103914654638221)) (node (lf 109964384813188) (lf 963883575726997582) (lf 109964384813188) (lf 109964384813188)) (node (lf 1153045214564941984) (lf 103358119837704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 120953527566372) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707362447522) (lf 8855337961075482624028) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140365) (lf 105012756414476) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250187) (lf 134148203937800) (lf 16846250187) (lf 16846250187)) (node (lf 3473761) (lf 7453367412465659838520) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9740205152082650513412) (lf 107214061273134) (lf 936857581392625734) (lf 9740205152082650513412)) (node (lf 7852204069) (lf 864786791604420654) (lf 7852204069) (lf 7852204069)) (node (lf 64327403610195) (lf 1004423675128807474) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 828743699055018004) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 981902379597906006) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311931) (lf 9298122889031309770816) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555817045) (lf 1004423677142073424) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293443) (lf 990883183660941348) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 117653516156944) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 9298167937122211463254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892547) (lf 93464394285064) (lf 1892547) (lf 1892547)) (node (lf 3260743) (lf 8117513239619590307878) (lf 3260743) (lf 3260743))) (node (node (lf 12349415590) (lf 8043744272225569259548) (lf 12349415590) (lf 12349415590)) (node (lf 131405666967751) (lf 882786897200971796) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 76971719819276) (lf 16175194319) (lf 16175194319)) (node (lf 3449251) (lf 945857082723811384) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595920) (lf 7748542341442337062972) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 8855256902879259574312) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412305) (lf 107758515421220) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 8117396131735627300876) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 105564055633984) (lf 9003002014245277368400) (lf 42333143965709)) (node (lf 135801968418983) (lf 900819986669961270) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 1098983325056270396) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153060609204125884) (lf 7674674278363839266836) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 819747494782369808) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 1080973869248577608) (lf 516143) (lf 516143)) (node (lf 105181121531399715726983244) (lf 1098999268176199772) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3440927) (lf 936852081955274788) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 1135026961187029008) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 108858027065352) (lf 1663051) (lf 1663051)) (node (lf 1892551) (lf 891816085010481160) (lf 1892551) (lf 1892551)) (node (lf 3342673) (lf 846774592386596914) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 900827138327379996) (lf 891820484265033796) (lf 872488965)) (node (lf 7583834153) (lf 7896107275837910876200) (lf 7583834153) (lf 7583834153)) (node (lf 123709085573321) (lf 134153237332004) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023639) (lf 882782500026875916) (lf 2023639) (lf 2023639))) (node (node (lf 13892968591) (lf 981894683016511560) (lf 13892968591) (lf 13892968591)) (node (lf 1515703) (lf 1135009369000869946) (lf 1515703) (lf 1515703)) (node (lf 53332287348809) (lf 1098986074036666436) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056415) (lf 882786896731209748) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 95663149137936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 117653516222540) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 81366276538376) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 945866977925742628) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 837755297698627612) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 860285394758287372) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369576617) (lf 936859778536783880) (lf 15369576617) (lf 15369576617)) (node (lf 3359067) (lf 936846584934170674) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 963877533915988008) (lf 945863681135755332) (lf 4764803079)) (node (lf 3825623061) (lf 1134999473396285480) (lf 3825623061) (lf 3825623061)) (node (lf 102158438020456222074355730) (lf 1004423674591936554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 9002947933666353479692) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 981897981551394894) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 981890277923455040) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 990902981514461258) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050817) (lf 8117513229723985657876) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 1080969471201902608) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834058006599) (lf 8265105228598277226574) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 5905874952) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 7231925408891845099558) (lf 3506497) (lf 3506497))) (node (node (lf 1384489) (lf 981870486714155036) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 1004423672578670604) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 6936642381429482881036) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178861) (lf 8117450199120411656248) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2885787659) (lf 981880387217866798) (lf 1098987168514900038) (lf 2885787659)) (node (lf 7852236821) (lf 900815588086579246) (lf 7852236821) (lf 7852236821)) (node (lf 51132995624981) (lf 105015709204536) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658288700) (lf 936830091722522644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1761431) (lf 1080981571400237142) (lf 1761431) (lf 1761431)) (node (lf 4362575901) (lf 9298167925027583557696) (lf 4362575901) (lf 4362575901)) (node (lf 51133398294605) (lf 115461539430482) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326217) (lf 882803388063301668) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 138546787221520) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 105015306608690) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 891810587452260360) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 9002812842170206535722) (lf 3195211) (lf 3195211))) (node (node (lf 10994736881380117200906) (lf 8855446047466539712540) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 945860935041040404) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 7231871351402665394188) (lf 16040911055) (lf 16040911055)) (node (lf 3416479) (lf 101162318233656) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 113262784528400) (lf 9002947960054632546364) (lf 1335429)) (node (lf 855780147877691534) (lf 8855274917277769089064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 114355585286180) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 7305757406889440149516) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461060) (lf 963877535526600768) (lf 1098993765584666706) (lf 9887797112474236461060)) (node (lf 9076653869361651925142) (lf 7379562422871689527354) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587159) (lf 909834889686761540) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056863) (lf 7231970434992514236436) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 92364077334544) (lf 12550643867) (lf 12550643867)) (node (lf 1564847) (lf 8855401035659521736776) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 134148204101727) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195173) (lf 891820483057057828) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 6420223628153316507676) (lf 12953329821) (lf 12953329821)) (node (lf 99740291179273090748661770) (lf 6376062984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 103361341259784) (lf 16577781959) (lf 16577781959)) (node (lf 3277139) (lf 7453367409167124955186) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 7674755369545411149892) (lf 1409392645)) (node (lf 1369155863667081232) (lf 92364614500392) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 1080987069898670280) (lf 860288695038050342) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781975) (lf 891789697939456012) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361882121) (lf 1135017070347386952) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 1549287205854937160) (lf 936857580520210502) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1958111) (lf 7453376399873705295892) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 900819985864507408) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 981902372551442508) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 882786895388639240) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 114355115524132) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 864776895462899740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1004406080392364044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080990369708572840) (lf 990906273405468680) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3539291) (lf 97863783350322) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 1080971124227833896) (lf 1098986069003272260) (lf 11208417415)) (node (lf 7852236851) (lf 8855419032465845207080) (lf 7852236851) (lf 7852236851)) (node (lf 133605361344659) (lf 846774592856358962) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599003) (lf 990868890010189836) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 1080977173353726030) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 8265069192104676802624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 111057922941002) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248952545) (lf 81371108933652) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117288054694580748428) (lf 109956800512016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821732469624815622) (lf 8855446074954330406990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942115) (lf 828753594659684360) (lf 942115) (lf 942115)) (node (lf 3195205) (lf 7674692302657953431590) (lf 3195205) (lf 3195205))) (node (node (lf 3825541159) (lf 8043708243428550230044) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590604) (lf 666609716570521612) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309933) (lf 891813888537444408) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10403029131) (lf 1135002774548742190) (lf 936859780415881290) (lf 10403029131)) (node (lf 1499191) (lf 1080959575597350958) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 101162318291000) (lf 51133264076869) (lf 51133264076869)) (node (lf 139105067245789) (lf 7231871355800711905300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1080983768276009050) (lf 14429642887) (lf 14429642887)) (node (lf 12953559227) (lf 963880277192048712) (lf 12953559227) (lf 12953559227)) (node (lf 51133398229021) (lf 115455969452114) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293453) (lf 97862440861732) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 1008919572671741968) (lf 1269911) (lf 1269911)) (node (lf 48933703852103) (lf 81370235961352) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 97863783038984) (lf 7852630117) (lf 7852630117)) (node (lf 3375437) (lf 7674737340853250474026) (lf 3375437) (lf 3375437))) (node (node (lf 12550758539) (lf 7084333443002902364200) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 990873288258060308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 7231925394598193938444) (lf 1974385) (lf 1974385)) (node (lf 3408255) (lf 7305793462074738245692) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 119859854393360) (lf 990895278289256508) (lf 1335431)) (node (lf 8781505959233624260750) (lf 864783493069537320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 12818513956) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566549) (lf 846753703007846412) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1098999263142838360) (lf 1171471)) (node (lf 4362543159) (lf 8265006138411358617658) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 936856481008582724) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 7748479269057321205780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 981877083783626768) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 8855446071655795523656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232520860) (lf 828739301008310280) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326245) (lf 107758045659172) (lf 3326245) (lf 3326245))) (node (node (lf 15101075617) (lf 756690504942682140) (lf 15101075617) (lf 15101075617)) (node (lf 129207314768011) (lf 134153237331976) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175128745) (lf 936856480001851400) (lf 16175128745) (lf 16175128745)) (node (lf 3424597) (lf 8117450195821876772914) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 1135014318951071772) (lf 909834884116725828) (lf 4630683653)) (node (lf 133603213598867) (lf 1080956277062467624) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080987069898670280) (lf 1004423674323501094) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577896633) (lf 909804096448970764) (lf 16577896633) (lf 16577896633))) (node (node (lf 1204243) (lf 119859854393420) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 7896107289032050409536) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626206978123) (lf 990900776048754758) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067553) (lf 7748542319452104507412) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 102259682131984) (lf 121508719730843) (lf 121508719730843)) (node (lf 97926681079912863791333380) (lf 1080983764853276748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 1098959680723648520) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391803) (lf 115454627168292) (lf 3391803) (lf 3391803))) (node (node (lf 100616656707719) (lf 900805693018800156) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140421) (lf 891789696731439116) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 990907372917112840) (lf 7315742763) (lf 7315742763)) (node (lf 3318163) (lf 7231970454783723536440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 864786796906020910) (lf 909835982286176326) (lf 40134926016521)) (node (lf 4094107685) (lf 9298239969427482083368) (lf 4094107685) (lf 4094107685)) (node (lf 1089990970752647314) (lf 909832140035276850) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 9003001976861882023948) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312403) (lf 123156241842260) (lf 10537312403) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1080969471202066496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 945870277333106768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 828753594659684388) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 1080973869248479248) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 1080987063388209236) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 990883183660941320) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 7748515307749944885286) (lf 3342661) (lf 3342661))) (node (node (lf 2751766537) (lf 963856087936303132) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929432590) (lf 860278798225293332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 828739301008506892) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 936849883469054008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624270987) (lf 963877534855512118) (lf 990902974870650954) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 8855446057362144362542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1004410481660166204) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224719037) (lf 7305712375291212873748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101165808402580) (lf 1080987068958376032) (lf 101165808402580) (lf 101165808402580)) (node (lf 139100906021021) (lf 927851480038883400) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555767837) (lf 120952655151192) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326229) (lf 846777889042399268) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 119852807913488) (lf 1237135) (lf 1237135)) (node (lf 44535120437257) (lf 122606686879752) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 891813885987192840) (lf 7852564517) (lf 7852564517)) (node (lf 3440975) (lf 6936804531906789441586) (lf 3440975) (lf 3440975))) (node (node (lf 12684976269) (lf 783718699776720936) (lf 12684976269) (lf 12684976269)) (node (lf 44535523156041) (lf 1098959680724262932) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952529) (lf 8117369110137863028748) (lf 17248952529) (lf 17248952529)) (node (lf 92369915805712) (lf 882808886963765308) (lf 92369915805712) (lf 92369915805712)))))) (node (node (node (node (node (lf 90119) (lf 102265520603152) (lf 7674737350748855124028) (lf 90119)) (node (lf 12617859212) (lf 7084369471799921393704) (lf 12617859212) (lf 12617859212)) (node (lf 62127843434569) (lf 105015977410596) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 7674674273965792755724) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 107214866645050) (lf 114356457766992) (lf 1155085)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 122608163684412) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445872513900345000124) (lf 9002812830075578630164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12349341844) (lf 1008892084880637968) (lf 12349341844) (lf 12349341844)) (node (lf 532543) (lf 963880277192114248) (lf 532543) (lf 532543)) (node (lf 51132995575837) (lf 120959097733212) (lf 51132995575837) (lf 51132995575837)) (node (lf 3522845) (lf 101162317971492) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 1008923970718318608) (lf 2214830097) (lf 2214830097)) (node (lf 14027399367) (lf 122608163454984) (lf 14027399367) (lf 14027399367)) (node (lf 6912794663) (lf 101162317971464) (lf 6912794663) (lf 6912794663)) (node (lf 3244369) (lf 9002839868166017318962) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 756694358065217564) (lf 1098981670956924988) (lf 1597587)) (node (lf 7583834159) (lf 9298023796645367906344) (lf 7583834159) (lf 7583834159)) (node (lf 101553310987325458780586000) (lf 122610311200804) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 7748515293456293724172) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 927851487487967304) (lf 13892706443) (lf 13892706443)) (node (lf 12953526455) (lf 9298059835337991585850) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 107764958199876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105535) (lf 7453367392674450538516) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 900815587817930768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 581699) (lf 1008919572671742028) (lf 581699) (lf 581699)) (node (lf 778331) (lf 76971719622664) (lf 778331) (lf 778331)) (node (lf 3309867) (lf 108857557303332) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 7084333436405832597532) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 105012755988492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175112393) (lf 936857579513495560) (lf 16175112393) (lf 16175112393)) (node (lf 3277145) (lf 909824987169898546) (lf 3277145) (lf 3277145)))) (node (node (node (lf 107762072780933) (lf 900827139132686376) (lf 9002947964452679057476) (lf 107762072780933)) (node (lf 8929061901273685835922) (lf 963862685006069800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102157552558725185994768402) (lf 909832139498405930) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753999134904) (lf 936825694213242892) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10403094675) (lf 138551552344140) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 927847081589702720) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 1004417079669555274) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105597) (lf 936830093601931284) (lf 2105597) (lf 2105597))) (node (node (lf 121506840682637) (lf 105558753935376) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 1008919572671791182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005126304) (lf 107756703219720) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375425) (lf 1098999263142838308) (lf 3375425) (lf 3375425))) (node (node (lf 8486285992611741450374) (lf 927827290380402716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 76972190007308) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 134148204101640) (lf 16846250155) (lf 16846250155)) (node (lf 3490145) (lf 7674728341350577111096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152083120300038) (lf 95668451049518) (lf 945864779305205830) (lf 9740205152083120300038)) (node (lf 7852204053) (lf 8265006131814288850990) (lf 7852204053) (lf 7852204053)) (node (lf 48933972369429) (lf 105015306715186) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727329366109) (lf 846758097832935444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237139) (lf 1008923975214694486) (lf 1237139) (lf 1237139)) (node (lf 4094124061) (lf 8265123235300205346880) (lf 4094124061) (lf 4094124061)) (node (lf 53332555817037) (lf 114356457824336) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326211) (lf 936842186350477348) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 119852807847952) (lf 778267) (lf 778267)) (node (lf 8486430125394151096454) (lf 8855446081551400173658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 828760191729549320) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 990883184735125542) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 891794096455729172) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 990868890009763852) (lf 16175194287) (lf 16175194287)) (node (lf 3187075) (lf 8117513249515194957880) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 10939367440) (lf 909830484728037436) (lf 1106053)) (node (lf 96218744414351) (lf 7084387486198430908456) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 122608700391460) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 828739304498331660) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797105876965343236) (lf 107215269232704) (lf 1098992666073202768) (lf 9887797105876965343236)) (node (lf 135801968320663) (lf 7896107283534492270646) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 1099000917242314812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1056891) (lf 7748461254658811691028) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 837761893560287248) (lf 6107389979) (lf 6107389979)) (node (lf 1581247) (lf 1135017065582329928) (lf 1581247) (lf 1581247)) (node (lf 139103322218715) (lf 1098999263142862940) (lf 139103322218715) (lf 139103322218715)) (node (lf 3490079) (lf 103359999082532) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 1080987063388209168) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 111057050353672) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892519) (lf 909830483788398600) (lf 1892519) (lf 1892519)) (node (lf 3162451) (lf 8117414167024857743410) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409359877) (lf 107212853313564) (lf 8117459212916736180292) (lf 1409359877)) (node (lf 7583637521) (lf 8265042157312772997160) (lf 7583637521) (lf 7583637521)) (node (lf 132505178595529) (lf 134148203995172) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023607) (lf 9002893890470824935436) (lf 2023607) (lf 2023607))) (node (node (lf 927837190347636870) (lf 1008916278633300040) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953526441) (lf 8265105217603160948794) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 1098986069003329604) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056383) (lf 8117450179329202356244) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 1008901980485435408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 119852807913548) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 747678904554258440) (lf 1827035) (lf 1827035)) (node (lf 3424565) (lf 111056580591652) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921869) (lf 828739303625916428) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974473) (lf 111056580591624) (lf 1974473) (lf 1974473)) (node (lf 3391835) (lf 9002947954557074407474) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 9002956971651933814852) (lf 4765048839)) (node (lf 7852204083) (lf 8265105207707556298792) (lf 7852204083) (lf 7852204083)) (node (lf 133605361377491) (lf 105014769844266) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255135803) (lf 945832893468000268) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 1008919577168183374) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 1008911876090331200) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 990902975072010314) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 945837292856688660) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730837) (lf 1135012667535654928) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217821735768226848834) (lf 8265123242996786741326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 120952453365768) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 9002812839971183280166) (lf 3522881) (lf 3522881))) (node (node (lf 2751782949) (lf 1008892084881031196) (lf 2751782949) (lf 2751782949)) (node (lf 59929625468941) (lf 105012756578316) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408036) (lf 7231790286609372577804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195245) (lf 882806689282687032) (lf 3195245) (lf 3195245)))) (node (node (node (lf 5033271307) (lf 1008901984982138926) (lf 7748569370736682729546) (lf 5033271307)) (node (lf 7852040213) (lf 8855337970971087274030) (lf 7852040213) (lf 7852040213)) (node (lf 64327135158341) (lf 101161445818424) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672121417788) (lf 81369766330388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1135024766928781398) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 9298239982621621616704) (lf 8389140541) (lf 8389140541)) (node (lf 68725718605909) (lf 115455096979538) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 891810587452260388) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 113255335444496) (lf 1319055) (lf 1319055)) (node (lf 44535120453701) (lf 107764958093380) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 936846584397053960) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 828755795830571050) (lf 3244363) (lf 3244363))) (node (node (lf 12550791339) (lf 9298167905236374257692) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 945837291984273428) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 1098979471933505592) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 10939432976) (lf 945859281747066940) (lf 1597573)) (node (lf 1071961176664260774) (lf 7379562412976084877352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 115461539381284) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 7453331359479384997900) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 981891934036115520) (lf 9003002015344788996178) (lf 10537246859)) (node (lf 9076653869361651826838) (lf 864793388137316410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 909834883244310596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007727) (lf 7305757411287486660628) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 927833887449874448) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 9298122893429356281928) (lf 1581121) (lf 1581121)) (node (lf 138553499295962) (lf 666609712007053320) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227941) (lf 909834881834975268) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 6862945485923151052828) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233316286277107722) (lf 120952655151112) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1098981670956531720) (lf 16577781927) (lf 16577781927)) (node (lf 3293523) (lf 7674728338052042227762) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2483134469) (lf 1008892084880695324) (lf 7748542345840383574084) (lf 2483134469)) (node (lf 1466419) (lf 963862685006004264) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 1004406082137194534) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781943) (lf 891789699281633292) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 113262784528460) (lf 5435957261) (lf 5435957261)) (node (lf 33539064487979) (lf 900825483691229248) (lf 33539064487979) (lf 33539064487979)) (node (lf 1549291054346977352) (lf 945864779774967878) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1958079) (lf 891794095985967124) (lf 1958079) (lf 1958079))) (node (node (lf 121506572230805) (lf 100060658843664) (lf 121506572230805) (lf 121506572230805)) (node (lf 46734412161093) (lf 1008923970718318668) (lf 46734412161093) (lf 46734412161093)) (node (lf 106389051217826615441096736) (lf 936830091722391560) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3506487) (lf 990906273405468708) (lf 3506487) (lf 3506487))) (node (node (lf 100617059377319) (lf 8855301932278463594524) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 882810539720867852) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 114356457701384) (lf 1925227) (lf 1925227)) (node (lf 3178845) (lf 1098976173398622258) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13355901063) (lf 1134999476013858856) (lf 990899677409542212) (lf 13355901063)) (node (lf 3422855189) (lf 9298140890235679752232) (lf 3422855189) (lf 3422855189)) (node (lf 1089990970954113218) (lf 882810542271004722) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 76973062422540) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 1135020368882270286) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 963875879145603136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855771) (lf 122609103372362) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248952513) (lf 1098959680724205588) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939724) (lf 963880277192015888) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 98531217821735768159698950) (lf 9298167932724164952142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 846767993437601800) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 7748479278952925855782) (lf 3227973) (lf 3227973))) (node (node (lf 2751782921) (lf 8265069172313467502620) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929465414) (lf 1098955282677751820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314358860) (lf 666609717912698892) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3285391) (lf 7674755362948341383224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476770955) (lf 878307492667850806) (lf 945866978328461386) (lf 11476770955)) (node (lf 31339772796967) (lf 8265069182209072152622) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672078421) (lf 1098979471933562936) (lf 64327672078421) (lf 64327672078421)) (node (lf 139105067245757) (lf 6789203541226405904404) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 1080983770423492698) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 981894675969966152) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 1098993770618060882) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326221) (lf 990889780730806308) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1080977167783411728) (lf 1269903) (lf 1269903)) (node (lf 44535120453641) (lf 12818087944) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 1098976173398310920) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 891806190613872682) (lf 3457357) (lf 3457357))) (node (node (lf 15772115115) (lf 7379481348182792060968) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125265038) (lf 1004423673115541524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194641) (lf 7453286323483111211020) (lf 7584194641) (lf 7584194641)) (node (lf 3506559) (lf 7453367414664683094076) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597575) (lf 123156241842192) (lf 103361341489212) (lf 1597575)) (node (lf 4362461225) (lf 7896071247040891846696) (lf 4362461225) (lf 4362461225)) (node (lf 53331750363153) (lf 6376063012) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 9002857861673805905932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 1080971125838446656) (lf 134148204101720) (lf 3154255887)) (node (lf 3825655849) (lf 8855301948771138011194) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 945863680263340100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105595) (lf 846758099712180244) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1008898681950502928) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151800) (lf 9298239987019668127816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138553297944732) (lf 846753699786227720) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162407) (lf 107759387836452) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 8043537106642709839900) (lf 303139) (lf 303139)) (node (lf 1053962173398212802) (lf 134148203995144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892553) (lf 945863679390810120) (lf 1892553) (lf 1892553)) (node (lf 3408215) (lf 882803390747803698) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630814725) (lf 783718705078321192) (lf 9002920942854914785348) (lf 4630814725)) (node (lf 837769598262853778) (lf 1134999473396219944) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131956429430984) (lf 1098983323579875366) (lf 131956429430984) (lf 131956429430984)) (node (lf 2023609) (lf 8117477196528920117260) (lf 2023609) (lf 2023609))) (node (node (lf 3422724115) (lf 123156241842252) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 8043681241621995257920) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398212635) (lf 1004423676470984774) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067521) (lf 909808495837659156) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 102260219002896) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 1135026961187029068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 91262015537160) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 990907372917112868) (lf 3440955) (lf 3440955))) (node (node (lf 100617059360903) (lf 7896107269240841109532) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 891789698409218060) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 1098993765584617480) (lf 7181262891) (lf 7181262891)) (node (lf 3375457) (lf 846777890921480248) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061023700435124228) (lf 878307492130979886) (lf 909835983628353606) (lf 9740061023700435124228)) (node (lf 4094107669) (lf 837765193840148526) (lf 4094107669) (lf 4094107669)) (node (lf 8929206034056095482002) (lf 936846585403932722) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 1098955282677858316) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 123158389325908) (lf 10537312389) (lf 10537312389)) (node (lf 1548349) (lf 1135012667535818816) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 114355585351760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 846767993437601828) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 1135017065582231568) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 1135030259721961556) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 1098969576328445960) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 9002893904764476096550) (lf 3162439) (lf 3162439))) (node (node (lf 31338833158153) (lf 981870486714220572) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300615) (lf 860280997248581652) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 882782497342259212) (lf 7449731119) (lf 7449731119)) (node (lf 3506545) (lf 8117504242315940200504) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11476885643) (lf 1080963977066709046) (lf 111057922883658) (lf 11476885643)) (node (lf 93696104730988573316399126) (lf 9298239972726016966702) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610133) (lf 1004411581171810364) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304224522429) (lf 7674647256766074994708) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10738647188) (lf 1135030264486920288) (lf 10738647188) (lf 10738647188)) (node (lf 12953559197) (lf 7896134315027861192776) (lf 12953559197) (lf 12953559197)) (node (lf 68725987057741) (lf 7248535640) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375389) (lf 882806686598234148) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 123151745450000) (lf 1564823) (lf 1564823)) (node (lf 48933166948361) (lf 93464864047112) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 909828284765110280) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 7231952437086679138354) (lf 3457359) (lf 3457359))) (node (node (lf 12617859212) (lf 8043564134837543878696) (lf 12617859212) (lf 12617859212)) (node (lf 53331750412365) (lf 1099000914557960212) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663541456) (lf 801717706734059532) (lf 140753663541456) (lf 140753663541456)) (node (lf 107213658325008) (lf 8117450201319434911804) (lf 107213658325008) (lf 107213658325008)))))))
set_option maxRecDepth 524288 in
private def p26018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cd63f28734a38b064c07f51c3822a054a8e0c199064146fe0cd8104a37b01642cc836aa37702a40528028867f0c9419f51b98aca007c0e351b7862618bc0758294a36b14943628538a28f105c8a351b3a366119423f847b1d5546ce8d9847308de3ab28d9cecb090e412222dc33308b5468e07691a2a3630624171810b025546be239904a8f97062c3e5812b0e0f1d4438351ad821e193c22184c48bc7178c2f0857085230c4c07582909c870ecc1e68e42a3573acc82a8467209d46a676c905908e2425a22dc61708b5469e089809702a546963648684a34714c431a835d0949116e06a845aa3430cc42e48570a33f14b40cd86cb0a890b6618882d8a33b05ac0ba80fca337066c2a247298e8a1ca279ec0cb08b93c6e78d846908c23c7278dcf3d08ea3c6a8ccc5970b261ae28cbc1ef05ad465619980cb08b5464e32b82d8a24b1b2489251918666116a375c7bd0dd5463e0758296a31b06942c781c485b70c4416d518b8622195c16d4157822a055a10dc3150435462610b91878bde17ac2b85185892612d219dc3250675152621986d50a910c8e36c8322a307460c8c28e2b0766396a8c2d183230a0ec47165185876e460e7208e3f0792388a8c0c6bb0cd945fe07684a2a2fb0c44304860d05b945ee1dc83b520ad45e60b5817501fd07b60d1807103d945de2bb83408eb71ef43ad517582d605d40825173835203a406681c90ac6090a37ec7450df945c62b085630cc5430e2cc90c2a2df0364095516d8db2067419047d98fd61fb43ec516b8d7e0c6a346c0970d1a01440145169864a0efc2bb833ca2cf01b48815165a1aa1c4a8b1c6510d8e1ae28adc6d922b5458631f86450d71457e03881eaa2bb07c40f983a4924b088c1168924a2b714b40ce8548a2b345642be857920b5456678f85751e41041e08390450af6423a083c5750aee411a081c10302da041a8abc0d508bd09f6185827ca2ab1ba43aa515380660cf28a8c32f00a602b41b5514f8502430a842d041079242128a6d041079a391a8a5c0790741452608b81130741451e211840b12c145163e091438fda1c028a0c199227f03b408246518ca619442b841c7834a071a89ec0790745430e0d290c2a2770c3c36982a7064544c67259045226240d2725d13b076a0ecc725513ba0ea0f3471c51398b8a0e8c1cf80230cb215c289bcd9d1b6e0ecc6d65135861e0c8a899c10d098d44c61dd83b31c490fd629980ad07e944be03c83a4a25b1b1c35c86510b8a15c2895d12b208a0f2c725512b87920f3c71250439c92422c1e690428f8f1d343e487c6a253193c08782c0a24f0c4432f91258bc21ae2891c52f0622198435c5121808a0d1a88fc61701aa090a0adc6070c5615c20acc15902d6056a88ec587009e0d5288dc1d3223306ac03191178e2a1ba63f486e8a22b179c2ff4fbf8082026a2afc5831f9616047f6855f1c163c147f7826f04d609647488fbf1f060324889c04102960382888c0190135443e332851ea21b1b24341510b8dba1c5a884c041220f053404d51058cce0f3c2ea5103805a0f1c05a808ea2031d7c3a950ff8b76174287ec5bd0ba143ee0c981008fa30cf42ea87238eae1b763f187d08abf3c1401b8fef033e15cc2af855b064a0f3487d826f1f063a4413580c9048a3efc15a82c51ede01b42de81ed0e461b743a987cd068218742ea50fb8b023c1487cc2591fdd43de31c80f7052943d6059808e8ed71dac3f38752a1e717d421c50f1804a00441a350ef8af600f42438340a1db18e407b84a2a1d71dac3f386eea1d318ec32086b8a1cf010c1a350e5824a0f3c04a50e38bca17fa870c5e70435437e32a84dc8baf14b42a440c78662031a143c58f03c60a1c02a81c88ba7175c2a685d2a1bb03ec86dc0f90309031e2e480830745031606380c503090fd62f883f484330c5410c50ab8a6617c41fc468d826604fc04b8185018a42aa345c68b0d3e1a32855c1a5013600a4099813f215542ee0d490baa1b314cc1fa47678f7a1d9a86bc7e70ed51d7e36e875e8eef1f743bb50cf865a433a86ac7e70e451db636f876c8f2b03b40c246e38dc61e523b0c58321a11b7e36f8760a1971dbc3f18792805700cc018802d0056432c6ef90d11bc5434e2ea876b0fce1f32390c7e90e4143461968389068d433e2c28348842b0c5410a50cd8e421fa439250cb8b06377a38fc7e70e3d1bee3ee86faa19303c407a802881df03cc0778028a18f03a4073802886430c3c19050c58caa045c26e50c380b20722860c0c9048542fe85f846108ea3f2285fcfcb08d23f9285ec3c91b6942ee064860d048542d60c980eb0209409e089811707493f168138fdb079a3f12813c3bb076a3f3a80dc3cd1fed06ae0cf81aa9f0f3e1c85a90bb1e26092c7c84f879f0e0984124825d1df5387e199832d2036387c8019027079a22e445e8443117542ee12782651dd5200e401889f216f202c114885e9007200c4398225104542d685a8f879f0e09541358ee89f0f3c241288f86a16b3bf47be82591f8142be85a90af216e42e657c842312a142de20e8407164d42d685a8b4112d6107c57d50b5a16242ce58e841912b942c6208841507fa25d2857c413082e10045814803844e08c440150ad80a242ae02a8184a153010c1a450a780820382852c46308ea3b32851c32508fa0cea850c1910635) (q (ReplayFast.packedGroup 6 0x492a3a0c7050e8147de085864d23ee04b2380c5030e01493e0f88218a49b03b48a95249836e085c10a86b12491492e0db821b249305f414b524783de45ee056917aa48b1bdc3ae5243a0423a7c2438ffca483431c082523f8f5e1f0291ec12d0e0a1d328f4c6cb23d148ee36a85d6a473064c0a952378d5647e28ebc6cb23ad48d60f7918a8587042c16152338222044c014523181da1292161c2eb058548be3d7877aa45b04548c5522b8cae1a220ffc1ef03fd48a631886b8a44f0e3c2ef83da8c23184435c5225832a488e36b8320a42f045490b52218072024a90fc5c703f5487628186bd0a75486e36691c0a43307bc34f86a305b605dc8fc521783de48568fc86ab05b50b0e32682c2a42716141a347958a621e52337c66f24231eec3a4520f81be037401447a1a33a055224cc7a10931483636c82aea417010c1a252098536040a903c71d0eb948162878544a407193c1c784c6a40303bc14b51ff8dae0aba8fec66109c10abe0cc82ae81fb05bc0be80fca3f703ac14a423d8cb6046411e82dca3f307bc10c42af855e44d2385d1430e1547de33787078e0e1fc28fac10f0c9e0b0a8f9c10f098d47c60fd8202a3df079c10151ed82de05f407f515fa2be14ea8f5c58f038d47a60cb85150a8d479e0cb85d6a3cb045c26f51e382ca47862ed83daa3bf16641b451dd823e198426f51db8d6212928ecc2c303ce08628ebc515232d47563e3853aa39b03ac08051ad825a451429d51ab8caa137a8cbc1970a89463e086864b0886131237cc7790df146262f38218a2f717c410c51778b060d0a8b9c6e30eb145ae32584c48d3b1eec34e515f8cde45763dd87c086470c3c191470f82d21c3a8a9c359094944e635e85030a7144ce2f38216a25b035430b8244a257003c00d80e08d1b01043465125866244b23e8c3250fa1446e0d291cca20b0c4c8c750e5862a4622851c031223542868d991aaa08700d487249258aea44123fbd12b20851fd629391ac8fe70eec8bd46538ca644923f6c315232d1fae11789248fd303ac8b947e7860e45aa3f2c32522ed1f8e19291528fbb16fc8af47db866245723e4c52722651ef6198913883d3068c0f441eb834607aa1ccc329073114ee292853a869f0c9c1a74355864e0d520dac1a1036906ce0d081b2836306840d8439586520e5213fc30b04fd0afe18482be8f670c1c850431b860e0c6a19ec32506791d4601e90a286730c9419c4341864a0d02224c32b08910d46193835086a70c9c1a94357864e0d5a222c32b08891136195844c888f0cac22344c38a4e130a263c527098d0f6e29583da8983149c260470d8ea21c323a7c7510e9d1d0e3a8874282d31f240b447058f921c123c0c7c90f011d163e487b2801b1d14006471d8e8a1c7237bc7450ded1bb63a286ec8dcb1ef437247a98f7a1ea23c5c7bd0f151bd63de86f48f2f1ef43cb47d78fba1f6a3bfc7dd0efd1e763f2879c8e5f1f9439747a18fca1e823ddc7ed0fd51ebe3f687ae8f371fb43cd473d8fda1cf2373c7f30dcd1eb63f987ac8ef31fcc3bc473b8fe61cea398c7f30e611ee63eb87ba8f4f1f5c3d347398fae1ce23d2c7e30f711e1e3f187868edf1f8c3b7472d8fc61cb2379c7e30de51e3e3f487a48f0b1fa43c2472b8fd21caa36dc7e70db51c463f3878e8d3b1fd434e470f8fee1a720b4c70f02d11c3638881688e131c340b446e78e1205a2006c6e700191b96372800c8dc31b8400646db8db60032380c18b0a4a14ec3e087ed0e02042c09587eb0c9a19b43df87f30e76096c16051d3808a0d2215ec30905790b0618482c085870c2416144c58a4e131224bc529092d1266294849887b314ac1ec43d78a560f5a1eec52b07b90e4e1948392872f0ca41cb439186520e42225c32b089514e629285388a6f149429b50a588fa42928dac1912369437e29790de8a9314b42a44323833a0c8a8cdc52d233542a619690a8a2ff14c48bf51a1834e46828c9c31123253cf61998f3ca29f16648a741ed8b7e07b28a4c3312291452e198914aa2af185c8ab512f866244ba877c32521dd44a61849128a27b0cc489e511d864e4472890c32d2241439e19690e6a1c30c5487050c58a26431210bc315042d087618a821c87f314cc1fc51d1866242a21a3c32d068d136629784d8868b0cb41a24349865a0d221a1c32d06850e9e19883a687430cc41d0439f86620e7a860c1a921810fce29983f287e314cc1f843f78a660fda149c31305250a5e189829685330c4c14c44578666115a16ec31105b90b5e18882d685ab0c4416a41c9834a07220e2c1a50389072e0d281ca847f06a411f42438352090a22fc33308bd11661998458838706940e14369865e0da2253c531094d129629884a4894714c4251429586260a52123c1a9048d09060d48240848b06a412241fb834e07ea1b5c32f06d50d9e197836686c70cbc1b14365865e0d921d1c33107450e9619883a488bb0ccc22e449f8a62127a250c53109410c7e187831e863b0c3c18e45458a5a1512270c52f09c1137629784dc89b714bc26d44df8a5e137a813c331204d150e29685428a8314b42a045478a5a151a8dec32f237946de15691b6a1db14c4876511f8352447a87bc31321ed1d860218760850f069414351cf808a433a8e6c58f0391472e06580e08e171c2c0b451c9807a0cfa8e3c0ed01fd) (ReplayFast.packedGroup 6 0x5443424173830205cc98d80fea58f156c9635335876a0d02999c14f0a314cc62978533265f020c2e483a6a65b1834122532b8a5e14cc1d0839f002215641a446938d2614ea4f1c5310a5e278a994c03f240e0d02993c18102e60412992c4b10f1e1d52991c18102e603fa990c1910d8a192c27482ef252e4844336531f805a02cc98ed2bb00d14c6e298852f22ad4c660a98518a2af032c22c49e38666455a4efc9e309d2277a98bc661023e0b6a98ac54b067d4bee2dd857725f54c4e0cc82b12269477e02c91dea6230aa414b530f809e06ca697c1cf1a5d4c362da85e522c14c2e2c78cac9a6334c412c825b1a5934c6698826f1a814c262c68366a6074af422252ff85f20912979c65509b14bbe2b181c8a57f17241d252b986060822953c3c7016a0252897c5bb07760e5495c85d0a1df02cc869c06f0776023a840c5170a423be608b84e09a1b0b14122439580de16ec1ca4ced84b63be2656c2810391323632b8684872b0eec1ca4c2d8502090a60bc0ed0941301e1e6833c980b18e48404bdf8ab2155c1ef836717b300641d14bc580de16ec1dd90d307292ec601b80311a412e762bf803f175a09445d887e117922e745e24ba38afe00fc0d54b9d973a15fc01f930717b92e7623a871b0eb60d041e48bce8fc30c44187814f0fc1297e305893f89923cf23f0c68106091e5e1d985bb0ba9187e2258c050f2e187c5ec8253180d187e2258c0b174e1e5c6038c0506260c3c60e861f0fc208e41708a848fc3302c60e861f06220c541878a5f1532089449f461f8082118c23a8c171846032c30f479798162e9c3cb8c290aee30745ee8b7725e6012c1bf81d717391e5e3cb8c1706220c3c9778c2302a20c143408c2d090e2f6406590a68f2f118c60e461f829a0382225cba317be2e9c9538c1718160c44189830f047e496c12080bd17b218042b4860d185a323430f830502a2112c61186671851187e6168c1718162f64332844b88e230a422587e10c3d112e23887970eb6112c87784bb076644bc6094c8d985a2f641368c0697c71c7c0d94bdf97be15ec2ba8ca697bf0c4418992ff0aee4a846894ba3846e2e8c2bf857d19592e8e97e8be317be4c0c5f192fd17be09bc5d14bdf97be33b41378311062609a411f92bf260a32340a88d0d1a2533b601f92a717ba33b41a0875d0e3a4c1e0e781aaa60b004c010809aa5f70d0439185d097db05441824bdf86220c4c12092a717da4afc5fd846f17ba0c54187856925f62f7c0e7820d13fa299449685b1046229e2676c47d08e233b2981d2bf17a94c060e78bdca5ff08dc65652fd86220c4c92d52fb86220c5496e4d0d879234325f1c23706220c4c92d8cad04de2f8a97cc5bd12494bde88585d096e32dc4019802d176d2dc65c4803916e14bd611485d0a583182c8c84bdda5822f72979c03f00662dda978c06d00de310c96a8c94a5df11d460e52ed846208a453252eb824214825cecb9d067d4ba63059194a5cf013403252e5848208fc2b192e38036072a656c311062632b49508c56a5c307ec10052df81c20c0c31252dd80ee07ea96dc15104014b66036808ea5af481c19e5117809a445a96ac311062a4b4e2e4808303f52e763ae86ed00c92e065ce8b7704b22e02968c031259f445c0d552c182fe05c4189831525824632966c00f068d4b2e0078348a59308c41148a62a58f004c1a452c5928624a4113896aa58715841d152c183c6041295fc31106264a8295ec6e30ec9445e88b8064a577445c0d552b987a643ca933d26721622c0c201895aa56f166402c81caa56b160c1c49120a567160c8e952b180de1c6c37a8092a55f0f7c06352ad899244ba955c06f01254aa62c290a8a54f0c4418992a581aa185c12352a38b0642a2950c60d04814a7e0a6929d80f2026a379c6f30e2d4a6e003805ea53305348534c3f8b1a0da261ac17f02e20412619c60b1e7930060bf817101fd2f765ee8c331802092c12c8c350c8630fa5eec3110626090492d860d17ba30fc1378c00a47710c491d529785de1f9a94ac2e905de2a52398c2e501ca189c11c829d04fa1f9c3988746a40f481c0d55293834e069410b529188a6129a308c6150c214a3e7468fe304de3c0a927c0292376493a946c08d030e04b2945c219043607cc0dd8570a513066c07685450d421292943c17509c10c760cc831ca50b012c019806522aa0cea26ec11f0cc213728aec6bd22b94a0e3688646a5031b448cb518b85f6462a93fc4e7071e0ffc839527d8da210e42eb527b85fe0c8293cc7350e7d49de2bf833ea3ef0bac8fb508181ee129a81dd1830fe640ec1e69080819f034c0678184a4eb41fc72b83b520a549ce27f850109f2278a938c311022a0612937c11505b549b634f85fea4d717c405683f68efb03943be5269a4b63e1a39ec73d0e9148b617e922ca4cf0ffc20c841112a5464e08a9192a4cb0434278916ea46b045491a47db8be245ec056821b0fb606e40dd836907f105a6072862702d21cdc13e5261a4c2046c11f52538be2494a14cc21502fa0a62930d11f24c2090236cc6d90a89498e17f916ca4c3185426e525f8efe1f1292ec2392251496e064823ea4b303dc252515d8a724574336515f8d7a457a92bd1bb04354956199833109b5494e056821a8efb189c13e449989321df2928c0e50c4e1c3a925c6a10d46))) (q (q (ReplayFast.packedGroup 6 0x44460079110a7fb4c141224a6f94de089456147078d561ac438353fb85ce2a529fcc2f904094fde0fa80848d871b0c18d53f59c36403c9f9c3b51ff94fc62c8836aa2bf0ed47584e718b9a457a676cced1ce144663068242935f26bc54f82e7136d3a1612c8e84a0d301346e1c031223137068288dc106e641a20aec15d1b854fbe82a93ed84b23e6a9d9c5c303f536a66d493b31b6506f62c88362803b007400c800f037a03bc02d49b185c20bb417789b0a7d7069c10153e98af24c729ecc50b09ee2cea78bc5771e2d48f60c482ed247a4f624d7c2ed05c226ba9f3c5c107454f9603a807303094dfe9bf891707fe2452163c0d1058e08fa9f1c05306cd444e0659112a7c308e43be53df8a0228d29b0c6a30d6248c42a2859126c14f7614d81e48533069c0d281a905314f6e6ac81dd1dc11266051840509314ee69ac813106ee39aa9b0d3b926c14f660c482ed06354f5e0d281e4a7ab07746ad53d38ac615a42f940f3852a0a4c07981c68257142409553d187ca12929e7c1a503520a4a9e6d12d21d94d5e2f693569c3b404c70e90009d9f3b3c2318eb0a7973fb47e583cd1c154f26251849f01ea0d9a9e3c333065e127a9e2c26d1e854f0e12d8ef4a783193c08784c4a77f066c2a4536186c60d9c8e3801b26c204dc070448b8c3a0364245522fa40648bc913470789c205d4253449981ca1262095c66d0e0e04aa805c38f201512661a68627093129de28991e494e724ac1ff892e94e329c4539840314ed29c6206841914e11be637c80ba815f008400d80aea6ff14d420c937e9c9314040468e48a77b039424b47cb8f9614ea9acd3591e7639b49c9c25b1de104c60989392893312641ee53bb866e141c71553b9801e0d9a95dc4df09b2046c8c851d58d8a47543d94e6ba57639aa9dbc50f09bd4ed601f8340a0cb41946db4fc59f8a383c70183b31c094c76018931ca76741841b99040a7630ecc3f253af823e046422e40f781ee0a5a5f1cbe30e254b5e01f92d6a0cb41141b99064a61f161c98753ad83120bc43f353ab8f5e1d229d4c0cf08b94e9e01b86f325b136ae01b80910de71bcc0d54d3182ba370c6d583711b4505760ae903106f2414a0aec37306fe41aa098cd311a7a095c6bb412f825e057409853a5807606aa6ffc2591bfd1c0635e8700a74746f48a88214a7430d9c0548214a73f4e5402c85f126c54e76000833ca72f29149cb8a58a73701540e44f29853a283269fc1e103aa34fa735cf291cd6096c7774f1f9e3e37a41da8f309a8f4e6c9ce838106f6351a9cecf1906fe352a9cdcd4d1e6a0df478e5399823e0b729cbc3ff14794e5602c81c69dc735340eb8ee2a72734c46a9539192ee263c1ff896aa717352c9c58f18a71b0a1c0c250cd87661f8a0d9d0cd036535269c693911a8e0dc46a4539186f20dfc78a538f8336175a9c6cd4d1e3a0dcc793538b86e63c929c4c02f1a8d1f1e8da87c70f654c462f8843aa2ab06dc98850d387c2031a04ac6f521a5024604a800301213c5e019806322aa1f8a3ebc7c50fae17e270bc2110be5378670b83b31c25377e6f08f170776377a6f0c3cd0766378270ec3b51c394e1e82d9083076a397a9c2c3e122791a360d2868ca02300c4808524fa526493a945d187251505a62948168a4db1aac93647d18aee1f42864c63121912e762258b9ca63f077498f52a7805a4a9a97dc3b325f51c061748700a6ef11ec9bb5381806e06aa99ac03926691e5e2bb8796a44f028c913521785f2485a901c10f2405463e278918ea26b15fc9c046d78dae44d29adc0f326b54cf6283933ca62303ac9884bb1807e2ec2948c631252148d617d9234a43b062c90e5383833644fa3eec1a30fb91ece36287b2a18b14bc8625381807e0cf29bfca33081a28ea9bec06d26f716f40f5537986fe11f419f53778af60dfc19f537589920e929b9c14f01c143262b7856d219200a41af84a4a6e3031407052598c7249629b7c5890b161ae293dc19524f54db617c936b83de4c5a9b4c07700e6086292fc53b24be0f729b3c0210026051c04d4da99b520df41bb902c9b5336a41b78da0a6cb17041d353638b220d9a9b0c6b70d6214c407a84a526bf014c0c250b1a1624d7c4b48409164d4d7e20f840512c14d769ae841f083a10444b5535da6ba263c2098968a6bb108420a8b40a6b706f414b5359a6b2095c1378faea6b33b2412c8e7ea5774aec12c82571d714aee73e826f1f4940460e992bb00bd2e765ce8bb69fff18441224ff79fee0f241d990109fef3ffc1db8ff684e308e4138508d9d8a3cdc137908ca6af17a42b846d98d5643620cec19d0db14d5604084d107494d4e35186ab0d054c4e3699312a3b304240bb91d887ab0eb41ea8b2893bf277c4f0535180020cfa98dd2a92635462e0f7918aa69f1004521534d8ece1c6a608c5310a6630428b2d16503d94d2e06480e0a6930a0486052cf80964b3a9a3c1a3041a1f729a2c6ed0ed14cce01080e0a147012c85152458a5a14bc9994093868249140494c11980646f46085343a48a0cf29a0c5310a664b341b244bf8d02189225ec4bf097a1c3a99fcc3d237a32fa99ec52d0a5e13c427e8b3aa677183499cc0c904894cde297853322950d4e027858706a51b8637186e0872f0ecc2dd87930dc61dbc3ac839700061f9298dc6ad0d4a14b429785170a32) (ReplayFast.packedGroup 6 0x11ec2408cfc867315cca4f83bf0671527e2b9803322e6522661583a929110ce605c8338a90b149c292948487530ef41d4517388de45ca1d4c3c10752527a8b9c33f22e651baa4fc5591a122f4466a92ad19e951be29385290c06111219cc52b0a4a109ca378338a93b05340a88be504da31eaa4dc041293309bc5f254918c06149c2948445291711946505487a90e32841c08b8aa90f0df41bd8b948ea3149c294846f0c061d443f254858cce14323a8d17308890006a4280010ea2521c6574bfd896201343d1875f06a11d46a458bfd0ea233e4681948d8a52149423384b1292a31de38887a28ea300043a885591a2a0f1c1e183ad17ae343c9568cda8ea31d448548bd68ea35234000cb9f290a14ac29287890ea231dca42878d0dda02e40f080008f0f14ac29385bb07211d46a458bfd173e00bca42852b0a4a1d440e681e3188202e4025842700c61bb43c64751973e521429585250ea21d8c3c387898172109a3a8cb9f0ea232bca42852b0a5252443a88caf0b0652142958525293217d421287890f4e14a429284b71a055266a4c85b50b1a330a3a8cd03290a522c5fe85290a4a11f49928750a93314ac2948351009a2e7aa4bc06f07250cee01e8471067645cca4ac5270a52030422347b7a1ae1edaa48c38529215216a428b9ea917522c9598caea92718b48bf54919986523e0268350a91b0f1c68a529f80824a7aa45cc2f173e5214a439489817214ac292913528de109aa43c3bf1a2952161c08d02863f1b3418f5483899a117422c94818c6248c2983c57f260d51fe0168062a8fb1b448cd54118d8214ea8eac19123a9499ea08926715f21034578547b8c42188c9ab5479862618bc35c52bf81064afaa3bc05928ed150e0cd8542a15b16942cd85709bfb42b40e54d739ae609bc12c8e7a9bcf379c12c8dfca8ef16641b3528d8c6a1292735c13106f239aa6b9ce6904b63bb23a0c61104810b0e08582c30e824a326b6cd731ada0dc46b5538da71a4382a3ac6130c1e1ae2a39c6310d72184c2535471a61216349f1805921c151be3c387568e7b182430386b8857f1cf415f4c718d9e4452636cc7118da0612315c62b0c5215c2a36cfe51fde11bc7e5546b81d6066c31791b7055a040499d9282a20b0ab488254698c5a519e1ac915302fa0fdaa32c62f22a9518e2cf85a90ca1505e363868288ab1abc600814d02961a22034c62d0949019e22a84e0800301a40008066844f089c5018921044a2892575d41715d551861b181bd280b165435c4aa7a52a2a9a537d17902a9242e5379404844f51841188227121551864fa82291221517e8ef821b0be206f2a2ec6d10a89044e06f80dd062a46ec0c28113241d08760d2821c954f2b141708aa6a8b7158c9f1545986d2014c86c4345808a0d1213ec5c5073d058e3a587470e6a1cec0b1827ca4370c0490d53cda79a43daa2bc5a50b361942a2ac19b0da2175a3efc1dd14ed05961c785db0d761734279864b0bf21f7c3a28781098e05941ed5453818202fc7cc5449865e5122a28c999144e0bac50753b794b613dc4d05379805e4de270bc5c31c2d4e5632a93b6a6ef00cc9bb4a778af24e0231cc65514ed03de31c80f6a70b16649ca52918b824e128c9c0f125210bf617e9192897b149c25e530d8a664c329cfc593273d513e1f293629c0b0f1c1d68e04a89316442b85131a26251241df83c7075a388a72ad0511caa0ed483e544d8b12160c2da544b91da23dc22188e0a89351241d783c12079512671683a91c814e5e85091b308fa118c76847a58f4a1d5a9a7c4f50a022d6a519d3971466105c9a747cf8f0a1f3c2e947d78d821f5c29d5447876a4b5a70bc5931c2d28ce51d840b146551161e383ad1c79510e24083409d9b119c23c90969d1f11fc23b84651d993a2e7458e9308de3a3aa20d13707520efc6d8543f9e720ecc795543da87a121c2388fe8a87b3f442398fc8a8771bb4030543988de4bea808c04b20211076a1c8411083a230aa1cc8bf082623ea6dfc46308f636fa84cd09920a6416c232904ca13350e4231847b213150e684f846f2125035630b80d4a86f00ec69a54358aee4562a19c4eb165d3f6e70783af1fb550c60678458a85f1ac42c893c9037950b6766846f1d5d50ae2bf92d6824f1c1409342db83de045417c82daa85307bc17d8200a80f066c35186b1280d09c63978270a81b0dcc714408582ea05f404290c6858317041f0839e82c7058c16051ad84060b141044a7f94fe08c4a06518381ae040a81dc18f23591fce8c1903b0fe60f3c1e5903ca84f0ba454b51ad811a14048d65425871e38e2a11d12d180906d602781b4953f0bbc54f542180ee0802a0fc239155d50762198540a837100c5aa541984d23b22a0bd2ed282e2b7253fd40d044a29faa0bc22514f124ce499894e953f0ba454f541583260382480c2271201504e4a1894107fa251206ac0d508b9504693390b112a1503e2048415158d269e11489a6a81b2bbc1148a6aa81705ac2a3540990c208944454a7594ea089456849339266089c4c95401885a4e3a537d40114dd501e91883e50bad50164a0940912b929f6a028a7d0462501aa02d405131d2bae4968947044e260253ecaeb044a29f2a04c227124d501e1148a66a80b24bc113894aa807410484383b320e15006118822914c14ffe00a80230135)) (q (ReplayFast.packedGroup 6 0xd7c45f8567833648ea228c3310c1613242b88541117d113e86c83f706b20d0c2918b6f1942113c64f849b09a61ae2227c52316de118465184cf0c5a1ae220ec58100010e766548cff08c611d467a84c91a110e46000858100020fec1ce860b0d624f1c2f485ed072215c21cec6b12942128c1f586d887231ac41fd801507220d241ce91e70bae4ffc0b684a507d644c21cec5e50d621494926841c872314941fd839102da175c45f43918bca1ac48a9835f9186228c210880e86b745a435c90d90c620e6c2b843398d461a84a3342238ac6159c1b094868003000436883fb271e00065b3800107f6162c1af8391073a1274227833921b20d6424e83f50bca16cc294852516c629ec1118a4e867314a4292835f0b16113c1ac88e706b616fc199839d06720004291818307de11448ca860f0c3a458c5b2445187f60ce45b3858b06be16fc1998451073a000405c87828b7f00045b38391073a12741af83fb29220fec0008b6707220e7424e835f0b160ce42948525065e0d641ad88e722d20fb486c85e529122d8a227c3fb0b160e441c5439d8722162c1fd838b06be162c294852507390e461af858b16ce0ce4294852507f60e442df839d065a14a42928b59089e2374a4345bf8722162c1b680010a5614a41c285bf172a33bc6868cb88b7f14a4292858b072200041c2836d0a5616fc3c8946f17262ff465b45bf8a5214942c5839106da1e3c258439d86b22d621c8c39100020ce45b3835f073a0cb42c583fb070a0fc41f986b108a205f48a9835f0bca14a4292940b16c511462948525103e261c1ac844f290d0e46000833923a60e421cec349008a109c2df84c907230e4423f847319dd0e465f9846517dd0d7e2c58b5706be162c1c2852b0a4a0ce45b38529169a233c468839d06da149c8b48451089e15c42db876d19722e54665804d06a21d8c3b78391075a33fa3b6c52b0a4a0ce4000835f168e1db48e987828edb14ac2928b47000211fc29583390a52162c1af839d070a0db485491d3174a2f9c5f483af075201343b6835088a313840ba838509410e762958525168e0ce41af852b0a4a23444678529169a162c5b3800108a22d5c965839c96af14a4292852b23462d32228c58b06be0e1429585250a52305c5a6439d88a2113c2648571073a00a40228653884e16fa1afc5250a562d9c0008b4706be127624e847b08ee119465184c9193d1276650846f090233bc2648cfc86bf14ac2928001168e4f241af852b0a4a0ce45b3858b07f60e2c2c68529169a234446792bd089e15c424d849d0a462c9c07f81710ca50d7e29585250a522d345b392bd08a200041af801129462d5c31c80e08ca725d4329841b16a9528e29585250c3a2d1a9e4c61d16ad0d7e29485250a562d345b392bd08a2233c468858b07f60e2c1af8029008244c459352bd8a56149419c8b670b160fec1c5858d0a522d3446788d122d24a1e2708175115f18b4251458b8a5614942c58b03115e4a1c1ba838117194a1e65c837717292c4e2278b12915f16344574b138c624f22457c5250a56162c5818339250e0d9a2c5cb670672148c29283fb0b160ccc589844f257a22bc9ab948709360d848b48571073643640c186b912b61b3c58e841b15f1521e9ab83f107ee0e6c0be928d0ae11e163c28ca0a57b0ce41a194868b17162c5895287801e0d1ca4346d982ea05f436c84e08b172d9c1fd94a10b161ac435583eb250e128a2c5c0ed07f652841b0832f16ce0ce429284a30d5218c41f690d9073615c445783fb29420ce42518b6707360cbc29292bd0b150fb60bb83ed09c15286250849f02fa1ac41fb549d8a4e14942948b610d6245fa337c66f06352d9e1fd945516cd51a6365938e967b515c35c498b931651a458d498b967a262c2098966967b10542108b3ca8d32bdc20d895896cf14942938b6716321494293949c96cf149429383fb167651a45b3841b131151a629585270a4a2d3c2948b610bca51a2a4ec9892937105459d549782fa129aa48c3f107e61aac0bb84e0a913261ca05c41b166d4e5632a84e0a3fb047c8fe52d9915e4af640f8415117d4a76365850f28164e528b9c70707e145a632c865d0ae13436026946f257a0d42631c57b22e52c4e2948525166e2c4c20a8986883b107445747cf8b9a32a22c5c58b0c6215c23dbc04325391e365f2878984de3032001c52b0a4e000a3c2c47719451e0e5ca847f16e916fe5fa847f19f9109e23b848517e50e6601c83a90ed60cf2038c52b0a4e01c42df8398884b1e1c3db94848727035463143398b06000419c8393084a32a41e383ad1772325c3c48c0c884b0e4c19c8001290e14ac2928ca9084e1e143c185f708491e2603c949d2936026a3c2c55921ae1c443c38c97255a524464f442786722ee419c8001290e156c2958525016e109c3c686f7181a00dc13792d904d609645f28c4518f631640648d0c8eab18745e2439386720004a438ca919460f0c333852b0a4a17dc3e7842480071d8c3af876f0ea60e4c001833c875314ac293949686730004a43855b07521d4c19c90d70eaa2e6c5bc83bf0f0e00fc3a88b8f1726132479e826f16e91d563aa87850ae614ac292803322e652241df8788875315cca5080330fc645cc8b483a8a9432e6c5bc803f22d10ce63ac87b906722e6c5cb83bf0902521219cc339293f) (ReplayFast.packedGroup 6 0x2dda3cdc79b0f812a4e273838f14f714ec91f84c693c7106481d431f86020c7a4e5c5570ac618924c5c0ad28ea4ea2478d43d1d15239e2b08569048a03ca46ec8dd1cbe38bc1df8e4c911b223c4468028878b0f141e18e2c91bb23741e083cd211d237682d83c7208d23462d085ab0ae1230e5ce8ba68bab0efc2ea48a3829e08223cfcd731f42095c759476d88c611ec729472b9f963f942388e908ddf45341e383bf1c511b6e36d944520e20eec72346dba10e395c1d7907e84671db4816421d834e087207bd259270a03da0f4c62f0529018e5ee8b8903ae012c031844b18ae329c3778c430b7a1b6c6058579006206ac38990d50e3e07a411c81b080c72f7446186ef1886329c36d937d0e4a1cac39087270dd6021c5ee930f19221e7c64a88a3078e326c1ef8b8916e2012c059806304660db487948a38dde310c65386db26fa1c9c37a92f1010e2e245b890f48f3f1bbc6218ca70db64df439386f5010e2e245b890ee8ddf1bbc5db88a30f3e2f74461c1d71711228e0598b88901f15e497b8a768f3f1bbc5db831506224b4c64a8ca7181629dc01b8095812a1c6a377cc0b03fa31e4043844b04a2315a36dcbdd041a310a35ac6cf0bfd175619a87f707820ef472d43d587aa3b54829847121250f56767847d08ce4132194c5bd0ba9067e4e48b330a062cc205fcc27033e32940d980bf197d06ce2988533070a0fb205fc0bf033e329499b8cd10ec2339468581b30a660f5405f819f194a1d8467285f71a1506ce05f819f194a1d8435a86a50bfd067e05f857f17321e7c0cf852f0a66452c66883b31a15067e0ee92d6817f2e645e68037033e14c429788a3036634442be80bf19a24cc4626806d03ba06ac389871b0eb60ca465283250f3e0cfc36d846f017a11646794329806e06ac38d86f5266231342978533073e0e8468585590022459c1a3838919c902fe0d98d110afa2f340ee806f0652228c01b819f03562344389871b194a1b6c37580bf17ee160c05988c300c506ce5e68037033e14b429981dd016606cc65f83270b02203c668806f11a23294377808f075e33941c484368ddf228c37786f10db61ba405f806317ee230e1b69120901f4cc44078c4d274e15e468541b383ba228c01b85310a6646f461e88c319a24cc4626820d0365230e0ee88c3194a23462bf879f288d230e03780b3006e1614461808f0dea1c6c3ef8d0a91870ebc9a0838319c9228e29885330096013499f480f8a5e14cc1cf83a11a16156400883c7079a33948688ca48f3f0db4298853306e60fb465f40bf818202fc63289e319e51e0e20b94108edb41b423790668e7f010c04d454d8afe0dfc96b41b380da1cfc2a6854b036607aa39fc1ab0db21c4c2a890d503d51b665f181aa8d23066c07f427184e21cfa303d385015a51da2f7c50303164572262c4ef0fe9125e348868f0886125c262858b8f5e1e7a2a0c3150bde1ae2291cd1b1a56096468c43ed8b1a0d8a1f5c08d164900061fd945500010e6e3658540800314942958001073616bc5aa897508362c9a1cdc525000214ac8588b0285ff0bfc91143618ad218921afc07d0745088e07691c482b7045c0c981548003000411183fb0672056c292835f26ba162a1afc6cf0001088e000815b0a5214943b686cf16c5056e368800180020fec1b0878302b6182c303822306be1b64251435f8002182c291949d06bd088e000815b0c161e0c29183fb06be0faca50415b800216041fd8783101e0e6c1b0815b0a46149446e822287370ccc198832f22e5088e9ab8223290e45a42b8839b21b2060c1f686b8901f0d840ad85270a4a2d6a3c1c36102b614a42928b588edb149429494888a83143c2a044558a52272a20ed2a917c90d6e32a868882b70d6c000861b0d32149c291816702c21a54294852506c22d8447488e7083a279c06c845505be04ac5b2865528f6188431186810eda4aec974839b16d6056a3b6c65528f61884311868121be4aec0bc839b02b7056c35c45d78a42137222ac3610a520d6c292841d13ce0364000845517c2175c8db80c9214e261c5c280b51765175e29385250a522d8454990bb18aa08e4557811f0cc20b6222ac2ed23822b8a20ec35b06c2149429485230002149c5b088e911ce064c22a841d0c4a1824292852906c20d6c00085230a4e2d8447488e7032611542eb841d0c4a18348db8a931df22cdc1cd815b0eda2d8c2f2873d2246507c5b6476d8a52149420d89868bdb33d42388ca88baf000430585bf8b02189222ac1170caa51ec3118639218a144c1cd92e902b6055422a86b886c30fec9c7435b87f60d6c0b7817d06c2175c293852513120fbca4d8b1887df18b48a9436186b605bc1fd85d706b60fbc31683608b172be44ad841b16390fb6354849b07d90d860c1817d0a460fec35c858b065e0d841ac80010a4a4b642c091688b17129c26983f0889f1f3487e43ef86b605f435883ef09490e7648f841b14b10d6e000835b089e1ac41ce84518c1645fa1cec6b1278e00041ce858126ad113e1ad83fb07ee0d6429383fb21c6262a1cec5270a4a0fec9c788f0872316141a1435b87f60e4486c83f706b210741a1835b07390d7e39e860b0b150d6e1c883fb083a0d6c1df844e86b70fec1fb836106b243641cd83310002148c292845106be15c41ad858b8c0e05fc251435f8a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x29d44b547999cae118c72847678eda393c2378e588e4f0f0401c833c8e4b132428e47218e42088410f89468e432994115892c8dcb01bc047460188062b52027c569009d0d760be821a86ab1fac1ae835488bf2274117880888a708bc56844358456087c494435d8442087c4a64355926208ac53443478806290a195cfdd077e3fb2193cf51041a3dba13ec32f06ba03c413e428f94e229ca13ec4a308a615c20ecd42104110596880913481b710040b2408981d64e6a036c79f1e41013e0f990e480470ba411c925d24f21df2006c0db079a3bb42bc80db079a35ac006836d263d007602581d900c9003606d83cd07763e541e38f97009e3d341e78f9d004601b42c78e7b010e007400680190106071c3de8218801b003404440bd8b8a133c1d24089879a036c0118e7b009e3d341dd8f95003a163c0e38089017906861ef9476801b036c1e6804f1e9a008c73d800d003b078c77682631efd003600e80db079a013c7a680591f260eec7ca83cf1f3a008c2c78e7b038a02f4264800d1f3103d62d2862a817b4afc8bd83a0803b036c1e6804f1e9a016402a83bb1f2a0f3c7ce83c71f2e008c036858f0662018c00e808907420e942ac85c5261a07a2044c3cd01b60eec7ca83cf1f3a0f1c7cb8023009e3d340368e7b00c6316c2648f9901120f7c7c9800d9f36119c0068d6a81131344267858f018e4f9c21c8437043217f429f8dfd0d720a3c0c2406d9cf605f402883e300fa4c242648f931f3210dc2888f9b0942124c23389dd011a25ea027c3cd01b602247c9804f01ea01b47b583bb1f2a0f3c7ce85c901064dd47cc83d30b0e3bb40e78a770e261d7c3cc835680db01b41e683c701b63e5c1dd8f9501ea0f841e980891f26013c2c383270342008c73d803500c6316c1e78f9d16ce083439387250ece1b943908357017a514c98784910992075422f8f7f0c8a51d207ac3cd078e036c7cb80891f2610e406d83cd07763e540638f6b00da013c19381a1004639ec01a83c71f2e018c62d83cf1f3a17ec5b3820d0e4e1c94372872128a64c3c26481d504fa45847bf40898342036c1e680231cf600d41e38f97079e3e741dd8f95255e0f7c9848f6b0092006403683a10992514c7cc832b0dca1c9c5b34023879a036c1e38f9707763e540448f4d004603d41a38f9307be4c2400c83a080fb01f41f183a0868f036c1e680231e9a0f3c1e680db1f3a0f1c7cb806318b63e6c1dd8f950a7a03d416083551f32124c95f8f6b1ad60de488e83470ed103d606d83cd078e3e5c1e78f9d1f3614fc29e806318b60eec7ca84c9099e13442888f9901ea0f7c1f1843481eb0f3406d8c5b00c63e647cd80f51f26013c249860102fa12846b5802d06f244744df8769011a50ea300cf9b1f32316c03180f5086b3e4c249818501f235ac7bf802d06f2076488e934525cd03d69b7946126124f8c07a81848047036c1e68f4d078e3e5c0318c5b079e3e741dd8f95004612ec26484cf1f3210d48748fa10c063e6c232843707a60f7c7c98587009e124c9818356886b17ec1f0843480470f3c1e680db1f3a14640a785170d8e008c354863b0d09008e1e680db07763e541e78f9d18b6018c1e38f970582145c36383310d7217141d28023167a10fa1aad475127d02261e680db078e3e5c0318c5b079e3e741dd8f95034a163c0448f99099224fc160855b28ea183c29e91250a2d02261e680db0c020d54044849123be3e4c3ccc4931f351bf6267827c86ab036c1e683bb1f2a0f3c7ce8c5b00c60f1c7cb858f0f320d541e680db0df91e6606d83cd0f321bf637e8bb68f33021c1dd83cd01b63e541e38f970f7a078c2c781a506620f3c7ce87990d52171432891690ae2145c30492828f33018c62d90e90f311ef686982028f333e8437ec4651f3518061e680db0b1e06941dd8f950662018c62d86010c062edc7d085710b821714874408981b60f346b5802d0112073477687df01661c4c38d87110dd61124004805e8113163c1e683c701b63e5c0318c5b079e3e741dd8f9501120d562da85fd0bf60d542e285c928f215560e4918d00a208621aac5fb0bfa163c0d283310c5615c459e86b90cb21ef421885168113036c1e680891ad50d1e3948b6681130f3406d8f9b078e3e5c1dd8f9517be3bb40448f9281b7036c8bb408986f2077404440db97e20f1c1c492b31cfd022601b911714ed01865ef83df068e003c00892c306cd0036060832b006a01341bc84930f3215542a983550ed21bf4376800d01b602240304799818200d4026849308922f8c3cc4c1d87be0d9a605c32b009a124c006879908912fde2c1834897e30f1c5b58ef104de3ebc13186431f012f8e37e86ed01b602340304be18c162f36264845c976f16042c18fa0973b0964135826f1cf12e665cc825704d23e425cccea504a23a1a5c4c62f220904b608582eb02592e1636991c096e3508c87b4b3d8d8e17ec59e43618ab20d825b7cb6f124608c45134b6f845a08bc4a74b6d87620edc8294b6b8b060e241a14b55824203820c1c31106262d546808183254231820c1cc1d16aa34040bf818302e205e4125864318d92d9e106937c96af15a422e4b55983a0c44189826f04b22fc492d8c60963b14c49144a7b8c22091a0afc38f0c9e043c9018a7b0f62057c3bf83da857b042c15e42ff832a0bfa557cbdd03ae) (ReplayFast.packedGroup 6 0x222c0c3808d0dce0e3c44b91fd1102224c09683370e06388471486fb06f202ea6f3c32f0662179421883f09ae7036c85b42c3911e2244196832f06620ccc161888a973b143c0c04b99a78e225243bc32d06621fcc44747b1973a2e62144c28903911dfe1988333110647f445640dba626036a3bbc6d324f51dd66f38e5c83030cc419992f281c7038c284850311bd038e41984fb1071036e07185e701b5038e653889110160cc419980db111e100c0c0889b01c622048fe8897071e1dd4373808d1ae51dd6653889101b6060444d80e31102223c199833123fa225c1c7880b080600941968017065e026c8fc82db02fa224c35484a7112a110c81b906f066e10cc44546e7865a0cbc1988e391c62388c219888b06e238f2071c1811136329c44880db01c61b9c450880b111e100c729877510560c0c2a347758866222c447880b004a0cb400b8121011a026c9dd88928dcf038c0c0889b1016329c448888f01b6009400b83310c9a3154415809b030e023428582eb025a38fc37f838f0e76476492a889681c7060444d880b194e224444780db065a0cbc1988333021e228407181871056377c9df88971126222c1c782c3866e40a41a68c171129043e405888f0806009419680170662394c28a850f086620ac04d88971126222c046838f066e388a071c4e30612329c4488403014214ac197833106661934087882b011a042c17582c3025a079c37f87030e761eb437386fb2406038c05d889723b2085c27086a9094e22540728877036e4efc422805d1115043e27183090daa329c4488403014214ac19783331bbe225c1c79203021e1ec43da870d0efe038c1ec91150866222c250834d112904b6046812c8d271dd43bb87790f8a1a4c1ed4181994e223c29a80db065a0cc40c08e41226135ce0f793f9105506066b980db062a009400b809b029a051c09d80ff020606040be938c9ae714d4653889101b635cc720c5af086d35ce405888f0806009400b833124fe225c1f9882b01363922686c3f3112d1f5e19984ad292622520afc0d90c3a04aa06dc89f1016329c44885db081e223c06d889b0876063c3608d0d02be22842e684ff0fad057e65388910666431491a88971102139c0af4d0d911e009419680170662136604d913081b7223c4058891113e0cc419980db1a1a35cc44b86550a1e1362686c88f1122227c196833111421aec2e68d0d1bbe396c44b838f20793436447880b004a005c19883331056026c285808d23ee3904440838f1a19396e44f85cd0d76202c448840f01420cc46ef88970c960e3c27991e10ef61eec83f889308f619aa729c88f1016009400b833123d24a74415809b112e0234a1240db830e20ac8eb88a101b6225c6efc51107e535ce4058025065a005c1988333233e224c28a888f013620ac1c7808d1c7638f42318e22994f17c46534d119102192c686d1fd112d329e1978331015a0fe2327c54702c6193c549ccd11526329c685832d066633ca685c56d0aba1892680c32f066217941fc4cf3a1224144237909c99cb0cbc1998c1699a30ccc25784ab292623a265fc32d0666424482884711da5329e36486890d5617fc36486890d56195c1b680250ad60cbc198843707f202b49704a9387e62a4c47984ed11812a4e1f984f909ca22f2418c5e507e1193e2a381631072193c27c882e8c9f20e4257832d20a20cdc417454782c60cbc62a8547251220d22a3c64f105a1b54012832d002e0cbc198819b0a8e10c4417809b10620cdc1a68e21205e0ee4814464f8daa50721f9c11724a9058e4198163022e236c08a888702ee042465388df07e6224c40c86c50322193c65f88c9081a2a4c45c4cbf865e0cc41fc85f10bca326e434822911c10fce912816302ee329c46f811711b60cbc1988c9b07e6232493f88b8993723840b181771032329c1978331087608a464d4ca7903245b4449823118aa2382652c0ad2155326e855886882c7058c4718c9b05de2e144494c9b99364a0446f4c9b82c6238c92a88db065a0cc427490231fee22e243dc26b1de9058e92a88db0ada009c64d887b04860bf4443864f04720ccc5c281932926224ca2e88d9053a0b8446f862702c61eca64dc6c70ada009c8db922b04893256996912d01a2437a648c2a70c5e0a540b6913a991b0ab48e64c79a186494a636c19324e131966ef8f1e98c314244e742bf8c9a0afa5dbcbb71479316ea49912d236d298e531826b1731298e5318e7304aa398a531c25304da3bea21ac43514c608844a14c57a8ea11724fbca17044a27da4fcc9f91229315636a9196989b28041128a2298870be48e14c3d823a4fda613d0412112121c7614bf1831613ac3e542cb8b8e0b2c0fd4be389fe13e4526406d9ae601b24fcca19044a27e241fc8430ffa089441f4bdf8afe29ca5dbc5f508a608c448a4b3d8c161892577ced71cde09647414993932608ac5774947845a251a4d4c22d045625aa229c94308a62862484c909044a26a256ec6d123cd03c607888ae95ab0c141044ad18c16117253ac6210c4615c2539c03f240e0cfa534c4230e01290e4c08a43149529969218a651d2a11ec7524a6588fa11fc8014a4384562b724eec22f046228724dfc0f10945253635582168d9b1b3464649319f9211947e847eb9d6611dc75747bd8f7a3b5423d8eda8f7b11f4243909e8f3f)) (q (ReplayFast.packedGroup 6 0x190c155905504864fb202fc32d036a3c7414d82771ffa017c71492090296057601280170135017e19681b51b4200c40ff81cd02ba0cbc816804d066240e4059806f011e1bc4374805e83ff0cb40da8da103fe077478e41ff90920576197832d03fe06d4198903902ba0eec7148b6d1b82009400b809b02a205347fe8ead04d235220ffc489101a0cb40da8da1066240e42448025002e02e405990411c52026c0ff8ca710c2502411482ff116507fe4538437071e377c45641b5891206d40ff80db0146218440686930452211c8ff88b283ff06d424488a5036a122428a882d05860b8c0ff888285870b0c012832d002e0cc429d41ff836a122428a82c3062e009400b880d013607fca0445158a2a0c5c0da8489066218e48eb88ad11621b140c884e70a721efc3d6864f110648d42ee464fa406229c65385dda812203228ac2c30df607340da8489116a1774327877f115a0b941f984e30a29193e0da8489116a177416186fb039a13cc1778515865a0cc41998f0f201e405c80e857f0a2a053453984711d3d177616181b5091200941968017066220b4178853ba01e026c28a42c3836a122445281b509121774416832d066214ec3278e5505863cbc1da8de48c9f0ec41e58e3c858715fc0da84890bba20b437d81cd14e6053c2b6855d097e0b0a29dc14b02a222a429d8cbe8bbb009400b833102421c0c2ee809b0c9d1c0e09086fb039a06d4244856d004e157401280170666203404d80b31bca393c2bf8a7308e21d9c96f8dd48df706d4244884704562032349c22b0442036c430464f9b5e0ed469345dd891206d4452431d879a38f213bc2df06320c7405142338aee1b9a0dac277065e0cb46a485dd0466161c32783731ab606d438f8713260d193e1198587065a0cbc6a4857f0bba0cc482e864f065a0cbc6a48cbb1b5212242b680270aba1594321864520da09641358fa32012090c12282ab059216d42fd947884671774196832f091215742b2833106661a4c0f185b50c8617d40ae86fb06e6417411992fa8df70cc41998dbb1b5e50e46e246e78b760ecc2e84693865a0cbc6a4857f0bba0cc4349837303ba4174327cfd304c60994125825d1d6e41b47d1900926760b1415a864f1eed1a4e196832f1a9215fc2ee83311b5e360c0ed826304ca092c12e8d391b8a35b46c9933b058a0ad46b2864fa2ca06aa13bc32f065a007c2b282751a92193c13b81c90396078c06d829d1b0509de197832d0ada09d401382431a92193c6b6827704b2190c6e2464f865e0dcc2b68275004e090c7d1864f04ee0964321906c8c9f0cbc1b98275003e15940e481cb03c6036c14e8fd284ef0cbc32783731f463f4c13b8f608c9f0cb41978d6d1b0609dc6ad45dd806600fc6a645478aee4332244c489039a151c06d91b90b0f3b8c0e793d48a8f12242a385af045a208a2a3c4890a8e08ac110856b81b621922a3c489004a0cb400b8331045608bc11080db014621cc17f809b105249d40468e29076638f229dc33106660ec423490768a6f17742ed851d90ca329c45b4515a7e6386a260d101067d12262d98488894f1aa434f8646891316bc42a9313014608c43ff43d181d60ab48df41b58b0e06d2161c32d066646cc82a810f9dae11c484a40bb8d521a12051c0db1006009c00f8025002e223405188a1101602ec161810f07a222446808703085e05dc0b7817d1116129c2448892894f0cc419993948913028c450889b0fae138c373818f0a6e1f0c3ce833709820cbc19988970a3214740a9851501ae1aa424484a70886225228ec51901460c0c45045158146469445044c189c60cc4199861b0cea1a0424784e101ae4c621e8c80b021e226c373818f0586138c05d80a31142036c42f856d004e0f4444b9227071e48bc3bd877911021ebc3df853b0a6e1a3c3e4882b05fa224c121862f17310f4606d80250ad60cc419991fd23e1043e16180a31142379c0878890858721dc05dc80b004a005c04d88930662028c4508639112e0c0c090808701b6217c04f82c30a2a226c0c786e707a2224405d8703085e222a05dc0db10be027c19880a3114218e444b812106060b0c28a889b031e1b9c27687d70a6e1f1437d80bb00ba16c442243d189da489c1c7877b0ef21a4c3d787bf07a214ec29b84630d1e1302161c4ed0146228436480db10be151c32786891136222c32b86e710622204217922f1121028e44780a30a3a187444940a38586226c051882b09c613a4686488f8586226c40586e787f6108c206889f0e06224228ec2c311361af4051882b0a3a036c42f88930dce0fcc44b880b031e08a429d889f0f7e1f043bc87bb0cda0b7c549888b111e489c418842f11211b9e161889b0d7a147433283310666202c0c7853b0f821eec33686e70a2d2e662548b9890630cc4381927f11211c0e197833110611b9e8fe82e911010b0e051882b1bbe225c0cb888f11261b9c6f38891071e152416146e7911e227c2e688930cca15b42ae832d0666189484c451d86620ccc3268d1089b3140c0c586bd0952463c91f85388147028c44d818b0d7a223c28581210cca0094196801706620ccc405809b08321fcc29d851d0f8247f48a1812d1101028e4478121004a0cb400b83311ae6227c26c80db10be379c44880a3111e142c0908025065a005c197833106660fec219880b0136) (ReplayFast.packedGroup 6 0x16cc051822d10950cc6196833307aa1dec17e88f90b9a23da17ec3310666110c1c7870308fa3af20aec09f0ada1574196833302ba05348eb881b11710b8e171815d82ba027a171c09f02a214e425f88e9013e138c2b680270a2a0b8c121887d09860b84176888905fa20d2171c6c7013e0ab431784c70c8e20d434082e28a2b23a4271856d004e0cc419988ef05de130c43e91b7048a47f428d84c7829a051c64644c3898e232c3e5829d115610148ea44bf813e0cb419984bf02ba0534685939711b112fe04f8025002e475c04d4495926211ec2318fe88893461424980c30c0a31dc224432f91b23344455431d86fe3632186c22d01450c261598102813f1524197809e8587082410182f503f504b61188514813f027c2a488c1095a22942d785b3118a21241178810813f1524197830d0a920cbc45c82c30a9204b49df832f118e0c7411b8811118a14dc35d809f117a192c294849109c6147c30e91b7106221e416f86270d3a460204fc09f0a520cc419991fd1bbe22144178309021619340c391b724a221e204fc0a1013e1472197c32d065e0ccc24a856b0e060eec3cc8e26892b0cbc199849509860ed472884931c6d0b0e2a4812d277e0c7411b84e323ae1b2c5ce94010e1a12fc161881d102a0e3c4228702897f152419683330f7e12fc466870b11910b0e8eb8491065a0ccc046869310661a0416144bf8a920c7419683310f7e0e3c46d876d0d0212fc1288c648e1b14a44628811117a20bc45c88b7030e043405091b710f20c2c072870d0f6a1fd4442823101461f5e17b8b84825b152409688a50f5f12ac45c412d8a9204b440c84ab10191e662498e208ef7235c2e688d48e070cb4197833106661eba2b5c3cd07661efa24ac32d065e0ccc8268493206104b62a48491065a0cbc24a812d0ef615ac3bf84ab1192379c3eb87990926512c47187030b9a0ed481847d7a3ae1f5a3ccc491065a0ccc47188e10e061734401477f915220b445391d71bce20a445a456b865a0ccc3df856b1c4e1dfc1d98799115115ae3df832d065e15aa3bdc4950a920cb4197808d0f7e1dec3bf856b892615aa3bfc32d065e0ccc71983711c4d1dee4538ca71bce218411488b28e17110c71383b30f3104b625d8b9d1bbe1f5c04687bf025a12ac4648ca71bce326a096c08d030e138c09644958a92138c19883330ef612ec8fe8b9d1bbe1f5c0c3808d0f7e1254096c77f115222d4175864d025a1db441d87050c360ecc3f78670892b02340c380a10a520cbc19984ab069a221c4718e33177a042c09684950e151f5e41684ab10651dee2a48491063a15b42ae832d06661f5c3498823071e1dec40588a9105a475c0a7881b8c4a4e5a405c32f066212ac1a68833029e095c75a47d7865a0cbc04687bf071e22b41a6856b9c420ecc71b430d860e0c342b547bf865e0cc41998e31092638ea2a4cce5065a0cc419988d9105623a43df88351bbe065c8eb88e511761f5c6f38549119622ac1c78337206e1194685903e8faf475c47788bb065a0ccc40588ec8f7f20ac47488d90fae22ac3df881b1176023419b883a85870b0c9cb483b865a0ccc7098e270586119c6e747d7a77e23b43eb881a905723643fdc4af115614543e5c5af0b6623b4116884c8f7f0b7c3e5478391fe12a447143d7814606444708783082e1efc3bc87ad0ff620ac46491e307ad20ae6538aea8ff70e3c4648ca710d208a440c46939056475c41984ab033620b42a48b850ff61a4c41d482b865a0cc4199882b107a238c6ef84ab11f2231c45a84430da2500446b838f206e38ec422c3cd098520ae415882f10632e1405188b90c3a377c68582ef1c3d20ae25f8b8505de028a414c32d066612ac40588b29047236c25588ac90171734685909890070ed48264703865a0cc419984c30b9a512c71d83cd206d130e1978331066641e4249905e897f12fc26183b50e051f5e114823101b621aa3e5c2ed0a711db619683330eda389c2328e2e863b0c7410442e38242138c198833311b223a466888ab170a028c3e582e3111247f428c47cb970a028c36284c711961f5c3e588e5021a2fc420585af11d91f2e0c58331066647f4444810b0f960ffc45d47d7865a0ccc233847d1ff51ebe81b849320511dee197833106663c8c2498f2c8e070cb419783331ff61bee2498ff4898f206c653822510d5130e19783331c2a124c70c44bf865e0cc41999005092640321ebc4c709861a5c24983d6863b339425f856d004e157416188d9063a18943818243055a1bea381c7030ef609bc3d7431d8cfe1a0425f88d90ada009c18e87af04860ab43e2c62f0c8d0c7625f88d9058622e42b68027065a0cc4632826f04ca1c0c18e8fc48f87077497347af865e0ccc7d884931f491dee19783331de6124c7774703865e0ccc74084931cf91bee1978333180a03ac46c81010336066440c88df014612b411888a90b5e238225fc027065a005c19984bf26e64e5a25fc56d0aba12fa0bdc17b0d711bc608a82d4889f1f741d990d5089d1a4e11880a28c9f14a4293844c8bbb15fc994453b84d609a476b432b86563f2a29ccb85014507fe93a81ff20720eec7144515a626028a244d0f91f050c7615682428587009c00b937284ef009400b910683ff0ecc18e41b5806215e497b81aa80bf0cb40da8f1d03fe15b4013805f1f96))) (q (q (ReplayFast.packedGroup 6 0x4d7a402c5a90b3e15c2401c11f0cc2137422d82d890031b1c3e2427184e249723ffcf1304b63baa3fec0ab00511fee086916b27564eb23fcd38507ea51da3f7c3bf285502560598031012a1f7a3e5c58f034a160432090e90e7a1efe2e385708f5f00bc03247998b22501200bc01714e91e0e00b925681eb005c07a404f802e013a3c0c01711a11dfe00b91688ef7005c919476d802e518a387c01728ad18ae00b862a8227005c089470d802e4802385c01728f51c0e00b90ac8df3005c9204085802e0212378c01726ad1a7600b924e8d27005c945468f802e483a346c017230d178e00b85e28ce7005c8724671802e1a3232ac01722c5194600b865081df005c07745df802e431a014c017005115c600b85708bab0bc49d6921106a90ce621683392801162e33385d28adb0844101417b8c3a13ec336417982f205ea13bc47704ed15ae16f8a628acb0fec2ea4399876a0e622aec5631625152601f93068a7342c4933435b83360d6a06dc4ad01b5046e9808aae80cf046c03340618706018229bc00117d514760008c9c8a3700045c845158002338a279c00118bd13c60008c4889bf000460a44c780022f0a262c00119cd130e0008cc4897b000466e4499800233aa22fc0011969102e0008cde87b3005c105809d23750e3619a944086b7501c9b04169861605a2190c507269d0aee23f8ecc857345ec9d142af9f3e00346fa42998daa4e3a13dc2ab052109e60008c80843b03b4034409d813a0d6c10e83d9093210ea04ec35b04f6027420582b9081a1264410409d84f6117c1ad82bb035206940d39293226608543fe86b10bb21a8c3558821013a05dc14c82dd055e1b044048191100e2014292832104f20e34412829d23aa13ec40b438d86061fe414e91d509fa205a13cc30b035206940d38f8b1ee209e47aa4321834e0e3215dc2bb04f6117c1ad81a9034a069c94982150d461aac0bb816f05ba0f744208843064249ec18088270e02215a1eec2b327ad0aee13d845f06b608c40d382b90932214c15d838d85be080215dc0a1031e06940d39293042a1ac42ec86ab02ee05f414c887f27ba1b1418387b323aa1d34271878107ba0f6c1a5838d094a137c47588f50c4e039425e42b9843a06940d3913311a509ee1ec835b08be213c24c88fb2526207c3518231055e226213cc2b9057609e413d870e893306940d3913288bf0d6c0d281a722664c4c22f88210456227222fc22d08bd102e1ec835b043a1264205881e89330f641ad821d0846103c46744539de23c0c1268e6c8817102c40943f38c9a13cc1c791f2843b02b42f8821c803f189c00f43d986b64a4c1ec86a3232e4fac0d392da86b70d6c1ecd3ff27d50d6e1ec835b10de0fcc2718c5486b70fcc27183d908a6218c27f84e710ea21b4364835a88a70fcc181849910e90fce1f9885b07ae0b7c181887510021934989885d0d7e063422987490f7619b430e8866897f409478882591f1d126627f886288a74c4c42e82ef035206943f3829b053a0a4442c43f38352069c17c86f087b321c4989885d046220021ebc1a704010f56158914086ab19cc3478670866717c49f3433180f23efa197cb0915422c3c58380231519043e8d990a1272e043a196cabd15022afc562802315290b8e6d482a185c60a841bd83711b4d0c367df91c685fb005c32d865f21590b8e1508d9906ea3672150c37907020dfc815427788f61194825422788ee11d4230904e83a313c428484fd16d106061aa822682c7138426d86550a41057652189dd128e2462096c45313522eda071c57b067d036e2ef8498814718bc14b405f8cae0bec8d24027a70e390c81f83bb1c5d007e00f858b098900967fb901320020ec4811401f88864ef200bc05f19ca005c00f802701b60094a3e88df0146038c47f40a381b60094a3e88df003e20e40138017030223cc27880a281c7038c05140db81b612a425688a90b66212c2d78819045e238206dc8d9004a1feca3e88e881470384012832d0666429475784672095007e0129281003e0cbc2d988e907e6239446c84e5013e21f4426829f01b60ac405185af045a23b206dc025065a0ccc7f384631f99027e15690b4803f009494083f3024215b4013801f02c6027c97f91b6803f00941968333095212ac47988b1088616cc428801f055a2e248dc80db054242fc7f3401f90a2009400f8565066607240968f3f1eca074c6de412d865a0ccc23a8f1b1eba074c6cf409f804a4a04090801f0aca237c0b184ad115216cc0e48303004a4a0446f84ad115216bc45c802507e6236c94088df0f0613a425688a90b66212c47083d70b9a3d9c1588f4503a23fc2012c025013e04b44588cd111bd04b6672809f05c612a425688a8813f009404f85af11fa16cc0968850813f16bc67282e30952027c470412da6260c3204fc12d0b664c4c18687fe804b05749df809f02ba379c67282e3004a005c13b809b1bbe208c19888a511520bf44534331866233943d782e28663339417184ab02ba1b546f3809f010e009400b809b02a2051c6ef91e72446208c464881907f6028c1c780a1069a063438183d906fe1be20aec09f004a005c04d8ce505c60cc40ae809f024205346ef882307aa12ac17e877e87ab238409688188663057467282e3013e009400b809b02a205346ef91d715ba10b419888e1170a) (ReplayFast.packedGroup 6 0x7740ed8d5485930b24120408181020e824a3c3ad1b35238e4718d5d039e353a498cd8303ba3c12411c8230e0524be3558688924f18342f148ff835a0714414cbdd105104f68a4813c9187230c60044f991fe266c27c899c91ff13f49ef41af945206bc536483b90764a342b848fd86220612272c3d7002e1a121bdc04110590dd627289ea86d7015c076836a835f06bc545436f86de0dd41bd8f1491f70c4c2b886330c2203ca47cc465181523de7028fda91df23bc6f048f5942e0a7450448f3945a28ac2548a2e91df0eec80d489786fa3c5a43ec89710fa099476446d781fa0852098c85f00da0dfc098419983321b5a476c63323f523ae0be8287043523a68f690e091cb126c35c45cb8b9615c2418c83103c9238e0ee81d71dc909f6864827d2325196e32f865b100922c62bd857f286a3d2216ec2dd0cb622c2470c8a71db1237e03c83f89063163c41848db9a4e503471a48d9876241fa46bc21103c9235635886a30c8d234e32d865f0f0123469a9865486df3c741b78f26919f033443446618cc24e62466c0bf06d107560f081d51ab5232e42681c291934b8c121467f8cf219fa463c6330d71231602881c884b73c24774825b1cc904f609e87f291831b1c41743558f760d5245ec5e70416027418a86cf0c561ae245dc829039122e62418846916f211c24391a88c6b2c7431a857090bf2bbc42f93c31e8522d62438e5889d3103456343ab875613942748982916705f40b781049163197c2b8467f8cfe1ae2456d15f1d7d22ae6e78dd707663742454c487090a4142453c47d08fe11e482c48a58f320d9a319c6370c6615c244fd147113d22862e286b8913f10649c8489d8f7a414a44dd11f182d226606391308a33031c0ff42898b2e0a220b1c1630a311dee3638684828f07243bd80ef030904ee0a3813b0309225e43e8e6c912b064c3ca48939f8209bc7444891862a08442c7888c90db21b480a488fa00e36441b98ff8911b18ac32a488b84ce3c4a444c0c90051221e2c28b3c910b194434148838bbe43ea440c6a10d6217fa43fc5bb25e921f613182671e7521e6497821f129521de885858a8de715e42be8eda816f02dc01b86f30dcb00dc37248759e6a422412c8fac90e74c4c0c04871923e244c256891a90df249c4a0821f122521b61378e9a90d709bc81048698c22090a433c5c5074d135e26b817885a70b4c0fd486586220bf435c486385621b4c32348618d721a0c188830490bf2bbc13782571f6d047608e8263049639fa08ece8d04ae3e0208cc11d023200a242ec37d03ba1fba42dcd9306e6402242cc31301d606123ffc2ab24911ec63d887ff1ccd15761b1855d265d07e60fc811d24290b16162912c90af11d425848558d964812429c49b0996133435c80bf289d21460cd810181da0402427c57f2769213602a80510309212e2bd91c8909320b409981848f670a743d94847908e212476884811d552126234846b1d65211ea168ed8908b01fc0c2480784224eca3dfc30f192220bc30887be817f02fc40347cb817e1f2a3ccc0bf0f311d0605f8740908702fc62b4841817e31b241fc0bf14f5150605f8540907b02fca18483b817e51ca41cc0bf1ffd044e05f8112906b02fc9f24833817e51d239ec0bf0e7920c605f8dfc905f02fca3c482d817e4dc2415c0bf26dd184605f8610819f02fc0674829817e4662338c0bf0ce1209e05f91608cab02fc32a4825817e43a2411c0bf224d208605f90dc903b02fc86d40c5817e031235cc0bf0d71061605f81848f43064c3d047c38c56191a3aec0bf100e0d9a0dac5f7036914ce88590fe8a63158c2ad85b4836700c40e992ce817f207405f4173879a50aa05fc0bf0c864c9a05fc173017e30c4647826917fe34145d081b30a5a4acc658452d88c60c861bf8bde836702fc0ee8c30817f14b4643817308ca14b419080bf0a622e1c2998c7d03664c6c5b58c7f176a320c24980b512f514ce2968b8706fe4ddc3ae86ed181200c42988533104230dc8de87c318fd2086018804b03a60192297c1e3261514b613581731042303c2968b7b26ee1d643d3875d0dda0dfc019846f0a5e4614608482184d609b49598bda82e705cc60d8cfb04d6321240fc6430209207640e93228a5f06b4025852f00c920761909245017d206e2c6836a836b07740da481985620c12356c58f0b691a96274899e8a5f14bc5bd81cf16f914be0eb81dd18050eae4be84fb13190c8627186ad0d4a0c8434483aa86430c8418183aa8a5b321c610826b1a0913b656684e915a50eae1d5852d0a5e13b459d8b4309de2cc2276c4ed09f6139459f44ed966613a459743b989d6140c59f4321875614bc19083b909fa50ca1dcc9cd09ca27221d5c4ed07720eac3b0881919ae0ec4655481987920edc64c43ab87560f0c1db8cc68757335c1d58ce8877320645e983b919ad20661e783b7178113b6297853322964cac2768cab079e2eea276c3c907962f4a190c52d0a5e0c844f089cf09da27a2190c52d0a5e4cf41908b30902f17c42998315131519b630e85090cd92056676826f1d09204e27f91d4901308941158a008b1316242c18385259a0d9a1eec3dd2626027410588089023377470882591be520361378e768ff718b432344f789ee1fea404c80d107e087c404480d813a082c110883e9017177c07f480780ae)) (q (ReplayFast.packedGroup 6 0x282c25585c91a9228dc13280269047166c2d288a883ab0754274c5af22ed07562cd85a503321b541ee832309d206b40798bdd0bf6225c31d87cb0e7a219432a8555104607540b7854504062fb4100482389d203cc2fd83dd0b36225c31d8865033206b45ee87cb0aaa1b5439e88e70e0513a61ee88230bf613a418a804f1741216e437885a89d306644118431064616bc9c183ed124e06644118431122613a2493c3a110b513a66c18fcb1fa60dcc27448238532066224ac49528d9066608188b3186a06642c785a5104603cc0e285fb2312293c44b41d587ba07048c44199820616bc2d2912107ba166c2d288a90206208c2d78199186a45d40ea83a111ea249c4fb801b01920da46a482e30bf60994125898293ef16bc4f58369167e003ca0a49eb8b5e23d42d286cf07ba352417185fb04ca092c434898396fa3eda493c5af0b361694454832691e73bb41278f2090e321c4132824f1a8121c66bb824b1aa50c9e52388f283ab166c36788711f963fb40ea8f050bf60c9c5b648718742166c2d288a90b5e22cc870819910e223cc4c18c4c86573dfc77f82591fa107560ea8d831ea2012c19541d583aa27aa079c5a507ba166c3678c71110217fc8c680f3124e191a44bc6cf07ba129c323882f01ea2eec0e243278306169436783dd0bea1cf4193870286573f2c7f68fdd065602e444b4913968228a46bd4327830618ec52785c11ede0c9c2278fd890b727dc489472b90b63ff2274cfcb1fda25ec7828b7b17be1cac9e543ff87fe13a2395c3b307923f647f5914b253e132439541e183b607846a545cf8aee173c19f4bbb83e6155243bc57910ee06aa5dbd45907d90d1e9bf8347123d2dee7e5942b1e09285e1dd8fd690772dec41246639226285c1188a308c6b171c331445181da18d441d86b108a251225dac0451059282e505829d1439293e0d38b7c948f260c52784ab1491260e25684af148d208e1ee86cf236e18bc323933b0c1a208a454c3dd0d9e040c076913f0c5a22bc3fd81710c16260c619439d873a22a25d0c6cf0b4a166c07a8b7d0c8d2cfe2c688cc92f724c459f81e1126102ae05591ea874325ec1d08d3e852f18cc14b4a2f922610645174b9d876641f22aac58f0aa92e66079918c972320145c3c5c30b8e20925b6c183094e23545b648e7a3d6006c4734b7d8c8218ec32a873d0b7d2dee30486750b7d2db67f78489105e09bc308824301923a4224fd0ed2186127c250859727352d061bf83711af92cfe0ed8d4c955b16342da489391263bf21f8c0cd048903c6121911f01e10dd637883f083a3074427d837494e3509c569494b85c20bbc55648a7914e1faa45bc8b706d1251654e82e915d921b67c582571d351fde13594188acb21b478643c58fee15941e246018836506a1ffc60108320ffc4a246018c02252a1e2c3c520ae0f1c715492994e224a259ed3ef1e392cce6fa82591c5d2cbe82d82591f3d2c7672f8dff1bd12c4e4198804908f116c4234aefa08e2b1e12c8f96955f416412c8f9c93bb096415748b9917209ac1288fa091733c8412a8eec8f63400c23d84651ff515ae2b587b0916f45c43cc48ad8be24fc22aec1750ab9033606689dc908f22dc4238485117122ae45588ad07760f347534a93840628ec1044a8b8b9a2d7a1cfc569073d29ee9ba8569179929d68d6830491fb446430680d181a2033447e8240874b17041d2496990fa183408e48a185ea4b4a2e0c5c111411036206896890cf219c9b2882e94e7132422c440da28e25ac2068b28873b0e7420c8417124129be41788ba947707bc18248c7a35a091241dd1db10750c4e18988c6840b31e493541c183e60702051c185041e028a041c083040925a64b48b27081e2d02467c469212922a651e8915084628ea0e0c1c10ae116669c28599057115760b68152875f158c2ae40b7875e02da432c6cf10c91e0e1bc92e689171424245466d85e619b20bdc6bd02f5044e0c981128a0311fc454417f82fe233a194c57906510ee628083b88d274a4c3c1404f8ab2013a339c3dd0d250b261ee867283f31854164418b831644e2052c0a503f1196601f927680cf19640334a6d899215641d280210ab611724fcc3dd0ae120a60d6882893c314a4928415f85e6057a227c577089d034e06994829287064c53744e9928613a456749b1a6fe28ea470c98b1362278221ac43513f11bbe134826b1d250f0637790531cae0f0484348a788ea23823f5ca6d114e1faa536d05120aa121475645cb87ba172a470c47b11c1298e8299041078641424fec72113f92986888820293fb27f450e487d90fa4a3a4fec919044a27f2437c86f044208ac5304a4384d6095477b40ef852a4f3c0774a41840646b40fd48b988da22e48274a2d9b020774781470da79e1c322e7c7230b9d28a61bc8fc2941326c44f7850513c1280617d81fa93d73d440eb8d8293bb03440c249d193a20f241e58bce93a3341c1e68bc881b7291c5208a0b01b627f24e6c6cf0c8d27266bd83cd1b0d26c6283850b16bd19be35f866e8b97178c2e549a987ae1c3c32191a4933f267c69183b31a51267e1e683b51b6122de8d488b7235e211a4c5c53524e6262a4c6c9b128a1262e0cf84fb09fa27424c1c77f0bc61ae231ac6350d7125f6387882692f70e846a181d71db91a2636486888a670ecc29943a1839e) (ReplayFast.packedGroup 6 0x51c229ccbbd21c614e2144c1e3051131e669882d306f20dfc81483bb1c4131de873894281ef0a9c07b4c6d870e4c223bdc76d0ef5318601c9343244124be351892e98bf42148434c1d8b1a0e1c60e4c578bfa17ec4674be1819e2f8262ac0d913712bee57d90a704112bee982820886172bec4a8840f15e10c1e1858307150131367df9109232d04a60c3808d025131265a6886d07962cf261bc3b720712f6e5ed8f0a859f184416786b89863346c0068d74903b04d440e4c2d8d461aac3424bbd977a4f6a610c0cb2531306e32b86cb0d09303e2df867510491e663cc8368945731940ee82d29357303c17689aa933f11946cf408581f202124c1d43f1e310b4e4cf898281b7036c515417980fe05e42e382d2902b20547dd8f4904ae3b6a458c8b122b130562c2912081b7036c5244085808e0212608c0ad1681303e9fd89b2859b0b34066425584aa09441358d76981730fc1714c09879217725c0cdb91a9609646b748d980c6060c1bf8b8089a33b9c1068ee088a70f2446c411d823a114a040c4d1010123be4778e1c97b335d46a882591b8d29c68418f3104b23ea2436cfb3213a09647a0425390da3bc41298f0c9297252c5384947928e368a4c1cda31b360eec690489ba4b2226a45cc1b724a513b645c898286eb0d641ba43b989da13fc1dc486997b221a2602d189118a085a5ffc11d1cda09347784b699fa209647bf4b4d9cb237ec12c8de4945b1494294852b169907860f08a2c95d303ac8e24aa9a3da46224f0cdb9016639322a0c0170c5615021dcc4ed09ce2ba20e8c3b903a1277e0c9880a924f053449348f985d62aa2470c24b1f79224e12f93391f0d1b36934825e87730ee45b442f785ee1b32027c3dd009d22260d48888828f06940a348918c0623e213ec55b04f91efe0d28890827b1b4c3df4139827204f2424c0411091222e18589e086df0dbc9c544e58d8e13920e8c9df03a22382377c05903c9168e2d185708abb15748e246718d1a0862130c1ad17ba19c212fc6ef17fe097c4458e6684bf098412f8e728ddf224c3778f0904da399206ac1ef01a9300e21d840110f92ffe131825d04ca3a92435c1ef03010336066823e8a7721ac29d93c51cdd2da69ec8b6897e3026c03a8073104121ae74f886b1e1d2dbe68c8d1704de34aa4d3c21123d5265e11889a693032604203896e882f4d7420b499396de264c52e44739da64274239909089df06e434e43f5a8ee0fd44cb43ab875613ba5f6cf5309263d5a5f5cc2d0ac632b25edce9504de400a577caef1e312f66188823e97a707c45144bcf9ada29fe7cd83731f4524ce16492b6881b29fc49942c9a2f61032056d45f015202b41b2423d859208f4514440d881a51dc2ab93a0979b0f744054bc9861e06025e1cda504b235aa5e0c16f0a892da65a184f516d12ef60eb81cf1a952eee2009358974337142378dba80b7016c014486d90da09a41288e7e94530f6410a44ef92fe26442778988882f28a4859841b082e256a5b6c40d270927ae04c880a919f20cc467489fa2a2086a3d8d3f513d61ec2331c663113e25741168940968345ec95f8ca4956b00cc01e8d2c9567069c0dd82111119298e55d8b0d04622552523d2530301290e04b8099005128de04b809903261a3c4054997a3be43b495b497585c2265a44fc22f04562b0a206d17b28ee0b24a2d82148803103444f84008ffb072c15581c68c030f6410c42d186fe0de47c9428385060a1416881790309094e1298e6c880318044ba8401272117ce2f986b8814f029c3fe49b5936a0b9c54b49ab85c226aa514d35d21722bea505cab715f608c44a84635a6aa18d24fbc14301fd27ae3b3846308f60ed483d49bf9f560ed47004143828604dc0c249b184d209ac75945f3905217ca209c413082a2482467cf3d09962394467499b88f6118c67b49839e163e2412c90028c2b496c860861524dd0b460c282d107e10fa611f8741048203341f493d2919f20cc8ca47f78fee14242838a3e8fef2694282899a84ef09dc113c227119e12043fb48cf844e233c82a494585c22aca16bc94505de0b8455a40d5a62e035416b427799e609dc82c8463212d0b5e16b82d50c264eba26dc11709b523864f784ef13d1067e470819e92cf430412180e701fd12fe49e84be84ab354c12a8d40927b290c7a382511f7121ee49e896704aa21ea4b3cfb704a23d0a49ed0211f1a096478740d181a2090a3fbc46b209115962b287f71e7609b473645d18d1e43ea19ec33d0ba113863bf84e0926f262c6308b42924f4c1485348f5803630fa328c6510d09237e05f81850eba029c01448b5817e061403d802880b7177c02d40f383ca03ca422c07b108922a60648838912f0d8c1b2856117b1007e4b68963127a24dc4b2801f12cd17264898d830b923f2a31ac3e303090b3e167863490df01cc46f48239a72121c6e246a5916a37522e4c3731fa5140e4e48d1c88231054208891e877b298c1de83bf21350cf6391833c8333066428183cb079a3fc2281ce0f079238321a3c34713610c8e28186a4848f091c95289be83ab20d404d41999f9e3f341e78e0281e713a42cd85a507ba06640d68bdd01e617ec5be889683330664a3e8199064607542cd85a50b5e0f744119175020622cc61a819b28aa2e240628b3f0bf62df494180f525320e844f5820311ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e823f6c58d176d1f262c08a4e8383069c0e0441b8836100c58247ad9bba50ac7014779802e505a37fc90b0b62216a1edc29d126904a6050810d071e04a437f87790f5a0f6c34b87c8861b03b441a830c83ab01040a581d48b4701148e545958b5a168a251c4a3094216541b3479f806200ec69b44239582108c56147078412280410146f3857611ca22ecd3d1ce61c1c76b8edb0de63acc5fd885d03ba3b240b9942b17be37641d9810f114e3b04067d2ad099215a403e845d26ce033a383ced70de63acc1bf8d3c8de71c1c8bb83851d720e247648d3d1ce6013437983528e0f34f40ee8e728dcf2c5457a85cd162d02e6026837901710f4e1c483d28c3f077c96843818496002a05ac0b50702370a09dc7071df20fe4354949680a306b45ee911100a2015409d45459c0e0494746429582fa0a5446244bfa22247aa225c9b7132e240a206c17100822fc2106d2c525921e7a0b8c183081a1b9c03187ed0d4e05c42a2820d1842266a106c20d062a0c3c575440d8306021c373861f17ba073c206844b00c61fb4610899b11b22f7a206c40d02961fb435786b70d4e1acc1878860881b1fb420686e7097d1a1e23d8182897f021c22584be881b1b9c031830f062a083440180870c3e1a9c3f686af0d0e1032420c4750305103653e840d09f613fc2ee4803839a083418a8bc88dcf0c3c3738315041a0602373c5830b66439a106c11b0fda1adc35380870bfe1d84031861f11622e8c389871721aa1b7442088030bea2f7410686e71a0e442403b9347189d08365ee8cd3199a44240358077188e08349bd484186624b540a582009007021c30f806317461c5c36e87ed1162112c2fa88031a26096463348038dce0f242c590fd19b24b5462947ef8afe0dfc85147ed8c8630d23e2d1dd243e4792049c0390125116e44d845a8f170f7451b472d85620602109c213040514e61ee809713d511660c983dd234e27ac2ae42d982ae4714081828705620c24523819323da323406d8c01019a0b641c48add17750b668e2859f06d6064c8f68c0102061914158822306120e2c21d91970a2220f4087815c82af190c08140db81b604568e280e903260f7451b8c4281b70be464283110e5a03e442080df01ba0f643c582f907ba064c08a88b500d2029c15882b302ae200c22c80db05fa060206dd47d0c8a190c15982ad0622232c16c882712ce4f4c2ad85af0bf6439c29c827701b51e2e39682ad0f151cb639690b50f170be430a472d8326037c0fa86d987ba1be230ac1150c2a0b52303cd8904b2359a068c61101a117de47b8fe1142e381a22bc4571e7a471a153c6d3054e1f122f7d2370fd9174e4da82ed05c226b22dccfbf020514ce14681e4889b0c5463e80ad1066127a215c487109510a61e68f1687a7078c641423586da0e4205cc1dd1b85002e11a8f4f1aee012c0058faf01723bec0e78fbb0af2323c6e1435381723272114c37f0039002e11a8f4f1df6073c7dd800b0e26152453b8fa10ec23802005c3531f5608a477d8fbb0af208d47a781cf21aa1c7c388930f1f4a018495783df1f423db401f85bd26fa07ac70080070016452c1c386d90976225c2a98491089a3ec42648fb91f6e11d460443539f760d4c70083d307661d847d043d386a6380411a8f4f1df6073c3b08fa12856326c6bb43539f763bec04a8d7684533bec7dd8579046a3d3c0e782291c02003453b871b0e2e1bd436e83531f5621fc37243539df63eec11a8f4f039e08a47008a770e261d7c1068f6d255e031c7d283d306a610a46bb43698af214cc2a442299aee08d47a787611f423eec02582291f4a0dcc30342299df608d47a787611f42152438b86dd041a3db47dd8579255e3eac3738229202108d677d83691c0235dc0ee82350e3629dc7dd423586d238046bb80b31df6077437582351f4a0134a3f842986f23eda11ac78b0dea1fbc7d083691c0235dc0598efb03ba0e14a3b83d3137e3ebc7dd800d0fbe4a9c2fb81b508521c5c21585b907021cb436e82350ba60bc42f749bf8fde3e841b48e011aee3bec0308fab012a3eea3f7c3691c0235dc0598efb03ba15fc5d1871b0dd61bd43ad87ef0e4e3ebc4df8fa51933016460e49bf809a0dcca3f472786fa1c9a3f7ce011df63eac4df86e486d335dc65383690fde3e92303cefb03ba181a3f7c04d1df607747dd86078af24b421b4cca71df607741b48387070a3ebc7d087ef1f750da602c8c990b1e0da430381e31955329e64c836d194e3e9465681e30c0f4e14303939f03fa0862656cca71f4a01642c7836d06d23264655d0f703fa24ca64ccc990ad5329e1b983771f421d847d74c999f7632649598fa0993335dc7db8efb03ba32642a64c9d86ee370a047d29b011d326e1bf8fb6993300341e483b31c023ee494f8faa9923132495f4c8f87023eda5cec84d2235277e5ce909a8ca30f5c36385a10b56194240fc57718c11e06310878086070c0c95c8c8f027e02644ef809707ae177c40f4c8f86064ae404c89df012e0f5c321888293bf0c0c95c80990d1605341eb809713bd02ee35080ba8ef70f5c3bd4c8781320d225edd26d234926c64d88bda990b05341044c77a24231da641c5830d592cd6294852716691e963d28340990300dc958938098ff3d6476f82591e950a0e8c8827681a30a0c06844dda23e13749304c7da4a6) (q (ReplayFast.packedGroup 6 0x17ca430c02d119d050e016814287d300b41f44635805a18d242dc02d1151214e01688de909b00b445b484b805a212a1f8c02d07e121160168b3e8f9300b43e44843805a2e1a1d2c02d0749170601685c0908300b4537483f805a2c4a41ec02d12f919fe016867e907300b44664833805a2292416c02d117520ae01688ca904f00b444a4825805a214a410c02d11191f86016884c828f00b40a3475d805a1d7205fc02d017d1f2e01687ca8e8300b43a047db805a210a3cfc02d107d1e5e016883c8f2b00b441c4783805a20ca39ec02d0e791cae016882c8d7300b43ca46b7805a20aa359c02d2619184601686108cab00b44134617805a1952256c02d104911460168820818b00b406243ed805a1ae20c2c02d03090d3636785af21c60d34a09940f1572100c55b434d8d9e31c42d8926d069a27d439586b2869b1e0c35b94550d9e17fc87185b124da088451185b1143616bc22883ed143e0d34256906088a300b41ee85a50bc6178436785b12926114430b8a1d095e21d23c1c5af18e21bfa395c2ad03c11ade2d88c710d9e244493681e112220ab4359c8ff17791a9e01682110f9516e635380770b71069e01681a717211a9e03b81a70132220c0d380770bbe064c06e87e106c20f6406d81fa8907120c35341fb805a21140fd469380224cca309d33b0205174e8db82ad0c5e1b44a358647047616fa277c19b06da157c6c18103020a4e0c8e980e91f960dcc61f8fd288430044210441783de080200fc4170566007a21ac1b7249207c43864417803e16c420b442180422f4a20bc41702064c4c00f8421141610e40f29477068a0b8a20bc417084316cc00f4417820610d4989917b03e20f7400f925303721a3c7df81ef0ba622e492d8a0b068a108421f84171416007c21a81ef03e607346a38ad50f7e16045c08aef0a9a21d2210d25303720f748bd81f1068a1a3c0f7819b270602b43ed831d10aa0c12203c421080e2582226c4ef0d25047643e92a10239070606f804115a904b64988b7a803f10d41ee9313025a179c2d78783005a1adc989801f14321afc48a818d025a166c2d286cf086a179c1ee8c0503ce1f240f981ef01ea22f4508877f05ca28e48fa873b0e8e0c6c14d8646803f4c4c096859b0b5e169421a85e70d660f743958951038230140f981ef0e0622f4309877f2926258c4b284ab003d070621a9313025a179c2d781c107ba18bc43286cf08991cae989812d0b5e1cac21a83dd0bce1e0e31788650d9e0704226d11528d610da0e0c5a507ba166c36785e7105e1dfc2d7917b24a62d0422681c08e5700b4989822b086a04b42f3859b180a07bc54b85a507ba07cc45e877f159a1c0c30980f515061f2435b9493139a2b2c14d80228d6f4c4c3598ad312da08ac51f46b3a62610d41ee812d0bce16942cd870f117a23040f98c04886b4c4c106c20d0b6210d2357c3df112d1a1e0cd843e8b7711ec23e845c89c305dc1f184e0863b1cac0dac1b506f20dc46c541b5863a3fd205ac6871d2a02d43b08e9b1d461abc74c83ad0b76399c0da8d328d5f1a1c74a80b50b06474205acdcd1a66399c75187df0e361bd475186af1d36399c88180070af21acc05a8e9e8d67077473346af9cce07743438e9507121c5c36e871321ae3a8c73385790d5e3a5c030912f1d311abe38d86eb1cce00dc3c18e9e8d0f34cc73381dd0d0e3a7a353c48108b91a1e016837f1d461534296817307920ecc1df8e9d1b9a3a8474c80cf1d3517de1b990688bdf160c2c683850b69152616083e10a1e10da11ec1ef04790c5618a8b4908422bf218ac40f08122c32188c5f716d63f12187c2fb18350b560f782d502ee17ba0c1c389289905c62f393108237003c00c880a816f15e430f402d986a0acc0169177062a0c3c049c5af030101be079818080c70b9c49c402d805a1e7c104402d980205c497e80630d5e0c4435b86a70d660c54187811b016e00b427189d111622184090820325a615240c184750bba024c0378c12805b02dc0b892fd00c6152401683cd0d0e344c12c8c288d0f4bf46334549975a2e9c12c8bd4805b018c05b811b02e20c4418a830f116221040a783050406199496985491852304c3cb806f0faa1bd40168b768a930c3c188814f060a199497e8bdd0a92177438b86dd10b61e5c3438d1290b7317412c8cd890831abc18886b70d4e1acc18a830f10c2308c0908c8104064b4c66640b7823605c40318bdd06221adc18a867110b6210461185490afe1c4c38b90d521ae1b744e8942b06da341c5b38c4b25a6333405b912f19c12106031885b02362f741e588410bba060c5bb837f25092106420806290b7230c3cfc17118011bce2c78b988b33185c9a4449f893e1662242c3df227911b61dd90fe85771bcc15d848508da4252280ca6b144e08844a744d58fd6140445384832139044608884d516ae409a016c02d21e900be3cf8e6d005e352a1a4ca6d069200440098a7a9093076404d483b806219ee0ee81aa871f1d7c3888351071e1112265c67b260a2b4496084cb061a05bc29f843f086e179447283f88cf714f433d852084fb15a413e47e182e22122114c033045119c63f0883a8aaf0c5c37f41c38392158c0d285570ce2070a425c58116f920d6473918c8adf0c54559433d8aee0cf2051c315014509f62b7827c827b069c09e48039b7e) (ReplayFast.packedGroup 6 0x1f44492847b024219945cb8459085a1c921cfc3df093a0e7c49f4499841a2e6a22cc52b1641115e1b680610072318c67a81650ea61d7c22b8387196d115e1068b9288a731140388c9688873284214c37917150d4e9a88350865f0ed41d4876b26690cb632383dd0c550c66a458c9e86232024511822114cd01860308d1485b3525406086e083f70ecc00f406180c230ba0b2c577180d01865cf8061195e07ec5eb83cd05b2330c1b9816504190b660fd8bd700c232bc5cf857909320b640b9839903a6336c64c8c4085b32e7c0308caf06fe340a106c52b0a5201341b9835083f712640308caf041a1c4c86b827119b62e7c2bc81dd03f6330c1ef801f22960f2468784c91a0614b467c427187661e1a106cb9f006215e433d4061893201843b08bd680c32e7c295852900c2330c026820d0e261d7c1a883791a0508363ef8b9e80c32e7c24c8061012a336a0fdc03f0a5614a40ee804d06e606ac9a6835083eb114c61b9052836b277c82841afa2fe48c40cd86d128fa2094a2a41999b0e36041e38d1c82ff01341a9414382863f140cc93cb02fe380c6ee8d1d064214b423d847d1c12384452f8dca82ff27240d780b302fe15fc0b985f71fa906be77f83cd1e0d050e09687ad028602cc0d78eff1e023c1c0268428835f50ac0bfcfcf1f8615e405c41439af650ac6a1413b822e064c07686b90c6a0f9c09d4115847e4b1c120405da8fa01749df8115029e0b6209bd2d308e504561048459012e1b44626408387ba0f640f8808281d34b6c101405d80ba51f2041c5df03090176288827100ba04540c9805d07ba037c0a78083216a1be40fa8614810705340c98511041a06bc8bb80f9028621f4150807d18f2007a02ec1af041a064c288805d062e475c0bf814d029e0d1404180f9028621f415081b500fa31e44a54083810605fc1a2814f029a037c0d7851123ae064c1ee88b3020a1be40748c0b0a7a2134406843911aa20b2041c17f068a04dc0a7814d01be06bc106805d062e475c0c983dd139620e40da894b03f61be40418c7883f7475c0a7814d01be03740c980f910fa0f640fd417f8206190c8e280e9035e064c288831122f245dc6058319087203ac8f6805d062e043c2d8889b02fd0c662b391c501d2017418b851123ae1b44184884d168206020d7c319032606bc19685110622110a0d7d1d701b6017418b8319154e0acc19794550ba60cb410681930a220c4406e80df029a053c09b834501f2050c43e83d900fa20ac5f681af03f61ec218cc32f23ae036c368832d041a064c288831100ba0c5c09083dd0206041406f814d029e0d140748aa70bbe2134035831908c61bea18cd0191ff60c6470c432fa3ae174c06d805d0a22138c5478b1115460a7458b82e50c96255c0c686bf15ea0c6c337874d0dce1d142b3920315fd0cb6583805d12aa06348eb8b0f01b6174c5508731151908360c985110622475c106832d0206471414d80eb01b60cbc221c64322ee043a196c20d00ba064c06e80df029a053c1a2832d01f221f41ec8556865b017418b91d7032604841ee86f900d6036c5538ffd1c36407c18cc3cd103d08360c9820d026e21141068345029e017418e832d063213ba196c34505c60534288819301f221f403e824983fe007a106c1930a220c4402e8317020647148f680e922ee302c1438643021e05fe3f090e10872494c575405da2ee475c288926300ba088c081829b238a03ac0c9831101b6190c08788a480bb2b740c9820d020a20340c991d70a22017493180df029a0d141068593065a0c4485a8105029e110c277831d02fe036c4a5417f9a62053c18e814d11b614f428881ff079a0b046d0817f049229fa221cabb157a2b1455f8ab71586110c2e69092865b041407483dd0df222cc196853d0d5e30f4426432d98160f0455b420d81ba037c0c980f910fa0f641a2814d00ba498c2888add00fa07fc106405da4c601720a1c19307ba03e406e80df026e050c05380bf06c90c468ab91ed0f2d09c60c984a108ad017628886d900ba03b42528c17044618c479e405d86220a6c28891d70326036c2e982b3114605f43cb80cd065a22942558ae512922b845438a1f1536187402e82e9047209c42338d70914b2b7c56b8ad91532008c54248a3a38a081e0a688a283f70d840fd82068db314448eb81930db21b4406d884d01d2014c43e46d98a22128607683dd0326471443e80dd01be04dc02980a710a6128c2b18f3c88af03b425084a50c62115a188c1030b26475c2e980db0da214440c980df029a053c92d83110db120b604183f8862300644268345105a020c18888ef05a62a9c1bc837f04923e4a416cac9156e12ac565480d81e6163c2d8808880c7018c48147e193fa16c457545f3a62627f42f985b114f117ce496931325d9164e0c9913e88e71fcc00f4313879a007a186c7e110590aee18682bb1d1e117212dc25b06261174235c25700150c4e12c880c84770c4c2f985931c2e1a3411d82dc862b0db418a8980861b0aec239845d08d63b2a016c02d0619132e01684ca819f00b406741d5805a075244dc02d1739225e0168c568f3300b43cc40d1805a034244ac02d17c12076016881c859b00b4166488d805a2ed21bdc02d06f50b3e01682ce90ff00b4468487d805a27da43ac02d181d20c60168830819b00b406645f3805a))) (q (q (ReplayFast.packedGroup 6 0x131431c91d707762cea198c4e3128509e60308331010e09e4030839f08a61094237845f181911be29585270a4a2c04581851115e226ec046895288bf018413c839f07be325c65480370d3214ac0b381610d2a15e42528787178a2bcc3b986f702be4aaa212c08700c2109413c4453810e0e1c13c4425873e0ec6651808719520f3c00f439f8706305213cc06104f20d068e78c928663473c28e427983be0cc43b4871d04f232a2198c319171509e60ef8b8b03be1f7c60641dfa39e0182043c061010e2e940ef91cf1771077e5e381df179611d4294852504f2215c3d387590cb22ea213cc45f178d077e5e3845f178e14a429281df0f5612da0efc1df177e1634263838700c216040438ba516e609e42da8643112e17ec07987c9093d09e601986ed098e0e1c0438ba500c2073403280490096513c5d5867103c62ecc5d4825d175d077e5b98bc706e20184019820d0ed21bb49738ba903be190c5d740c38c0a030c3274087898e021c5b58bb8810f021c23e8bc6810f021c5b940e38dfa14f41f64087810e2ee42948525178e0dfc25887a70eb24de42bb8bd0810f131c030839107062dcc5df8499178d018603080870662038c5d2826f1751038e13c92b501c50cc613c876101c50c662958529291d09e6030827906321e1418c8279293e018218cc49d04f20184212803308a611bc26f839f06320cc466a83b106810cc60308331029609ac645439f84f2109424e803308a611bc26f80611a120e7c6678331029609ac644434180c215ec1a087590f721d4c86b85270a4a0c642868cd50cd201c464581fd18a111be13c8425093a00cc030846f08ee01842598cfc89bf01846128319185511be0308bf506322fe2212c061195209e46518425192e021c5dc84df0662052c23744df8f1a018224ec49d171510961db8424893b09e4030949f04f212745cb44b3863233fa24ecb9b00c20c6401f8b78863315ec18c445380c215ec0438bd117960c661e487a5290909e613c8c0d00c209e418c9498872f01e403b845286330c6461083968633018413c831908df31ec1358c0c86330e5c13c846f17ca018418c8c9f28de1e4c3b781fd188a01c494f8c9688df09e43c4806088572dd45fc8be9041a0ecc0014279872e038c0308279172a00cc2378bf3093a12cc631842b19de1d4c264875f229608341ef8cb889670db41b98353197111be5ca803319fe01846108cef08de0e7c94f8cca894300cc01e8b7486d70db41bf8371171a0f7c2c680810eb90d4e1ef8c1d010210dc29f80be84f3018413c8b9b03f601842bd847b06a609e45c6839701c614ac2928b8f253e0f7c242856106d61a445a3427988f609e21a9c52b0a5214941b884b10f461e9c3af875906a512760308cff17e6332c01e8487073d0e5e0438397177111de24382798a52149413c445f86fe2dca1cfc2710ed64ec21cbc087178e021c03085290a4a11ec5b98279a6ee0dfc99240e380c209e41cb80e30a6d0e5e23f840a81c7021c263827901c601841cb8c2109790e5e232840a84f3038c04384c700c209e428e804309be09bc29b814d26960964279432f8a521494197845884f3038c03084c5010e131c26f801f04f212f41d984c309924ab42b48f3d04de14da13cc52728de0e5c13784c3253e14da071c061098a145407182790a3a0f24a4287b90eb2213c26f42798a2a038c04384c70b06439c1b6852b0a5214941c2840b0a362ff422f40e380c211dc2054087810e0184262839f0a2a137c20580e3097a11dc25087b90fa609ac97c825904f213c416284f2873f021c03084c5081615d41cf851d00720f3423d83410eb21e9c23d85290a4a12c41bf851a873f038c25e83490986137c29583950ee61bdc1dd80e3097a00dc13792ab073e14da071c0e30a3a102c232946f0f221e3c294852522ee0db4258432f96620ce459640e380721542043c0e306260cbc0434427966e279c0468986873314ac2928b46810f01840718399084e325c00f849d193e0f3c65180871922080a24ed46f0f221e3c65085290a4a12ca213c0e30776007a1cfc1210b450e661cc8061084e0e7ca4f8653068a328a1cfc0e3073201842c9849d0c2a0d14065866f192e24fc1cf8a730c1e48c2337c52b0aea1d5230ac49d0c2a11fc5b58be48c2b32841a28c1f04de2fca24ec47b090e2fcc06583cd00720cd42ba852b093a14f430e8bc51996132416087da893b15d429585270a4a2cec24e8ccb072a1dcc37b8bc5255619949754593a2ee0c6401c847b19de15461e6875089df14a42928b36894b0eec1e68c96884f01841cc84770902109c1a28ca0893314ac294852506f22ff2071c0e319520cbe1cc917681c70e64030857b007233fc23d832f19aa038c24c8cc081c7018423d85290a4a0dc499280e2893314ac1ef8b9b06fe2bf21ccc399071232a401c8387198233fc1b6806108f6038c3a9875f09310e661c4839889430f3ca42439980c20db42958529070e0e646508b8b192601341a887650ec61e9c3b78395192e115c23f8465093a2f9464f915729023cf222bc5290a4a12c21ccc38700c215d41b685270a4a00e422b83cd02ca0e643ac87b9094232e4659847b08b252142168cbd09922cea250c36d007205943ab86dd0ea61d7c030857507320f3422b852b0a520d441a7820d000e15445c78b9518c2) (ReplayFast.packedGroup 6 0x4ec091813900720cd4192808b02c210fc1a4835909922fe467a8cc10bda0b640268b9a82c3021c01a83cd076a0004292852b13ae04e42178165138504ee0b080010a4a065409d89ce82c3021c18980348277048c0438bf9024a3422000c1230a4e1494000819502b62cea000c13b0002059c00f8123027200d419a80870a4a0ed41e68cd517f20f7c2648cc10bda05845854167827200d404385270a4a2cec58c83b5079a059666a83df198205861b88cfe8003048c01a8335010e0184293852500022cec1e6834917f24afc6288517245a1a045ad8ab1191617b423e82b70725000600081558692007a000c513027604e4217836d09c604840918087006a00e4295852907be13240008577079a05943a9875f18c2001c1a88be7067632da000c123006a0cd4030861b00021a6c34c86950a4a2fe42f68b5d16be17e43ec866a8277048c01a8335010e14ac2938525169e04ec59383cd046a13245a385ed17f104ee292852b024600d40438b27076a2fa45a3847d1995048e01a808702aa0ce4030813b0c1646541c8812302aa04e42958525164e0e6c0b091ab02ea059c30591950d624f420b3c1770a56149459383f909361b1c26b4161824614941c88155073647745558b3101ae018430d869902ce058434a8b4305d6018409d860b232a032c091852b0a4a2c9c45f8391022e0e7a1cdc0610276182c8ca80cb024614ac2928b27117e0e44266839b0a420e7e41380df014d0e6e03083958d02082209dc3910246055406b80610a4a13bc5988395027619d4943413b81ae055409183910a4a2cc41ca852b164e13bc09c90810a42197409d4395a3fa149455580610c361a640b381610d2a4bcc26d8b4305d70bac4e740c38dc6030a1c8c5270a4a048c0aa8349167504ae86580c28247021c295852700ba048c095897307d62752095c12300ba066c0aa86990a56059c0b08695069221544e38b2102be2caa091c123027210b40aa839100ba066c42a812b035f18b40d7412b81ae018430d869902ce058434a852925d22cb422a8b3923fa23e4095439182aa0d22091c05d010e0184619949302450d2601a808706730ed41e68cd486630174895427998de11d4639415582aa05660ca801e82ab018409c815507c209e429e873d085a056213cc06114be00d404385290a4a09e409c815507be018452f8c1682ab018452f8331182e0552198c33102720e1c21b43318272020429f80bf18390bae175812a82ab04e401a80870a56149c2948b4b145a2d145918511066e055457f4279966e2d641e68cf508c633fa11ac1950a5614945934195806a021c1e683cb1a1105662df854910e904e6043803506261312088c5270a4a2cec4f4808d131100d60888035046a0182088c3b11952021c0888c0d02722e2c28e852b0a4a077405989170862247a09cc0870222065428e80610b0216742fd85fd0e7a46841014111806a044428e836d0871044628e803506da10fc0888087027205640cacc97094a3034295839521ae1f343b9871d0dee15e453b86e5045e43fa0acc51d00c20f8426784ac8273147429e808700c2147c33a8123280e18b41f641238a4e14a44f28b35011a2612088c51d06da017421f4035869232a41a48ca1010e0d2413c8be507360cc409c812302b206542178339006a1294293852502222d6c5ae851315150446043834904f22f941cd83310272048c0ac8339006a01841d484670a2e327c3408111247100d609080350a4e149459d8b3108ce327c1c884c9192d0ce61a48159010e09e45f285251946328423c8ca9079e2cc20cac159010e09e41a48be50a56149459385250a56149c5a78ca9079e129465184c9193e2d1c2338ca082b3021c13c833106920e6c09c81230a56149c19c843323ae32a41cf8b51164a17345a9412397ca14ac0ac83390866048c4e380d91641048e2958527024627544ec8ca9079e1734651850f13b5048e030852b024a048c0468ca318f625dc34087cf12f10566030852b0a4a05644eb81250246328c63d86810a41056600f842f00c214940ac89ed19520f3c2e68ca313de1a0463d82691819056621780610a4a0494091808d194631ec4c786810f9e264209cc39b0662021c29485250272109c0aac52b0a5210b44e98b23011a25c209cc39b06920cc429585270a5204e40aa842d0a222d2a0aac5270a5214945b08a2d0a2610bc59b8b650f9e2d8a09cc39b06920cc413c8ca3032a05642958529085a065c591813902a90e7e2888117032e05521cdc27906922f94043839b0776328c092839f13710eee1cd827906922f940438ca107762bcc62a8be48777149c1dd808d13820ea44de43bb8a4e25641d48954873709e41a48be5010e149c292839b00ba2c6457c8b0b19420ea62338c9f09921294654439b8692328c13c80870a4e0e6c0cb8155022e2bdc1cfc3cf19510e6e13c85270a4a056c58c419589c6149c294852516c228b408b842f02aa2d8c4c3819504622b8a1a4c34906610e461d490eb25550d261c4834886eb11e424c434987220182198c279010e147429b83310692021c28a8543024a14944e783cf09890d2603085850a6e433c1c88013002a102ca4684bd0c160d2456892c109860dd41cf839b110d0e7e2958525164e0eec2624331881614dc04380610a4e14941988515291a12f41a488870986)) (q (ReplayFast.packedGroup 6 0xbb44ba413b8e460ca2095c2850a65044617d813b025606a430686230cfa19dc0aa882f0de21a04088847282ab0bec95041118d0219f43068245192a044209dc60d05f6091400990ce827315147ef412b85f6183418193fc824720a40e341118042219a077c28d0b2e072400d879e81870f941b140a787ba178a04ec20b013a1a32000c0010e11022e33e867707d901ce2fd843a80e322240774061a262007a01cc70f105d00d638788408053229c3f584d509063b4a004c4a306c900160fa81b48007160439e85708003002400180050002102c0148cfd19fe007c1d98ccb183a4abc07491108053007c00283c919fd000e0028003197100260028061194216140028003000232e420580291941001603086432306000c0008061000a002429b8be517ce1614014c38321cd0026002800100c20024014807900ee03ec0ef8397181a31a464b8c450ee61ca40f682b504964cec62c4029800204fc7df4009800a002400083dd005200d409980bf0d1d00d600280011f7e00a6000806100e601d442c86b921764ba49548397193e04ac62c400980060d04030400580020184002860b0012465401a819b0072000402083dd01960cc4014403980e601d435c40358002032c01c8035027e429a01cc00107ba032c020800300e6029c014839900a611d48848cbc806b0004020803500ea04cc04d403580c2182c35c9194801314dc0028b7506fe2fe400484e3006a00e2004c537001201c45fc842d01162fd41e4845880e300245fc8537000a14ac2928071073211d401c83b3164d01c60018be70a6e14a429283df06b22fa41d98b3680132dd41bf800317ce14dc002800100c214ac292800900e22c0c1ef8b0b0116088c265407196ea0dfc004800317ce14dc002852b0a4e01c45808afd011614fc29e882480e3000c5f3853707be2fa45fc80358a8e1dac138400980062f9c29b852b0a522bfc1ef8be915ea0ecc5fc4005800a2fbc2508b7506fe0022002c00506da0dfc5c98003000201845c68035003201e403b8c3f171e2dfc876807121761dc40618b82806b000c5c6858d07ba000401a9493187d00d67df805700360104099813f10a50016088803f00020024002847519e24a7c664803519e90016294852500090026294852508c60022088c5290a4a30642318b7900660dfc004c4b10a4e14a43d187a70e221d64222854f067d0016992865880070014001800919fe2e6c654811117f211f424c411180c2182c2c080010082032c32192df18ea30ac12e8c8a800b000c0028cf4807300045f480cf17e9000e088803900120014030851d081612f428d85770006182c10684c30ebe1d4c3f19379079214dc49f8514822300e40308009000a00040918111193e2e2c30583190ec61dbc09c8ca3019e325c03881a7188904e600480011942001464f801f06ea0edc5f28c972522018461984d3095904460918039000a000c0888b9502c211d41e4832e822300e40018577000a0004106875f0ea61f8c1e48159027608343af87530072000409c93790222033c610842a82230444000413b806600e4106875f0ea60cfc3b486ed0002018409d813902aa033c0b24155841a1da437680611872190c1148c6a827708343af8753000a05540004123800a000400f812307660f242bb8161041a1d7c3a9813b02ab33bc6789379124e2fba09dc00502c200cc01c820d0ebe1d4c19f87690dda0554030813926f204ec0b2cc3b0c8608a413c416180022e4c5cb80cf171d0556106875f0ea60014000815502b333bc6648cf126f24a7c5f74155841a1d7c3a9800102724de409d8111999e2fd403c8110827700e40008061019e10ac0a684ca8273000467e80cf1995048e01c80090a5214946508b8b06321d943d384b68223032c1308fbe810f15e401881d3035500e6004844306e60dc45ca40038a5614a42bb83b304e2000c86b83510ea64e7201ac3b304e21dac89a400980c216148548000800b000403092a9001200146504009800a0004030800908c2119c01a91cf124e328a004c0050a52149400487910f1e00e421484b0807300043b084990a35002600280610a56149c2949495088e1114004855306ae1d943d3845706da0de401a8c15171500d6000841d00c1001629585270a5200d423183710072111c2228005027500e629585290f221b8c36f8759069e0d442a59350806b000401a847108d22fcc4938cfc806b00d43a9875f010d00d629385290272111c22280050a9e0cfc1b98b94800300d409181610222000401c8bf308e2525409cc7910dbe021e1068b94807300040b08111010e00d401c852b0a4e14a423183710272111c222813b8012153c2608350827300d40b0811106e200042318087007214ac29487910dc61b7c3ac9315069d00060b0811100c204e40aa8159000214fc09d8123006a2fbc677847d09322e4a0b0c13902aa0564000853f0a7a0f7c04086fd017e0e1c4194111822232e209dc4c900fa2252088c03502462f9c23e811102720004043813b085a33041e684588277149c584815902aa14a42648c17160d04460aa813902b2000429f836b0069022e23e847517e9000604580010222021a045c01f010e022c0468035079a04ec09183350a4a0d245fc84c90bda25fa045c0010a4a241c04380350a4a00044e783cd0a56275c41b852913ce) (ReplayFast.packedGroup 6 0x9401a893c826704d4099820886730b1c24440ef8d4203ba188c57921f904a62018128859b105420d427d8c6209f2061c591018506a601f81a8830717ec0c1426782ee099a094c4f502510b0e1638b68852f0a6c5ff42938b761a92133c16b0599093e12782671cc50a4622e800b049a096a0e5c811058e072c6f5428b89fe39c20cfc937033d0a0e2be8579211d077e7b18f7b268e41d20e3c5fb095907161ed8940832b36844cf8da482db16cc420413d921e283c1188a1481a70c4460e84728027004c15680d281470a0c0ae401582da03ca009c0150082034c00985630c6e231c2c78292802b034c075800f00220104069813d002607140e3801503d2003c09e80410406269c10480d300260a2c0ca86c70da62a4c09a814101450056020820303de034c00a801305224cb499c855b052e23541ae41c7838e0b0c03741c5840615a40f988c7038e0a4209ec0df0082080c10481e50b1e034c00a85ab038a170c0fb813d065e0c120e2c5ab01a601040f281b70022005452088ec81a707140698041001e037c90682b30b620cec19c8a92838b071415980d28397093c6ed41c581a6003c0f2858f039601040e281ef0405071606985b30b62003c0f2858f0396077c857917b0d4e071436641df808247bc0ef43498afe17da1a0c7dd2069077e06985b30b62003c0f2858f03960734022804103be45ec164843d1dce3dcc6f88d631eea15fc05985f683bf034c00781e50b1e072c0208209038b16ac00a81f30c56079419888d701be163c18286d30619034e989804500820054009800f0412080c0ef834101be03e407d818103de08fc18281d50c7e446c1019253038a31b406985a90871034e1019253038a07cc21c859f100a1db443f88210c32084c06981848683077c0c0800f0082080c10481ef03e60d0488d828c8683005406f8305067f1b1c33b86230a810a3646a828c83bf003c0ef8041040608240228011001e044c165833f0caa16bc2f29362867f087432a85af0bf6302c37f4143828604b219dc18103ca163c0e54339801e07942c781cb008216ac101833183e615ba197c62f0b56185a194d12b01921fa45f58104864f22743de8eb108fe416a192c5a110950c661de8c5e86271a9c37f4311878a007a186c7c90c8d0c2e1858407165210244b540af8bce1794057423588ca1122116c60d022218920bfc0590a5d04b60968d8282eb5154857412d803e05fc7e58fed025a0ecc1e48fd9036a3faa096ce0b1fda08b47f693cb1f963c142bc8e0b03ba02cc04a812d10ba17dc7ec81751fba3f4c3778c1c83830ebc8d0417f846a382c0e083851fa61d847ee8fed1b063c142bc897b02fd070611a81c11c1508d67f6822d96d60a147ee41759b0605d41168fdd06ee3f4c2f782350d6908b65b5817586da360c7e5837d06e605d47ee8fd30bf608b20e0c55f21cd05d62af8373155a3f4a0b6c11323d5038e21680e281130a1c2c7808902ea05b4075883102fa039c02a81a503820844186810283830704143858f011205d40b680eb106205f42c086730c1212b20e0c2870b1e02240ba816d01d620c40d285ab061205f433985692626039c46a844d23f220840e0430d8406290c1bd41439226050a17fc6071a850bae09a8141030900f601f8ab4807700f401d938881fb4554925924905221ac40f7821b10b603f2173c26f1abd0b6695b86a7126500261f38008851f0a3c49442d797c6296c2828a4884d309a4135845c85a3104451742c784ca0e0215bc04310910ad68ef81e4851b22cc10d41dfa23603ca089cc71000a179c1ee828d11d620f431f886526262b540c981df022602a440e8208851b169436785e707ba0a343178039105e27343048624851b16942cd85b10bce30143e484a703e622f2142c3c7003d09e61df801e84e3278c00f42458b9a007a110c1f9058e0c320eac63d01161884311868c82ab05546978d2c838b226400f40f5a8aa16cc21c4069862221e448f40578166410a002c5b1000900d64a582d70772139c27f8944800b17ec2d2859b0d9e0f74002803501e6195441e82fd0efe03d402b8077189a01a207ac2ff0a3e0672034c8e9243d015e02b8200806b00142fd83dd0d9e01a488d80350ba501a602892812221015e18280e9232d00162d785fb0b4a166c02b86cf07ba10dc437800501560834314822101e9001602b85fb0b5e10dc2cd83dd10961d84929886f0b5e16942cd86cf07ba03cc32a863f107a0bf43bf921f041a145c10083f902de05f40ea8069005217cc0e28327000a28d2110c0ab0b8217141f191a10c5e086447f40ab87f2329405541c591c608841d5413f838a20d447d4057870e015c2d885fb045a103402b859b027e04cc422875d07ce1ae2116c6cf01e608b402c86a91081015e02b930500361e2a02bc6cf07ba015c2cd85a5070e17ec61f824507da1dfc3ed917e80af015c8e291108493170424242458d5218b43cc42358bca1622116c5a50b621b3c07986470f962db2114ce6f090e3d0a106c3ed0efe0e920face8d04de3f8a0f6cc790491077e47591c483a7159c29041c99ada0b445e741b5a53e040a0d4c031286d069e04c8046832b18444634167879a17720b2c57b288505864cb890082ab07740eb8e6080c70b7c0ac8155135e08bc116806282b3105c0c0415582aa26641738a0e82ab)))) (q (q (q (ReplayFast.packedGroup 6 0x15e46ce803103ba013441d871b0dd60b8c03242e58af2411216bc1dd06da4c72166c5bb1cd211fc79042b78bf60f8421c42b5938a241411889b2853f07bc3304273984e0424823847f1d5101b603685bb10bd017e9f5858f0ada017c30b425b856e08220e3c1c707ba182410185c70e0507262d8864301e6044c37941c18c42027430b41bd9586103c4a0403b807639a206ad0bd1b6d02f600f8d8701aa2dac6bd83c90766361405e8d7e81ab007c6c08d8703320efc9548d7a817b2dac00f89c91a3a4a4403c80bd0959024e18f80d50b66024a06ac31f0dfe05ec0c083dd01b203543c08325038217a40de82e281ab0c7c0bd80d5030107061ee8781064a17a421c40d58b660c7c37f86c70ff60ad436386470c5e18a40e0824101a9017e181855900be078c02891eb0032444438340a380261caa028c051055a017a028c05100be078c18085830ab6446c861821d0b4a18fc00d81c9042219fc05141c980be078c88d830314c106be08986fe834b444400a4105905e155202fc0510602017c0d785ab0b4a16a4331405f9002163c2d5939b0b4a16a4343810480a308240ec805106063efc2b5405180a2156c18193fd0411014602f9429034a15642ad859523d60bec10480510d15017ea14805f05ee1bfa02fc30f00be0db421f81ae8383195c17d8684835f163c1b6817b034a06bc2c18c830ca2482c17d8203066244840e0832f21e2201a0e0d2b725ca4ee20d7c36d035e0b8c0e082c903e616ac3df41c185c60db48ef81af03c64adc32882fb279906be1b686c705c6477c8618059273e210432b8c5a831744dc1c6894682f700e436485ff07ba1c3c2cd85a500721b242f080170f861de4272829b09c60b7c2d89313069a179c2f2945500d21f1c8ea8405095e107c4b7415387ba1c3c25640398bf60f7436485b10072044c41e812fa31a03ca016c19b005904a6385808a822f00942d141098b76309a076c2cd0615036636382b3043a524c18187fb0c16188c19286f126c644ac08140038c82000a06acd490b92092c0e440af8b1a0702054c0af0e81023606c8a5d01aa28940548a55011a268c02e8a59149604dc14d861d26410366046829e815302344d180a90eee2892054c921011a268c02e8a59004a064c1818a5d022e03641ce8153149613ec1ee822514064dac8d38099142a177c172818523aa02a414d85d081b3292c04689a300ba296401281930606297416f80d5144a06049b68a150c9a05ec3f8874f191a1ecc50640d5811a1ddc4d1408d81b2292c06a8a51011a2964254812101da297426c818b14aa11042eb40ed81b2292c06a8a51011a296425484fd1242061c3eb8a25236a0bb43e09143030245bc084918a81b3292c06a8a51011a296425484fd142a036412d9313144902360469313144a0f44794408da8fa1b4406a8a511496023409684ab01da28c2046d47d09c64c4c51286d1033603545288a4b12420ab450680e501da28c4255812914ba215451e8a55011a043424b923c82530bb406c86bf275a18743a5874d0e921754397879d0e0a1eec139848f025e19b419b8649101d03b69898a2505da292c06c84e3124250045228a3d0252023452a812f0a1e450c52e87492759035652580d503364c4c51280ed14ba14241789493088244fc14d93ad09ee1d2c3a68a5501b21874397879d0e0a06bc2ea8273091a04bc1b6817281db03540cd885514aa28f4365931314962484a4980d90252291440b818081ab24840c38a4b14b213f416b8a5d01da524c1ea8a4b01b213f4512825b142a060417d80d481db29640768a4b12420f742578a3107de0f543b686c70c5a08745228a33144a0fb41a580a10d8a176492f42d794b21af452584fd01da24840c382f329260874220834b031612bc51883ef148a28cc050925f243a1a5c3e087bb02f5062e0c5879b09150a7e18189a2852318a430c425ba36245148da41bf801e00640df870c82c3112c0b08908849f004c066c025269502be11f80af019909360128fbe833f0f7431f8864832b040400f415b84ea430a09ac25b052209941274133931628240cf4101813e0c0c04f805d05ad027e04f87f7133a142c526409f813e13e408085071491040627c89a1013f138c8cf4021804a064c29c802080cf00948e24021804a064c02e813505be2b6c19d80670f6a1d0c06d8a9d013e2b9c0ad84e30a262bb430e8020813f44a492e8237236e2a22033c05d0266017419d8adb004a064c30e819509c6036c54e835115ce008601080670202017456780db15b6187419d813505be00940c98ae3191a2a7454492a104724f846f98733001a0d52033c05d004a027c544829f0612288a010c05d159e036c012819307ba11741a7824d00163234896823f019a090408a80210ac615a42ad80670746138446e43518fea4f04571844129250d3e012805d01b62a7419d8adb013e2a2411c800b223e04544784195832a0cee321802515d2017456d830315da18740128a8901b62a7411c800b223e04540874207804a250a0cac0250f4104de0128102826b00942ae413386062bb208dc0250819037e401819481bb0f7408d40258eee009401ac2010296080a012c0dd01be064c01281330105009610380df004a052c5fb80db026d009606d92d3040e0174104809725ba1f1418185590ad20d846439339003e) (ReplayFast.packedGroup 6 0x167c05883dd0022160c322888501ba036c8bc82b305620114182886b05b9036e3c582068163040c09b88b31119011602280b081b31a0c0fc868a816300448f68c8d0162040c15982b1223e0aec0ae40b1991a23f2010c193104e2112008c5830686008432285830c7e0f742cf80110caa185c3bf8b6b271e145a008c021256645e41c285af16d619149c7864317ee0044058926b066610049ac8021055a447c08a80db02c502c601085af014b0acc3964021a566040a000d313035e4c4c33182b32626029407a8a95128202c4000830300ba00845628423031e193400f92950515000698986630b56036405280f5152a0ad40858941030e06b407e8a81060e1bfc11c800103e60c4c2b780a1860a1b32000c2c922f6087455c8abd0142189c072800104fd03d698986630dfe03640dc81bb07ba07bc0f185ab11a60b6c08180132696046416e40d9a6261bfc33185ab014a494c4a080b101b2004c11e8a95004a0ad44d5810b01ea2b04360827081eb4c4c07a866281b34c4c33182b326261bfc05280d9152a07bc36b40d9a626036415a86ff009e0f7433185ab0b4202949298ab901fa2a044a080b1021a2b14410878111a9043608581870bb6028435d864d14d2222c56088511579036698986ff014a494c55c81bd01fa036402e843d023903f6989866328ca1bfa06cc1ef129a0b6a058c0a526262b0a052c3170cc6155c052810d016207bc16487ff126a071406c895f05de4a5c3a5874d0e6a1c1406d821d056a298c4ab92650efa256411b829e81630294086895d062e198c2ab893b05c202c416487ff126a0714361874b0e6a4f8410e89568163029449d831703ce02c449a81c501fa04360c8818912b6017448240fd862e08e417080a512ba03b4361895f0e8e0c0c39d82bd0569029611880a5062e0c2433140ed84720a7417082bf252d03668c582fb0cae05ac0bb82d5243223f434240b1862e198c2ab81b703d603f2052c013062e25743318557016203241ec844d0d62036492d80a5242e0bb415a40d9855610d2058c3170cc6155c05881b704f502c618b895d0aae03b405281d7152208e4058810b01b103b616f82e105aa2a92058c3170cc60acc548829d1efa02c406cc025138902c618b895d014a075c548829d01ae063433183dd02420c1406c8b1527c205a439b80b1024d029618b8663046206342ab81ef05921ffc54880a51636047c14f918b223e08dc58f829d0d7e0c6c3a587350efa305c58a40a5862e029415a8231031a155c08680ed05aa0bec58f86bf0c96057c53140ed862e029415a810d0462198c2ab81ef0ffe2a449238b0501420b240c68237053a05a410e8b14814b08c42ab9247160a0be416d936d014a197c1d38b1b003e10e4076900a83d70a94154866280031cd400041d7952a08c45524117822e07740adc15b1b4a34d423f8da08363043c22d806c82eb0fec0ba415b8b76208a08bc2cd04523c72083cde31e720f3c79b40cd86560dfc17f40b780520572056c4bb276e0c8c27589a4810f18cc11d40678236082202cd2d1009a418a024d2b30005011602280cc8063009440c400f8006003c0248bbd03c2045c2c186450b1e190c0e680fb055a46348618221020e0db45c081dd006101260078003004a096a018cf351e663c9477882351e75003e00781cd03c22ef432282870c86019c156911b26b2006c888856d10d1003e007801d83ba078469b864304de36e2007c1cd1cda07845de8643231a3cec140939280070a640898299001e000c929400f85e202b414c83dd001e206c024801300061084027827d1009000e78c800305e236740ee808d003a3f1c321914f15dd007617880031b3a077405690450af200c40d587190e721c6c375836d05ae00741188f5b02b60a8a024c49105e202b4820904506da000c6ce8ea91e3207742bc93a527d202340d9871b0e3208c47ad87a90e72430c25a827504e60a8c3218fc6801f02b4178904506da367402480591eb6075c0078ea90f5e1ba438a80871e31003e02480ad208a0db46ce800f208e190c7e380b71e31003e17880031b3a01647ad81d70532003c00d8a29015a16a411e8049208a0db430d85751e32370c0598e2503fa00947fc8b850ef62632056c2f10006367414c820b0b1a0b2405681ef020e15cc2ad8581208e3c640ee883b0e261c7c31681eb28ee0d9c7ad8049036209d41238ac683d7000c1788d9d0b1a0a640838f1903ba07ac04690450b02081492982a700a209144c941eb82260a62083c1130b69001e00988888007000c7e381e305320bc42c69253000e4f8c10d82c903de3d6c6ce804b0416073432181071e3220ec389871f036209d4823942f254a2b1a003cd9d00063f1c321810706163c62001c299000e45ec1788f190b1a0f742f881f300060994823400785e20a646ce829b03ca3c64172883b0e264354a3b91bd06da16b416b80b30c3e389400382f303d609f4009896883d70bc414c8d9d1e320b9441d871321aa082c2c683dd0ce615c410785b703d63dca14cc2991e320994131825d0496411c7548ff91f2e4cec06491ad05f2429a037d38500dd0a667e382b305310c2e0f18f5b06da06ca14ccfc720820bc49c28f5b1e3236743218107036621cc989829900d212bc4fe42f7914207f403042f3841607c403c83411ee50bc678c902b208a)) (q (ReplayFast.packedGroup 6 0x6a401d4029805200940a2853880530acc95180290c8610340218301006e06c40ae40438086190c31f88628087010c4c98643003e1034046815c808700a400282e301c900a63218029081a010c2d7840d0052190c0218385070e16340fe80b1057203d417d809f00db043c896806c81eb00b4290408d864e045c2e6808c81630604180915b0a41010e0fe9111241600049848c3f0592010c298818101ee02c40984043806e074a014d2a30c86010c00f840d03fa444401480fd11c6446c15280f481fb00a404f899d1232293407a819d05ea292450984190e0103d64fe8aa902b9027e01b830102b9010e3218043033a0c040994043803e027c0fe840d0086045c07a803702b9010e98291110f6e010c07e803726a61a740c040fd860a4774a3e81d081eb007c04f811702ba04cc39091890daa2f02078c36d05a2104c1fe84150ace245a06ec3dd0251036e1ee81c081af0f7432d405b87ba016a06ac3dd067d033e1ee8324818f0f7410640c187ba04fa043c3dd010d02b61ee8118810b0f74042409187ba20fa03fc3dd110501e61ee882080eb0f74402407387ba0bf200bc3dd002d01ae1ee877e80c302b452b832314a500be01f8667090200ba02cc0591a8a0184104806b1af2098c5c285af0b66167c13280b51b2e190431d81d904020c340c08c4d02e101ae1048d450c86365c137811b0169018602c806116d6362a030c2010412000419a83d700c2365c3218843063a163400b85b880c301641048d950002351419a806b1af2191431f8d93063a092423d8d8f04b20ecc6b485dd02fe0182035c03f066a01640ed8ba30e361d6c6c9831d08f64abc9d88d8e80b301646a24061839e355a02cc0591b16364413c8d9480b336546c88059256602d4954826f1b2d01661428d1e80af3fcc12c8f84806f015c01b830113520c7a02bc6430b620c0c0d24037806e4efc0bd8000806f00dc0028bda806f0c0c88885b1006e1b2433c81fd00ae179c89983ed0512005202bc6c9006e0c0c0bd867903fa16c435b930525324a8c02c80570ad217842e585ff019e043c4fe4057a22216c48f586b700ae01e41d180f321c610bc35940598b4e000202bd30525321adc2e5805722f2058a02bc5b10f061794039801d051e0d1c10f83fe806f00dc34483dd0e1d00de2d883dd006e190c181911101e61b2402b86770226048a02bc3dd006f1c3c8864033800a071c4e6402f82761f92015c07500fe080a00ec02f005600742d88209177a044c25f402f805600bc32181e0805f009400e8564805700ac0ab801d0aca00ae00e820900560534020801d109100ae9598003005617d479b908b17461c5c36e823301b641ca015c01f0b62040400783c91e7216c4080800f0792138c01b401d8bea007401980dd01e2016479c81071e6e352c79d802b0b161f5437a875b02ca015c0174059806603c406e85b100c20a0c00793810e361bd402c8101005e0494048826f13c10166019806101e2012400e908c806700740198335003e03542d7800106fe0c6201bc5b1211604040ee8db6806700742d8800f0066065479b40338b62000c007801d003e0404905908b1b6a0db41c2857900b100be024802f001e00742fa8ec51cda3b1c43b845c803b0074035803300923b0a019c06b006e07f4019801d0afe03040ee883b0e261c5c86a86dd1d860cd494f94030afe0cd42d885f5285603d41b690650ff2077a060cdb300d700dc0fe8033003a17d40358db71a6e358c024929f0b7a0cd401f818b1b5a0cf41b4836d0542356461083f480d700dc0a885b100d64a8c0019111260a005432190a70b7501ae019803703ba0c849518002806f00cc00e85f501ba31c40788061006e0a0c007804903563b1c22e87170dba11b475d826503ea080c96980c70bca067a019c01d0b6239b40248335006631c40788f3b04060bdc79a847b13f900ce00e8e6d00923ce40fe929f1dce0cd42de85b10bea352c79589830066113c19e820b09a24e141b7401d803e007403580f11e7209bc847406b803a36dc79c81dd0181007606b80fd03fa0544035801d0183035c0a891110206190c951800302122f7c1b6817b05c616340e9836680d73b9c0d185bd222216c40358643002901ae79a80d7005e17d479d847f00d64a8c00189831a8e173c264910e80d73cec79a8d4b01ae00bc79980c10216482c39f838500d62244792410b9a8e02ba07ec0dd079a13a400140f5a1fe0c447bc40af8b5e0002030c3350b5e169436790e30406018400080af05c503c61ee820301e21834421870281e322040e440dd9bc6349472381dd01b903961c5800081bb03741bf8de3066a2f7ca15852d08f611f472583c51c8a393452f8dd281bb01246e980dd1c9a09bc6f140dd9bc6082471285850092374c11682571bf1036e03c824c8163090c07888f4814b11ec25c4077868a473c02280fb00220e141c4947d02de23541fb833508020122022d2b300ee0044a3e843f01620acc158818101b6029403b80b105660ac402291b700220f74102817504064d640f7858503aa31dc18240db80ee02c415982b1008a46dc0218181040a05d49099358814b01dc05882b3056201148db801128fa10fc0528205030102960ba825280ef037405882b3008a46dc1ee91ed01fe039c06d8043101601dc0e18a290149036e05886430412) (ReplayFast.packedGroup 6 0xd68bb802f8b660012013cdc71a7609bc6a84021832e00f200dc32b058623ca00ac2c700ad00268cf8015003651a42878009085a009c010801e804f01f404084508037467c00d80270cfe18fc0814027a8d2467c01a801b0d02143c29f80270602040c8f691c701fe45e401480850f2e039c0238083021e1f82013cb6b28d1006e8eb825b003651a48cf850f0a7e009c01d91c71821009e0ab802f0d96475c60d8c2d003e009c98287950ad500be8cf9469005e00d405d80e2804f22ac477826d004d006ea34919f0a7e1b2c0ab8c1b01fe03ac00d856a803b007418a403d803a49f201dc01d087100e600e843e806b00741f082c10a1e10ea00bd1ad0502005a019c0350135002e128800a805b095402c401d8b620012007c01d1b02003c5b58d7a803b007c6c383fb07860eb40cc8d85036a35fa007cd870066350c00e800f00b100766a180391b0a07f46b0802d003a362201cc03302064a7c0fd8d7e80670cd4281801e8043046c004836d00660084959864311624c7c6324021a566046c01c80091c5a00cc010836d0a6a190c01393770eb21e9c052403980660024010811b256644c41b6819b00ba14d41c38643004e22c4632803908f638840268c650c8622c451592d0807309640d9803b00720abc2cc8dec80770ecc5ef8def1bee073419440399c463884713804d0926180c258838f0f4500ce08d92b305a5008608d81ff07121b6a004c033003e000401c802102360d140ff82d306fe07b43f9800906b6030a004cc650c86009c29e819b10c2002406889dc804300e4000801f271e1a8c1a282e3226200843f64039a8aa00cc07c8039056e195201cc19b0d3e17149c7919b26aa18d41af81848067066c459805d014500c60148102805f00c4017892f019e0012017c005243600bc31086230c76022c04e80dd0222190c01883030b6600cc21e90af012605841a2920b052e04e2019d47d0063055c4938394805f188431180a702a500b61e4802e801305f4004402b870e0d4a010c05d0059007632180bc803702a41f4400980a6002200cc87105fd005618191bf0206039c00980e080230b1c0668338800f0764003400f817a09ac6c44005800a21cc0088025002200140079313002a0c0c4c9801d0036006405b8149004207c40d38bcc804300d407480b6803b0044989800505f2056200ac6430029006e54f82e905de04f4117893880230054321801b04064c4c0088a3b0039004600e8005001e4c4c00882fb00da057200ec20900374c4c0028063002a190c98980050022003c00a8029003329940ae40118026472c98980150c8618fc008925322f607c47df801c8023005407d80150c86191415680f9292600448618019285e22b402786ab017e01d4148858d04ce0ae2008c0130022003c00a80f90c7e190c0099313000a006c06281850056016c014801d80be2a4a00dc15d04ee00a454982130cfd0066861858d009e494c10d889f27c60244457401190920822007c015055a001400a807723da003c0c183d30435003e00280450336064c00a8019002201dc3218645066a49ac200800f211a4d6406c84dd00c1006600285ee802f08fc120801b25dd00569898017002a0a3200bc0050032264c09b801524a6013c06a801700c608242cf858d241610e40008175111d006645980190cca04dc00a82150b722a4a00cc665026e00545c488d5042e07bc0504015a626005435382030032007404b809900fd007600285810d5a163c31d80db0d4e00c418280d7095a02748ce917c80330054353917b000a1604356858f0c76036c3208031002600d4182912b01ae02b488d816d0bd6021a00ac0190406007400980330042006c00a40218b1e00ec88d8007004100ce46a9368803b0064002917b003a300a00cc0050062163c0f881f303de084410781fd007201d44fc8c8300a22a4c019813501de09041f881bf0292034c5b88018807300c40fe821103e6163c2ad8079026e2a4a019c01305d6050402a8146806300145c2815903b2080435380239126097c7c386cd0c52004c0df8888804318bc14a401d8da2129c46a8105042d0066423815c802b235430040058226007401c8019002a248c98980050bf616942cd8021053619540cf82ad00d6243c104890d123a0c1401880230446246a00ad313003a00142fd80390b4a00642cd80150a02008414d8655033e0ab40358209141e281c51083050062008c1118a1e80430074019862f025d00660898019003a17ec3678021105e04ba010c5fb0b4a166c36786a900e603041d04019803a0014101801d007217ec0cf8005022619541049313060a16942cd806b0c7e190c2d780010d9e0b2c1678179003201ec3fe858700620084735401d8d9e007488a90e30b5e000401e9313069a087c115892b07fa007a01ec01d0b5e0004078801e802b1b3c1128015003a00f405740158226089400a89fb00e202ba00ac2250072281418b856700d2169400f85e507f6166c367804310260a6c00a80f300de00648c680ab0c5e031a038c22502f628140028043031a166c36785a50bf601c410181e70f920c34196862f03ee27c407689f280e317ec2d2818d044a166c14d8655033e1f9c03589f30e9a27fc3a283f3003d010e17682ef132a0c0c502403d87f6102488a90e313f500ee10a821903861ac40384037807a))) (q (q (ReplayFast.packedGroup 4 0xc59e8015055e02cc04a83c704b202e4024903f005640ca00ec643006a000c008801d07920f343ba401d80062abc1e78014802300d40e6864311622ec40d5871b0dea1bac008854d002a005e059808e802b000c5994011801a073401a8643002622c400193ef169a21b42ee80b3044e36ac0658b54801b00a40018643008a205422e8259001a3722007c05904ba003a005c00303960054008817300350026001812d04ba092c7c64007800609ac0054003806a00243218009000e000c00b801d040207bc156925a803b09a40ee8058802f005c004800300cd005e00188b1006e09a44d881ab00b202d438d875b26f214ea004c0070006076410081ef0c26008a003c00505660014003800303ca040c06482610411001e002800303ca163c004860d119204ac9ad8007020500260018afb04bd000e12781570062040c0018021001207340ee80170039008608182b10006040c00281cd00420dfc0f18203058a043c2ee87e124a61462010c15b004e059c5b7401d839e0b9c0aa400980862f7a001c1031162011c001836d036601340f180048007040c158800503c6000410182c5021e1f84929801d000610dc010800914e901367af826f1ce9011e69a826f1b490036006801e808b09bc2354043852605cc193403d805e000201dc64310f5) (ReplayFast.packedGroup 3 0x4e01a80030112050c01781e905b1004637a86eb002e37d2006c0070205002e00182c7026a006400d812d06421254889800a800f0734001800d006a190c0f1800709da00b44588c7f107600fc025871b00761bac1bf8064801b00a401a8643116207340018bb103561c6c3ad81e3001a2c745ec80b300260d24008801f076a29c400a93770fde3da200ac3c1005641aa008c0350c860034009800317b22c7405981e3002231241e587ef1ecd004e0018b2e801b00340e680350c86004c00180151786148c0b380df019600940704015839a00d400686430026000c00e814f003e00541e68b4d0642472c3b340159162)) (q (ReplayFast.packedGroup 2 0x2400b800304a22382001c0031f1209747bf400b801a073400381e5006a002c0088041029607f43498032802300d400180130496004400a8c31003d005601a8015002f0dfc01e401597461c6c3ad857f000637ec7da809502e61c9c7d3836d14fe06847d640119762000c6b58f9f1bea0abc53b80110e35) (ReplayFast.packedGroup 1 0x140178001056600d40179175000e000c01c819b27062112001c0031a8d001e6a48003800a001c01a800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26018 : (runProg 6 (evenMask 217) (s26018,get4 s26018 0) p26018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3990 u72 72),(R Z7695 u118 118),(R u1 Z3 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5218,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2033,(R Z6170 u82 82),Z2033,Z2033⟩,⟨Z2912,Z6970,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z4472,(R Z7813 u118 118),(R u65 Z238 65)⟩,⟨Z1369,Z5598,Z1369,Z1369⟩,⟨Z2153,Z6507,Z2153,Z2153⟩,⟨Z3222,Z7101,Z3222,Z3222⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4753 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u86 Z1541 86),Z5763,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2363,(R Z6686 u108 108),Z2363,Z2363⟩,⟨Z3452,(R Z7229 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4886 u72 72) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1836,(R Z5978 u68 68),Z1836,Z1836⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6822 u68 68),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3686,Z7571,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4038 u72 72),(R Z7726 u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z1188 24),Z5263,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2049,(R (R Z6216 u82 82) u108 108),Z2049,Z2049⟩,⟨(R u124 Z2992 124),Z6992,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4552,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1405 26),(R Z5665 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2237 u108 108),(R Z6551 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3249 127),Z7124,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z4781 u72 72),Z671,Z671⟩,⟨(R Z1656 u88 88),(R (R Z5789 u102 102) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6721 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3500,(R Z7256 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5069,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6028 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R (R Z6843 u68 68) u108 108),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3719,Z7596,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R Z7749 u108 108),(R u65 Z66 65)⟩,⟨(R Z1283 u90 90),(R Z5285 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2083,Z6291,Z2083,Z2083⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7014 u118 118),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4608 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1470,Z5713,Z1470,Z1470⟩,⟨Z2316,(R Z6595 u118 118),Z2316,Z2316⟩,⟨(R u63 Z3272 63),Z7151,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R Z4849 u72 72),Z709,Z709⟩,⟨Z1737,(R Z5811 u102 102),Z1737,Z1737⟩,⟨(R Z2501 u108 108),(R (R Z6751 u68 68) u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3595,(R (R Z7283 u82 82) u108 108),Z3595,Z3595⟩⟩,⟨⟨Z961,Z5152,Z961,Z961⟩,⟨Z1937,Z6072,Z1937,Z1937⟩,⟨(R u113 Z2738 113),(R (R Z6874 u68 68) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3759,Z7642,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4332,(R Z7777 u108 108),(R Z163 u12 12)⟩,⟨(R u26 Z1301 26),Z5454,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2137,(R Z6430 u108 108),Z2137,Z2137⟩,⟨(R u127 Z3166 127),(R Z7037 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4664 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1501 26),Z5738,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2347,Z6638,Z2347,Z2347⟩,⟨Z3323,(R Z7181 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4868 u72 72) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,⟨(R u113 Z2530 113),(R Z6781 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3644,(R Z7365 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u24 Z987 24),(R Z5174 u106 106),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2006,Z6127,Z2006,Z2006⟩,⟨(R u127 Z2834 127),(R Z6909 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3848,(R Z7671 u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4006 u72 72),(R Z7700 u108 108),(R u1 Z9 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5237,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2037,(R Z6192 u82 82),Z2037,Z2037⟩,⟨(R u113 Z2943 113),Z6976,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z4492,(R Z7826 u108 108),Z249⟩,⟨Z1376,Z5604,Z1376,Z1376⟩,⟨Z2158,Z6519,Z2158,Z2158⟩,⟨(R Z3227 u118 118),Z7107,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z618,(R Z4765 u72 72),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2367,(R Z6695 u118 118),Z2367,Z2367⟩,⟨Z3460,(R Z7237 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R Z4894 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 Z1856 116),(R Z5990 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6828 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3692,Z7578,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,Z7733,(R u65 Z34 65)⟩,⟨(R u24 Z1192 24),(R Z5268 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2053,(R (R Z6226 u82 82) u118 118),Z2053,Z2053⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6996 u108 108),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4564 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1428 76),(R Z5674 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2243,(R Z6563 u118 118),Z2243,Z2243⟩,⟨(R u127 Z3253 127),Z7130,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R (R Z4804 u72 72) u102 102),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5793 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6729 u68 68) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3525,(R Z7264 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5099,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1925,(R Z6035 u82 82),Z1925,Z1925⟩,⟨(R u124 (R u116 Z2687 116) 124),(R (R Z6851 u68 68) u108 108),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3730,(R Z7610 u118 118),Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z88,(R Z4220 u102 102),(R Z7754 u108 108),Z88⟩,⟨(R u26 Z1289 26),(R Z5294 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2107,Z6323,Z2107,Z2107⟩,⟨(R u63 Z3126 63),Z7018,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4624 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R (R Z5718 u102 102) u106 106),Z1480,Z1480⟩,⟨Z2326,Z6607,Z2326,Z2326⟩,⟨(R u127 Z3292 127),Z7157,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z713,(R Z4853 u72 72),Z713,Z713⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5820 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2505 u108 108),(R (R Z6755 u68 68) u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3615,(R (R Z7292 u82 82) u118 118),Z3615,Z3615⟩⟩,⟨⟨Z967,(R (R Z5158 u102 102) u106 106),Z967,Z967⟩,⟨Z1941,Z6086,Z1941,Z1941⟩,⟨(R u113 Z2745 113),Z6888,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3763,Z7646,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4344 u106 106),(R Z7787 u108 108),(R Z167 u12 12)⟩,⟨(R u26 Z1305 26),Z5461,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2141,Z6455,Z2141,Z2141⟩,⟨Z3196,(R Z7043 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4680,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1507 26),Z5746,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2351,(R Z6648 u118 118),Z2351,Z2351⟩,⟨Z3352,(R Z7215 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4872 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,Z5865,Z1815,Z1815⟩,⟨(R u113 Z2534 113),(R Z6807 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3651,(R Z7397 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R Z1045 u22 22),Z5183,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2013,Z6139,Z2013,Z2013⟩,⟨(R u127 Z2846 127),(R (R Z6915 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3868,Z7677,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4016 u72 72) u102 102),Z7708,(R u65 Z20 65)⟩,⟨Z1168,(R Z5249 u102 102),Z1168,Z1168⟩,⟨Z2041,(R Z6200 u82 82),Z2041,Z2041⟩,⟨(R u113 Z2953 113),Z6981,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u22 22),Z4524,(R Z7833 u108 108),(R Z271 u22 22)⟩,⟨Z1388,Z5614,Z1388,Z1388⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨(R u63 Z3233 63),(R Z7113 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4773 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5774,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2378,Z6700,Z2378,Z2378⟩,⟨Z3467,(R Z7244 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),(R Z4900 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1892,(R Z6003 u68 68),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R Z6832 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3699,Z7587,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R Z7739 u118 118),(R u1 Z38 1)⟩,⟨(R u24 Z1202 24),Z5274,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2064,(R Z6232 u82 82),Z2064,Z2064⟩,⟨(R u127 Z3056 127),Z7001,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4576,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5698,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R Z2264 u12 12),Z6568,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3257 127),(R Z7135 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4810 u72 72),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5798 u102 102) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6735 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3572,(R (R Z7270 u82 82) u118 118),Z3572,Z3572⟩⟩,⟨⟨Z938,Z5137,Z938,Z938⟩,⟨Z1929,Z6058,Z1929,Z1929⟩,⟨(R u124 (R u116 Z2691 116) 124),(R (R Z6861 u68 68) u118 118),(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩,⟨Z3738,Z7622,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4240,(R Z7759 u108 108),(R u65 Z126 65)⟩,⟨(R u26 Z1293 26),Z5300,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2122,(R Z6343 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R Z7025 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5722 u102 102),Z1492,Z1492⟩,⟨Z2330,Z6616,Z2330,Z2330⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7162,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z717,(R (R Z4859 u72 72) u102 102),Z717,Z717⟩,⟨Z1787,Z5829,Z1787,Z1787⟩,⟨(R u49 Z2514 49),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,(R Z7338 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z972,(R Z5164 u102 102),Z972,Z972⟩,⟨Z1946,(R Z6095 u118 118),Z1946,Z1946⟩,⟨(R Z2776 u22 22),Z6893,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3813,Z7651,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4358,(R Z7798 u108 108),(R u1 Z213 1)⟩,⟨(R u26 Z1311 26),(R Z5473 u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2145,(R Z6476 u108 108),Z2145,Z2145⟩,⟨Z3202,(R (R Z7051 u82 82) u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z551 79),Z4694,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R Z5753 u102 102),Z1516,Z1516⟩,⟨Z2355,Z6659,Z2355,Z2355⟩,⟨Z3373,(R Z7220 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R Z4877 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1820,(R Z5954 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2540 113),(R Z6812 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3666,Z7437,Z3666,Z3666⟩⟩,⟨⟨(R u86 Z1052 86),Z5209,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2024,(R Z6150 u108 108),Z2024,Z2024⟩,⟨(R u127 Z2852 127),Z6939,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3879,(R Z7683 u118 118),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4024 u72 72) u106 106),(R Z7721 u118 118),(R u65 Z24 65)⟩,⟨(R Z1179 u88 88),(R Z5259 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2045,(R Z6211 u82 82),Z2045,Z2045⟩,⟨Z2961,Z6986,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z290 86),Z4538,(R Z7842 u118 118),(R u86 Z290 86)⟩,⟨Z1393,(R Z5656 u106 106),Z1393,Z1393⟩,⟨Z2214,Z6540,Z2214,Z2214⟩,⟨(R u63 Z3239 63),Z7120,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4777 u72 72) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u24 Z1617 24),Z5779,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6714 u68 68) u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3493,(R Z7250 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5062,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1897,(R Z6016 u68 68),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R Z6839 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3706,Z7591,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R Z7743 u108 108),(R u1 Z42 1)⟩,⟨(R u26 Z1236 26),(R Z5280 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6263,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3063 127),Z7009,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4596 u102 102) u106 106),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1464,Z5709,Z1464,Z1464⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6583 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u127 Z3263 127),Z7144,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z705,(R Z4838 u72 72),Z705,Z705⟩,⟨Z1733,(R Z5806 u102 102),Z1733,Z1733⟩,⟨Z2477,(R (R Z6743 u68 68) u108 108),Z2477,Z2477⟩,⟨Z3585,(R (R Z7276 u82 82) u118 118),Z3585,Z3585⟩⟩,⟨⟨Z949,(R Z5148 u102 102),Z949,Z949⟩,⟨Z1933,Z6063,Z1933,Z1933⟩,⟨(R u49 Z2705 49),(R Z6868 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3745,Z7629,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4318,Z7765,(R u65 Z130 65)⟩,⟨(R u26 Z1297 26),Z5307,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2131 u106 106),Z6411,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7030 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4652 u106 106),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1496,(R Z5733 u106 106),Z1496,Z1496⟩,⟨Z2342,Z6626,Z2342,Z2342⟩,⟨(R u127 Z3300 127),Z7169,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z722,(R Z4863 u72 72),Z722,Z722⟩,⟨Z1796,(R Z5839 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R Z6772 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3637,Z7352,Z3637,Z3637⟩⟩,⟨⟨Z978,Z5169,Z978,Z978⟩,⟨Z1999,(R Z6102 u82 82),Z1999,Z1999⟩,⟨Z2806,Z6900,Z2806,Z2806⟩,⟨Z3827,(R Z7662 u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4436 u102 102),(R Z7806 u118 118),(R u65 Z227 65)⟩,⟨Z1355,(R Z5491 u106 106),Z1355,Z1355⟩,⟨Z2149,Z6494,Z2149,Z2149⟩,⟨Z3213,Z7096,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z594 76),Z4708,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1534 86),(R Z5757 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2359,Z6671,Z2359,Z2359⟩,⟨Z3392,(R (R Z7225 u82 82) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),(R Z4882 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1827,(R (R Z5963 u68 68) u82 82),Z1827,Z1827⟩,⟨(R u49 Z2548 49),(R Z6818 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3680,Z7461,Z3680,Z3680⟩⟩,⟨⟨Z1063,(R Z5213 u102 102),Z1063,Z1063⟩,⟨Z2029,(R Z6163 u118 118),Z2029,Z2029⟩,⟨(R Z2880 u52 52),Z6964,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨(R Z3978 u72 72),Z7690,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3992 u72 72),Z7696,(R u1 Z4 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5219,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2034,(R Z6172 u82 82),Z2034,Z2034⟩,⟨(R u49 Z2920 49),Z6972,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4476,(R Z7817 u118 118),(R u65 Z239 65)⟩,⟨Z1370,(R Z5599 u102 102),Z1370,Z1370⟩,⟨Z2154,Z6508,Z2154,Z2154⟩,⟨(R Z3224 u118 118),(R Z7102 u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4757 u72 72),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u86 Z1546 86),Z5764,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2364,(R Z6687 u108 108),Z2364,Z2364⟩,⟨Z3455,(R Z7231 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4888 u72 72) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1845,(R Z5979 u68 68),Z1845,Z1845⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6824 u68 68) u108 108),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3689,(R Z7573 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4040 u72 72),(R Z7728 u118 118),(R u65 Z29 65)⟩,⟨(R u24 Z1189 24),Z5264,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2050,(R Z6218 u82 82),Z2050,Z2050⟩,⟨(R u124 Z3002 124),Z6993,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4554 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1419 u12 12) u60 60),Z5666,(R (R Z1419 u12 12) u60 60),(R (R Z1419 u12 12) u60 60)⟩,⟨(R Z2238 u108 108),Z6555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3250 127),(R Z7126 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R Z4783 u72 72),Z688,Z688⟩,⟨(R Z1657 u88 88),(R Z5790 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2401,(R Z6723 u68 68),Z2401,Z2401⟩,⟨Z3517,(R Z7257 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5070,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z6030,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2683 116),(R (R Z6846 u68 68) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3725,(R Z7600 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,Z7750,(R u65 Z68 65)⟩,⟨(R Z1285 u90 90),Z5288,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7015,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4610 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z5714,Z1471,Z1471⟩,⟨Z2317,Z6599,Z2317,Z2317⟩,⟨(R u63 Z3273 63),(R Z7153 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R Z4850 u72 72) u102 102),Z710,Z710⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5813 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2502 u108 108),(R (R Z6752 u68 68) u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3596,(R (R Z7286 u82 82) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z964,Z5153,Z964,Z964⟩,⟨Z1938,Z6075,Z1938,Z1938⟩,⟨(R u113 Z2739 113),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3760,Z7643,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z164,(R Z4334 u102 102),Z7778,Z164⟩,⟨(R u26 Z1302 26),(R Z5455 u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2138,(R Z6431 u108 108),Z2138,Z2138⟩,⟨Z3175,(R Z7040 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z512,(R Z4672 u106 106),Z512,Z512⟩,⟨Z1503,Z5739,Z1503,Z1503⟩,⟨Z2348,Z6639,Z2348,Z2348⟩,⟨Z3324,(R (R Z7183 u82 82) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z5857,Z1812,Z1812⟩,⟨(R u113 Z2531 113),(R Z6786 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3645,(R Z7381 u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u116 Z1005 116),(R Z5177 u106 106),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2007,Z6130,Z2007,Z2007⟩,⟨(R u127 Z2837 127),(R Z6910 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,Z7672,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4008 u72 72),Z7705,(R u1 Z12 1)⟩,⟨Z1129,(R Z5240 u106 106),Z1129,Z1129⟩,⟨Z2038,(R Z6194 u82 82),Z2038,Z2038⟩,⟨(R u113 Z2946 113),(R Z6977 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z251,Z4516,(R Z7828 u118 118),Z251⟩,⟨Z1381,(R Z5608 u102 102),Z1381,Z1381⟩,⟨Z2159,(R Z6527 u118 118),Z2159,Z2159⟩,⟨(R Z3228 u118 118),Z7108,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4769 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5770 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2368,(R Z6696 u118 118),Z2368,Z2368⟩,⟨Z3462,(R Z7238 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),(R Z4895 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5991 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6829 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3694,Z7581,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z35,Z4148,Z7734,Z35⟩,⟨(R u24 Z1199 24),(R Z5270 u106 106),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2054,(R (R Z6227 u82 82) u118 118),Z2054,Z2054⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6997,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4568,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u124 Z1429 124),(R Z5676 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2244,(R Z6564 u118 118),Z2244,Z2244⟩,⟨(R u127 Z3254 127),Z7131,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,(R Z4805 u72 72),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5795 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6730 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3546,(R Z7265 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R Z887 u22 22),Z5128,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1926,Z6039,Z1926,Z1926⟩,⟨(R u124 (R u116 Z2688 116) 124),(R (R Z6854 u68 68) u118 118),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3732,Z7611,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4228 u106 106),Z7755,(R u1 Z91 1)⟩,⟨(R u26 Z1290 26),(R Z5295 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2108,Z6334,Z2108,Z2108⟩,⟨(R u63 Z3127 63),(R Z7020 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4628,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1482,(R Z5719 u102 102),Z1482,Z1482⟩,⟨Z2327,(R Z6611 u108 108),Z2327,Z2327⟩,⟨(R u127 Z3293 127),(R Z7158 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,(R Z4855 u72 72),Z714,Z714⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨(R u49 Z2509 49),(R (R Z6757 u68 68) u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3616,Z7321,Z3616,Z3616⟩⟩,⟨⟨Z969,(R Z5159 u102 102),Z969,Z969⟩,⟨Z1942,Z6087,Z1942,Z1942⟩,⟨(R Z2750 u118 118),Z6889,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3764,(R Z7647 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,Z4348,(R (R Z7789 u108 108) u118 118),Z194⟩,⟨(R u26 Z1306 26),Z5463,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2142,Z6463,Z2142,Z2142⟩,⟨Z3198,(R Z7044 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4682,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,Z5747,Z1510,Z1510⟩,⟨Z2352,Z6651,Z2352,Z2352⟩,⟨Z3357,(R Z7216 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4873 u72 72) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z5883,Z1817,Z1817⟩,⟨(R u113 Z2535 113),(R Z6808 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3661,Z7413,Z3661,Z3661⟩⟩,⟨⟨(R Z1046 u22 22),Z5186,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,Z6143,Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6916 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3874,(R Z7678 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u72 72),(R Z7710 u118 118),(R u65 Z21 65)⟩,⟨Z1171,(R Z5251 u106 106),Z1171,Z1171⟩,⟨Z2042,(R Z6202 u82 82),Z2042,Z2042⟩,⟨(R u113 Z2955 113),Z6982,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4528 u106 106),(R (R Z7835 u108 108) u118 118),(R Z272 u22 22)⟩,⟨Z1389,Z5639,Z1389,Z1389⟩,⟨Z2191,Z6535,Z2191,Z2191⟩,⟨(R u63 Z3234 63),Z7117,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4774 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5775,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2384,(R Z6710 u118 118),Z2384,Z2384⟩,⟨Z3488,(R Z7247 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4902 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1893,(R Z6007 u68 68),Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3701,Z7588,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4164 u106 106),Z7740,(R u1 Z39 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5277 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2073,Z6242,Z2073,Z2073⟩,⟨(R u127 Z3057 127),Z7003,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4580,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u124 (R u76 Z1440 76) 124),Z5701,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6571,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u127 Z3259 127),Z7136,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z4812 u72 72),Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5801 u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6737 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3574,(R Z7272 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z940,Z5138,Z940,Z940⟩,⟨Z1930,Z6059,Z1930,Z1930⟩,⟨(R u124 (R u116 Z2693 116) 124),(R (R Z6864 u68 68) u108 108),(R u124 (R u116 Z2693 116) 124),(R u124 (R u116 Z2693 116) 124)⟩,⟨Z3739,(R Z7623 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4242,(R (R Z7761 u108 108) u118 118),(R u65 Z127 65)⟩,⟨(R u26 Z1294 26),Z5303,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2125,Z6346,Z2125,Z2125⟩,⟨(R u127 Z3152 127),Z7026,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4638,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R Z5724 u102 102),Z1493,Z1493⟩,⟨Z2338,(R Z6622 u118 118),Z2338,Z2338⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7163 u108 108),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z718,(R Z4860 u72 72),Z718,Z718⟩,⟨Z1788,Z5831,Z1788,Z1788⟩,⟨(R u49 Z2515 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3632,Z7344,Z3632,Z3632⟩⟩,⟨⟨Z973,Z5166,Z973,Z973⟩,⟨Z1977,(R Z6096 u118 118),Z1977,Z1977⟩,⟨(R Z2777 u22 22),Z6894,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3814,(R Z7655 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4360,Z7799,(R u65 Z221 65)⟩,⟨(R u26 Z1314 26),(R Z5477 u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2146,Z6479,Z2146,Z2146⟩,⟨Z3203,(R Z7052 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z555 79),Z4696,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1519 26),(R (R Z5754 u102 102) u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2356,Z6660,Z2356,Z2356⟩,⟨Z3375,(R Z7221 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z746 79),(R Z4878 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,(R Z5955 u68 68),Z1822,Z1822⟩,⟨Z2541,(R (R Z6813 u68 68) u108 108),Z2541,Z2541⟩,⟨Z3670,Z7446,Z3670,Z3670⟩⟩,⟨⟨(R u86 Z1053 86),Z5210,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2025,(R Z6151 u108 108),Z2025,Z2025⟩,⟨Z2855,Z6959,Z2855,Z2855⟩,⟨Z3881,(R Z7687 u118 118),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u72 72),Z7722,(R u65 Z25 65)⟩,⟨(R Z1180 u88 88),Z5260,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2046,(R Z6212 u82 82),Z2046,Z2046⟩,⟨Z2965,(R Z6987 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4540,(R (R Z7844 u108 108) u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1394,Z5657,Z1394,Z1394⟩,⟨Z2229,Z6542,Z2229,Z2229⟩,⟨(R u63 Z3244 63),Z7121,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4778 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,Z5780,Z1629,Z1629⟩,⟨(R Z2397 u106 106),(R Z6718 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3495,(R Z7251 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5064 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1911,(R (R Z6023 u68 68) u118 118),Z1911,Z1911⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z6840 u68 68),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3708,(R Z7592 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4180,Z7744,(R u1 Z43 1)⟩,⟨Z1274,(R Z5281 u102 102),Z1274,Z1274⟩,⟨(R (R Z2080 u72 72) u102 102),Z6279,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7010,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z375,(R Z4600 u102 102),Z375,Z375⟩,⟨Z1465,(R Z5710 u106 106),Z1465,Z1465⟩,⟨Z2295,(R Z6584 u108 108),Z2295,Z2295⟩,⟨(R u63 Z3266 63),Z7145,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4839 u72 72),Z706,Z706⟩,⟨Z1734,(R Z5807 u102 102),Z1734,Z1734⟩,⟨Z2478,(R (R Z6746 u68 68) u118 118),Z2478,Z2478⟩,⟨Z3589,(R Z7277 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z950,Z5149,Z950,Z950⟩,⟨Z1934,Z6064,Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R (R Z6869 u68 68) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3746,(R Z7632 u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4322,(R Z7768 u118 118),(R Z139 u68 68)⟩,⟨(R u26 Z1298 26),Z5309,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2133 u106 106),Z6412,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),(R Z7032 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4656 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,(R Z5734 u106 106),Z1497,Z1497⟩,⟨Z2343,Z6627,Z2343,Z2343⟩,⟨Z3317,(R Z7172 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z723,(R Z4864 u72 72),Z723,Z723⟩,⟨Z1797,(R Z5843 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2527 113),(R (R Z6774 u68 68) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3639,Z7355,Z3639,Z3639⟩⟩,⟨⟨(R u24 Z981 24),Z5171,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2001,(R Z6104 u82 82),Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z6904 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3829,(R Z7665 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4444 u106 106),Z7807,(R u65 Z232 65)⟩,⟨Z1356,Z5495,Z1356,Z1356⟩,⟨Z2150,Z6495,Z2150,Z2150⟩,⟨Z3215,Z7097,Z3215,Z3215⟩⟩,⟨⟨(R u76 Z603 76),Z4710,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u86 Z1535 86),(R Z5758 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2360,Z6672,Z2360,Z2360⟩,⟨Z3395,(R Z7226 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4883 u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1829,(R (R Z5964 u68 68) u82 82),Z1829,Z1829⟩,⟨(R u49 Z2549 49),(R Z6819 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3682,(R Z7472 u118 118),Z3682,Z3682⟩⟩,⟨⟨Z1075,Z5214,Z1075,Z1075⟩,⟨Z2030,Z6166,Z2030,Z2030⟩,⟨(R u116 Z2891 116),(R Z6966 u108 108),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨(R Z3980 u72 72),Z7691,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),Z7697,(R u1 Z5 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5221,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2035,(R Z6182 u82 82),Z2035,Z2035⟩,⟨(R u49 Z2932 49),Z6974,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,(R Z4480 u102 102),(R Z7823 u108 108),Z244⟩,⟨Z1371,(R Z5601 u106 106),Z1371,Z1371⟩,⟨Z2155,Z6512,Z2155,Z2155⟩,⟨(R Z3225 u118 118),(R Z7105 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4758 u72 72),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1549 u90 90),Z5765,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2365,(R Z6688 u108 108),Z2365,Z2365⟩,⟨Z3456,(R (R Z7233 u82 82) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),(R Z4889 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u116 Z1847 116),(R Z5987 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2575 113),(R Z6825 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3690,(R Z7576 u118 118),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4046 u72 72),Z7729,(R u65 Z30 65)⟩,⟨(R u24 Z1190 24),Z5265,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2051,(R Z6219 u82 82),Z2051,Z2051⟩,⟨(R (R Z3016 u90 90) u106 106),Z6994,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4556 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1426 76),Z5669,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2240 u108 108),Z6556,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3251 127),Z7127,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4802 u72 72),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6724 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3519,(R Z7258 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5072,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z6031,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6847 u68 68),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3726,Z7604,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R Z7752 u118 118),(R u65 Z70 65)⟩,⟨(R Z1286 u90 90),Z5289,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2104,Z6311,Z2104,Z2104⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7016,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4612 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z5716,Z1478,Z1478⟩,⟨Z2318,Z6603,Z2318,Z2318⟩,⟨(R u63 Z3274 63),Z7154,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z711,(R Z4851 u72 72),Z711,Z711⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5817 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2503 u108 108),(R (R Z6753 u68 68) u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3613,(R (R Z7288 u82 82) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z965,Z5154,Z965,Z965⟩,⟨Z1939,(R Z6082 u108 108),Z1939,Z1939⟩,⟨(R u113 Z2743 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3761,Z7644,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4336 u102 102),(R Z7780 u118 118),(R Z165 u12 12)⟩,⟨(R u26 Z1303 26),(R Z5457 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2139,Z6436,Z2139,Z2139⟩,⟨Z3177,(R Z7041 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),Z4676,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1504,Z5742,Z1504,Z1504⟩,⟨Z2349,Z6640,Z2349,Z2349⟩,⟨Z3325,(R Z7184 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4870 u72 72) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z5859,Z1813,Z1813⟩,⟨(R u113 Z2532 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3647,Z7384,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5178,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2009,Z6131,Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R (R Z6912 u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3861,(R Z7673 u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4012 u72 72),Z7706,(R u1 Z18 1)⟩,⟨(R u24 Z1130 24),Z5244,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2039,(R Z6195 u82 82),Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z6978,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,(R Z4518 u102 102),Z7829,Z262⟩,⟨Z1382,(R Z5610 u106 106),Z1382,Z1382⟩,⟨Z2161,Z6530,Z2161,Z2161⟩,⟨(R Z3229 u118 118),Z7111,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4771 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5771 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2369,Z6698,Z2369,Z2369⟩,⟨Z3463,(R Z7241 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),(R Z4897 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5995 u68 68),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6830 u68 68),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3696,(R Z7583 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R Z7736 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1200 24),Z5271,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2061,(R Z6230 u82 82),Z2061,Z2061⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6999 u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4572,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5679 u102 102),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2247,Z6566,Z2247,Z2247⟩,⟨(R u127 Z3255 127),(R Z7132 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R (R Z4806 u72 72) u106 106),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5796 u102 102) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6731 u68 68) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3547,(R Z7266 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z917,(R Z5129 u102 102),Z917,Z917⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨(R u116 Z2689 116),(R Z6856 u68 68),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3733,(R Z7613 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4232,(R Z7757 u118 118),(R u1 Z92 1)⟩,⟨(R u26 Z1291 26),(R Z5297 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2109,Z6336,Z2109,Z2109⟩,⟨(R u63 Z3128 63),Z7021,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5720 u102 102),Z1490,Z1490⟩,⟨Z2328,Z6614,Z2328,Z2328⟩,⟨(R u127 Z3294 127),Z7159,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,(R Z4856 u72 72),Z715,Z715⟩,⟨Z1770,Z5824,Z1770,Z1770⟩,⟨(R u49 Z2510 49),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,Z7322,Z3618,Z3618⟩⟩,⟨⟨Z970,(R Z5160 u102 102),Z970,Z970⟩,⟨Z1943,Z6088,Z1943,Z1943⟩,⟨Z2767,Z6890,Z2767,Z2767⟩,⟨Z3810,Z7648,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4350,(R Z7790 u108 108),(R u1 Z200 1)⟩,⟨(R u26 Z1307 26),(R Z5464 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2143,(R Z6474 u108 108),Z2143,Z2143⟩,⟨Z3200,(R Z7046 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4684,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1512 26),Z5749,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2353,(R Z6654 u108 108),Z2353,Z2353⟩,⟨Z3359,(R Z7217 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4875 u72 72) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z5903,Z1818,Z1818⟩,⟨(R u113 Z2537 113),(R Z6809 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3663,Z7422,Z3663,Z3663⟩⟩,⟨⟨(R Z1048 u22 22),Z5187,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,Z6146,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6922,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3875,(R (R Z7680 u108 108) u118 118),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u72 72),Z7717,(R u65 Z22 65)⟩,⟨(R Z1176 u88 88),Z5255,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2043,(R Z6207 u82 82),Z2043,Z2043⟩,⟨(R u113 Z2956 113),Z6983,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u22 22),Z4532,(R Z7836 u108 108),(R Z273 u22 22)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨(R u63 Z3235 63),Z7118,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4775 u72 72) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5776,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2390,(R Z6711 u118 118),Z2390,Z2390⟩,⟨Z3489,(R Z7248 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),Z5058,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1894,(R (R Z6011 u68 68) u108 108),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z6837 u68 68) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3703,Z7589,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,Z7741,(R u1 Z40 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z5278 u102 102) u106 106),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R Z2077 u102 102),Z6246,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z3061 127),(R Z7004 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z366,Z4588,Z366,Z366⟩,⟨Z1447,Z5704,Z1447,Z1447⟩,⟨(R (R Z2266 u12 12) u60 60),Z6575,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u127 Z3260 127),Z7137,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R Z4828 u72 72),Z703,Z703⟩,⟨Z1712,(R Z5802 u102 102),Z1712,Z1712⟩,⟨Z2454,(R Z6738 u68 68),Z2454,Z2454⟩,⟨Z3575,(R (R Z7273 u82 82) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z5139 u102 102),Z941,Z941⟩,⟨Z1931,Z6060,Z1931,Z1931⟩,⟨(R u116 Z2696 116),(R Z6865 u68 68),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3741,(R (R Z7625 u108 108) u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4244,(R Z7762 u108 108),(R u65 Z128 65)⟩,⟨(R u26 Z1295 26),Z5304,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2128,Z6407,Z2128,Z2128⟩,⟨(R u127 Z3153 127),(R Z7027 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4640,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,Z5728,Z1494,Z1494⟩,⟨Z2339,(R Z6623 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3298 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z719,(R (R Z4861 u72 72) u106 106),Z719,Z719⟩,⟨Z1789,Z5832,Z1789,Z1789⟩,⟨(R u49 Z2522 49),(R Z6767 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3633,Z7346,Z3633,Z3633⟩⟩,⟨⟨(R u24 Z975 24),Z5167,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨(R Z2778 u22 22),(R Z6896 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3816,(R Z7658 u118 118),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4366,(R Z7801 u118 118),(R u65 Z225 65)⟩,⟨Z1341,(R Z5478 u102 102),Z1341,Z1341⟩,⟨Z2147,(R Z6487 u118 118),Z2147,Z2147⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4698,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1528 86),(R Z5755 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2357,(R Z6667 u118 118),Z2357,Z2357⟩,⟨Z3378,(R (R Z7222 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4879 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1823,(R Z5959 u68 68),Z1823,Z1823⟩,⟨(R u49 Z2546 49),(R (R Z6816 u68 68) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3671,Z7454,Z3671,Z3671⟩⟩,⟨⟨(R u86 Z1057 86),Z5211,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2027,Z6155,Z2027,Z2027⟩,⟨Z2859,Z6961,Z2859,Z2859⟩,⟨Z3882,Z7688,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u72 72),(R Z7723 u108 108),(R u65 Z26 65)⟩,⟨Z1181,(R Z5261 u106 106),Z1181,Z1181⟩,⟨Z2047,(R (R Z6214 u82 82) u108 108),Z2047,Z2047⟩,⟨(R u26 Z2984 26),(R Z6990 u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z300,Z4542,(R Z7845 u108 108),Z300⟩,⟨(R u26 Z1395 26),Z5659,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2230,Z6543,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z7122,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4779 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1653 u88 88),Z5783,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2398 u102 102),(R Z6719 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3496,(R (R Z7252 u82 82) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z794 79),(R Z5066 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1917,(R Z6026 u68 68),Z1917,Z1917⟩,⟨(R u116 Z2680 116),(R Z6841 u68 68),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3710,Z7593,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4188,(R Z7746 u118 118),(R u1 Z44 1)⟩,⟨Z1280,(R Z5282 u102 102),Z1280,Z1280⟩,⟨(R Z2081 u72 72),Z6280,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u124 Z3101 124),(R Z7011 u108 108),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z406,(R Z4604 u102 102),Z406,Z406⟩,⟨Z1468,Z5711,Z1468,Z1468⟩,⟨Z2303,Z6587,Z2303,Z2303⟩,⟨(R u63 Z3267 63),Z7146,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,(R (R Z4840 u72 72) u102 102),Z707,Z707⟩,⟨Z1735,(R Z5808 u102 102),Z1735,Z1735⟩,⟨Z2494,(R Z6747 u68 68),Z2494,Z2494⟩,⟨Z3591,(R (R Z7278 u82 82) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z951,(R Z5150 u106 106),Z951,Z951⟩,⟨Z1935,Z6065,Z1935,Z1935⟩,⟨(R u49 Z2707 49),(R Z6870 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3756,Z7633,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,Z4326,(R Z7771 u108 108),Z160⟩,⟨(R u26 Z1299 26),Z5311,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2134 u106 106),Z6418,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),Z7033,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4658 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1499,(R Z5735 u106 106),Z1499,Z1499⟩,⟨Z2344,Z6631,Z2344,Z2344⟩,⟨Z3318,(R Z7176 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),(R Z4865 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R Z5847 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2528 113),(R Z6775 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3641,Z7356,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z982 24),(R Z5172 u106 106),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2002,Z6106,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6905 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3830,(R Z7668 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4448,(R Z7808 u108 108),(R u65 Z233 65)⟩,⟨Z1364,Z5503,Z1364,Z1364⟩,⟨Z2151,Z6496,Z2151,Z2151⟩,⟨Z3216,Z7098,Z3216,Z3216⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4712,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1536,(R Z5761 u106 106),Z1536,Z1536⟩,⟨Z2361,(R Z6675 u108 108),Z2361,Z2361⟩,⟨Z3420,(R Z7227 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4884 u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1831,(R Z5968 u68 68),Z1831,Z1831⟩,⟨(R u49 Z2550 49),(R Z6820 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3683,Z7567,Z3683,Z3683⟩⟩,⟨⟨(R u86 Z1110 86),(R Z5215 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2031,Z6167,Z2031,Z2031⟩,⟨(R u116 Z2902 116),Z6967,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨(R Z3982 u72 72),(R Z7692 u108 108),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4002 u72 72),Z7698,(R u1 Z8 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5236,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2036,(R Z6190 u82 82),Z2036,Z2036⟩,⟨(R u113 Z2940 113),Z6975,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,(R Z4488 u106 106),(R (R Z7825 u108 108) u118 118),Z247⟩,⟨Z1375,Z5602,Z1375,Z1375⟩,⟨Z2156,(R Z6516 u108 108),Z2156,Z2156⟩,⟨Z3226,Z7106,Z3226,Z3226⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4764 u72 72),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2366,(R Z6694 u118 118),Z2366,Z2366⟩,⟨Z3458,(R (R Z7236 u82 82) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4890 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 Z1850 116),(R Z5988 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2610 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3691,Z7577,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4122,(R Z7732 u118 118),(R u65 Z32 65)⟩,⟨(R u24 Z1191 24),Z5267,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2052,(R Z6220 u82 82),Z2052,Z2052⟩,⟨(R u63 Z3037 63),Z6995,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4560,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u124 Z1427 124),Z5671,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2241,(R Z6562 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3252 127),Z7129,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,(R Z4803 u72 72),Z692,Z692⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6726 u68 68) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3524,(R (R Z7260 u82 82) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5091,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z6034 u82 82),Z1923,Z1923⟩,⟨(R u116 Z2685 116),(R Z6849 u68 68),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3729,(R Z7607 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4216,Z7753,(R (R Z87 u68 68) u82 82)⟩,⟨Z1287,(R Z5292 u106 106),Z1287,Z1287⟩,⟨Z2105,Z6318,Z2105,Z2105⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7017 u108 108),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4620 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,(R Z5717 u102 102),Z1479,Z1479⟩,⟨Z2319,Z6604,Z2319,Z2319⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7156 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z712,(R (R Z4852 u72 72) u106 106),Z712,Z712⟩,⟨(R Z1761 u102 102),(R Z5819 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2504,(R (R Z6754 u68 68) u82 82),Z2504,Z2504⟩,⟨Z3614,(R Z7289 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z966,(R Z5157 u102 102),Z966,Z966⟩,⟨Z1940,(R Z6083 u108 108),Z1940,Z1940⟩,⟨(R u113 Z2744 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3762,Z7645,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4342 u106 106),(R Z7782 u108 108),(R Z166 u12 12)⟩,⟨(R u26 Z1304 26),Z5460,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2140,(R Z6442 u118 118),Z2140,Z2140⟩,⟨Z3194,(R Z7042 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4678,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1506 26),Z5743,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2350,(R Z6647 u118 118),Z2350,Z2350⟩,⟨Z3327,(R Z7195 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4871 u72 72) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1814,Z5863,Z1814,Z1814⟩,⟨(R u113 Z2533 113),(R Z6806 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3649,(R Z7393 u118 118),Z3649,Z3649⟩⟩,⟨⟨Z1023,Z5179,Z1023,Z1023⟩,⟨Z2010,Z6135,Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R Z6913 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3866,Z7674,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4014 u72 72) u102 102),(R Z7707 u108 108),(R u65 Z19 65)⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z2040,(R Z6196 u82 82),Z2040,Z2040⟩,⟨(R u113 Z2952 113),(R Z6980 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4520 u102 102),(R Z7832 u118 118),(R Z270 u22 22)⟩,⟨Z1387,Z5611,Z1387,Z1387⟩,⟨Z2162,Z6532,Z2162,Z2162⟩,⟨(R u63 Z3232 63),Z7112,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4772 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5773 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2377,Z6699,Z2377,Z2377⟩,⟨Z3465,(R (R Z7243 u82 82) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),(R Z4898 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z5999 u68 68),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6831 u68 68),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3697,Z7584,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4156 u102 102),Z7737,(R u1 Z37 1)⟩,⟨(R u24 Z1201 24),Z5273,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2062,(R Z6231 u82 82),Z2062,Z2062⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7000,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4574,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u76 Z1437 76),Z5694,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2253,Z6567,Z2253,Z2253⟩,⟨(R u127 Z3256 127),Z7133,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R Z4809 u72 72),Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5797 u102 102) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6732 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3566,(R (R Z7267 u82 82) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z922,Z5135,Z922,Z922⟩,⟨Z1928,Z6055,Z1928,Z1928⟩,⟨(R u124 (R u116 Z2690 116) 124),(R (R Z6858 u68 68) u108 108),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3735,Z7617,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4238,Z7758,(R u1 Z104 1)⟩,⟨(R u26 Z1292 26),Z5299,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2121,(R Z6342 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3140 63),(R Z7022 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4634,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R Z5721 u102 102),Z1491,Z1491⟩,⟨Z2329,Z6615,Z2329,Z2329⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7161 u118 118),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨Z716,(R Z4858 u72 72),Z716,Z716⟩,⟨Z1786,Z5828,Z1786,Z1786⟩,⟨(R u49 Z2511 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3619,Z7331,Z3619,Z3619⟩⟩,⟨⟨(R u24 Z971 24),(R Z5161 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1944,(R Z6094 u118 118),Z1944,Z1944⟩,⟨(R Z2775 u22 22),Z6891,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3811,(R Z7650 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4354,Z7797,(R u1 Z201 1)⟩,⟨(R u26 Z1308 26),Z5470,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2144,(R Z6475 u108 108),Z2144,Z2144⟩,⟨Z3201,(R (R Z7048 u82 82) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4692,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1513 26),Z5751,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2354,(R Z6655 u108 108),Z2354,Z2354⟩,⟨Z3372,(R Z7218 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4876 u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1819,Z5915,Z1819,Z1819⟩,⟨(R u113 Z2538 113),(R Z6811 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3665,(R Z7429 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u86 Z1051 86),Z5189,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,Z6147,Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6924,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3878,(R Z7681 u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4022 u72 72) u106 106),(R Z7718 u108 108),(R u65 Z23 65)⟩,⟨(R Z1177 u88 88),Z5258,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2044,(R Z6210 u82 82),Z2044,Z2044⟩,⟨(R u113 Z2958 113),Z6984,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4536,Z7839,(R u86 Z281 86)⟩,⟨Z1392,(R Z5654 u102 102),Z1392,Z1392⟩,⟨Z2212,Z6539,Z2212,Z2212⟩,⟨(R u63 Z3238 63),Z7119,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4776 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1606,Z5778,Z1606,Z1606⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6713 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3491,(R Z7249 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z788 79),Z5061,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1896,(R Z6015 u68 68),Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R Z6838 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3704,Z7590,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4173,Z7742,(R u1 Z41 1)⟩,⟨Z1235,(R Z5279 u102 102),Z1235,Z1235⟩,⟨(R (R Z2078 u72 72) u102 102),Z6252,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3062 127),(R Z7007 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4592 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1452,(R Z5708 u102 102),Z1452,Z1452⟩,⟨(R (R Z2267 u12 12) u60 60),Z6579,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u127 Z3261 127),(R Z7140 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z704,(R (R Z4829 u72 72) u102 102),Z704,Z704⟩,⟨Z1723,(R Z5803 u102 102),Z1723,Z1723⟩,⟨Z2476,(R Z6741 u68 68),Z2476,Z2476⟩,⟨Z3578,(R Z7274 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z948,Z5145,Z948,Z948⟩,⟨Z1932,Z6062,Z1932,Z1932⟩,⟨Z2700,(R (R Z6867 u68 68) u118 118),Z2700,Z2700⟩,⟨Z3742,(R Z7626 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4250,(R Z7764 u118 118),(R u65 Z129 65)⟩,⟨(R u26 Z1296 26),Z5306,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2130 u106 106),Z6410,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1495,(R Z5732 u106 106),Z1495,Z1495⟩,⟨Z2340,(R Z6624 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3299 127),(R Z7166 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z721,(R Z4862 u72 72),Z721,Z721⟩,⟨Z1791,Z5834,Z1791,Z1791⟩,⟨(R u113 Z2525 113),(R Z6768 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3635,Z7347,Z3635,Z3635⟩⟩,⟨⟨(R u24 Z976 24),Z5168,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1998,Z6099,Z1998,Z1998⟩,⟨(R Z2779 u22 22),(R Z6899 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3823,Z7660,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4428,(R Z7803 u108 108),(R u65 Z226 65)⟩,⟨Z1343,Z5484,Z1343,Z1343⟩,⟨Z2148,Z6491,Z2148,Z2148⟩,⟨Z3210,Z7095,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),Z4700,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,(R Z5756 u102 102),Z1530,Z1530⟩,⟨Z2358,Z6670,Z2358,Z2358⟩,⟨Z3380,(R Z7223 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R Z4880 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1825,(R (R Z5962 u68 68) u82 82),Z1825,Z1825⟩,⟨(R u49 Z2547 49),(R Z6817 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3675,(R Z7456 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u86 Z1058 86),Z5212,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2028,Z6156,Z2028,Z2028⟩,⟨(R u24 Z2875 24),Z6963,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3885,Z7689,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u72 72),(R (R Z7725 u108 108) u118 118),(R u65 Z27 65)⟩,⟨(R u24 Z1187 24),Z5262,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2048,(R (R Z6215 u82 82) u108 108),Z2048,Z2048⟩,⟨(R Z2986 u60 60),Z6991,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4544,(R (R Z7848 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u26 Z1396 26),Z5660,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2236 u108 108),Z6547,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7123 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4780 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1654 u88 88),Z5787,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6720 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3498,(R (R Z7255 u82 82) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5068,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6027 u68 68),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z6842 u68 68),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3718,(R Z7595 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,Z7747,(R u1 Z45 1)⟩,⟨(R Z1282 u90 90),(R Z5284 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6290,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7012,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4606 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1469,Z5712,Z1469,Z1469⟩,⟨Z2304,Z6588,Z2304,Z2304⟩,⟨(R u63 Z3268 63),(R Z7150 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,(R (R Z4842 u72 72) u106 106),Z708,Z708⟩,⟨Z1736,(R Z5810 u102 102),Z1736,Z1736⟩,⟨Z2495,(R (R Z6748 u68 68) u82 82),Z2495,Z2495⟩,⟨Z3593,(R Z7279 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z960,Z5151,Z960,Z960⟩,⟨Z1936,Z6067,Z1936,Z1936⟩,⟨(R u49 Z2719 49),(R Z6873 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3758,(R Z7638 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4328,(R Z7774 u118 118),(R Z162 u12 12)⟩,⟨(R u26 Z1300 26),(R Z5447 u106 106),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2135,Z6423,Z2135,Z2135⟩,⟨(R u127 Z3165 127),(R Z7036 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4660 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1500,(R Z5737 u106 106),Z1500,Z1500⟩,⟨Z2345,(R Z6635 u108 108),Z2345,Z2345⟩,⟨Z3320,(R Z7177 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4867 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,(R Z5849 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2529 113),(R Z6778 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3642,Z7361,Z3642,Z3642⟩⟩,⟨⟨Z984,(R Z5173 u106 106),Z984,Z984⟩,⟨Z2004,Z6110,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R Z6907 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3831,Z7669,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4458,(R (R Z7810 u108 108) u118 118),(R u65 Z237 65)⟩,⟨Z1367,Z5507,Z1367,Z1367⟩,⟨Z2152,Z6500,Z2152,Z2152⟩,⟨Z3219,Z7100,Z3219,Z3219⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4720,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u86 Z1540 86),Z5762,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2362,(R (R Z6683 u108 108) u118 118),Z2362,Z2362⟩,⟨Z3451,(R Z7228 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4885 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1833,(R Z5971 u68 68),Z1833,Z1833⟩,⟨(R u49 Z2551 49),(R Z6821 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3684,Z7568,Z3684,Z3684⟩⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5217,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2032,Z6168,Z2032,Z2032⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6969 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨(R Z3984 u72 72),Z7693,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26018 ok26018)
