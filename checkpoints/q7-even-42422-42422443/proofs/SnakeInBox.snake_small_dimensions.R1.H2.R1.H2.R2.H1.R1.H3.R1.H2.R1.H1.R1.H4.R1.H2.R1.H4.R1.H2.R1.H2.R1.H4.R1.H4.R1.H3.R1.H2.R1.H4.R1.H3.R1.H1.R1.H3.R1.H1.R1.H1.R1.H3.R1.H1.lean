import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s33189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 1062972121699680338) (lf 90117)) (node (lf 1368227) (lf 113262784872526) (lf 1062947375842558002) (lf 1368227)) (node (lf 120410416455883) (lf 112160655999004) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980484331) (lf 981902380201885782) (lf 16980484331) (lf 16980484331))) (node (node (lf 79174032212100) (lf 3506553) (lf 81367887151116) (lf 79174032212100)) (node (lf 1433647) (lf 918833289694183440) (lf 1062964968028831826) (lf 1433647)) (node (lf 48934106587207) (lf 1080977167783411752) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 122604674023432) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 7748461254658811691028) (lf 14161207443)) (node (lf 65424633258023) (lf 113254932480024) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218653) (lf 963882482523619380) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 1004403882979688484) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 8707908128071660404772) (lf 1286173)) (node (lf 68723839311925) (lf 117655797940248) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 119860189937728) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 122607492595762) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3277139) (lf 6789068426640514777096) (lf 1335435)) (node (lf 30239321546759) (lf 123158389522528) (lf 1062950674377441336) (lf 30239321546759)) (node (lf 14765629642) (lf 95661806960680) (lf 14765629642) (lf 14765629642)) (node (lf 16175194347) (lf 963883578008715342) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 89620667195420) (lf 1044926379994693644) (lf 13624369291)) (node (lf 1974447) (lf 927820693310537744) (lf 1974447) (lf 1974447)) (node (lf 66526963769431) (lf 138546787581992) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259417144) (lf 122607894986764) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626117) (lf 1134996726765027356) (lf 945837291514511380) (lf 99516339626117)) (node (lf 35737953558581) (lf 963869282075574296) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321753) (lf 1008905280631341108) (lf 6510321753) (lf 6510321753)) (node (lf 8658067569) (lf 1062972118612672548) (lf 8658067569) (lf 8658067569))) (node (node (lf 120956816408724) (lf 13691543616) (lf 8560118003799113007142) (lf 120956816408724)) (node (lf 11806492703664705601568) (lf 112160655343644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129454243881) (lf 113257751363648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375401) (lf 122607895248952) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 8117315064743311228936) (lf 10000343173)) (node (lf 57727112241189) (lf 963849490866044944) (lf 8560280143281303289912) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 102258876825640) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8657969257) (lf 1135024762164019286) (lf 8657969257) (lf 8657969257))) (node (node (lf 5301723143) (lf 107214061027352) (lf 120952453562380) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 963882480107700240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 1135019267961356334) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 860278798225293332) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 801730897652367396) (lf 14429905047)) (node (lf 35737953443865) (lf 13422297112) (lf 35737953443865) (lf 35737953443865)) (node (lf 843843) (lf 112162400829494) (lf 843843) (lf 843843)) (node (lf 3227907) (lf 1062972118746890278) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 138549404860480) (lf 1044926379995103270) (lf 1826977)) (node (lf 56630687948871) (lf 810733702887145500) (lf 56630687948871) (lf 56630687948871)) (node (lf 131957033582792) (lf 119860459274330) (lf 131957033582792) (lf 131957033582792)) (node (lf 3277107) (lf 129757338239036) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 74772696760328) (lf 13355786375)) (node (lf 10994520702000933650442) (lf 9297861653864642740240) (lf 127550328864828) (lf 10994520702000933650442)) (node (lf 12470404365078690807826) (lf 113263120072744) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056435) (lf 1004384089891045384) (lf 2056435) (lf 2056435))) (node (node (lf 10035172900632860393480) (lf 117660831105048) (lf 738671708655091732) (lf 10035172900632860393480)) (node (lf 11363464596172608782372) (lf 837755296490422296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1567305453124927516) (lf 9297996781644673400884) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067180253) (lf 1004413777510744084) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 98966985769012) (lf 90165859549220) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 113263388508184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1080973874214862906) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 105014769680426) (lf 3244301) (lf 3244301))) (node (node (lf 2214797329) (lf 117661435715670) (lf 1062942977796046890) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1080949679992602652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 1008926176720978010) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 122608834773062) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 129757338239064) (lf 155659)) (node (lf 55528894308389) (lf 1008923977362178134) (lf 909824987169898546) (lf 55528894308389)) (node (lf 120410282221707) (lf 8265069172313467502620) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980517101) (lf 1135024767532761174) (lf 16980517101) (lf 16980517101))) (node (node (lf 109960827576452) (lf 3375485) (lf 828752495148040204) (lf 109960827576452)) (node (lf 11142112669538808283150) (lf 8264952072126085890064) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106488855) (lf 1008923970718318632) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1062954524547579912) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 109964250284060) (lf 8707691946493453205524) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 131948911853592) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053652125) (lf 112162266611764) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056431) (lf 105014366863396) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 102265520652346) (lf 7453250308979743342630) (lf 33537050976269)) (node (lf 532543) (lf 1135026961187029016) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 138551887888448) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 1062954527366152242) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 6125057697579801018376) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1135039058432458864) (lf 990893079265837112) (lf 88859811120682653817520134)) (node (lf 15839494349) (lf 819754091852234792) (lf 15839494349) (lf 15839494349)) (node (lf 16040943823) (lf 981897976518230094) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 13691543619) (lf 97862440861708) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 1080943082922835984) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549291054346977304) (lf 900819992709611566) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 13872528070709319761976) (lf 14965833740) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 810733704834072708) (lf 4295295011) (lf 747687702123823140) (lf 810733704834072708)) (node (lf 35737953558569) (lf 837769590141796376) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095537184) (lf 837769590544482358) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 860288695038050342) (lf 8658034785) (lf 8658034785))) (node (node (lf 516129) (lf 117658683621440) (lf 945847186716327974) (lf 516129)) (node (lf 581699) (lf 1080949679992406044) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 117655797940288) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 1062972119954849848) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3539297) (lf 765686707470549000) (lf 1105927)) (node (lf 31338833158153) (lf 79172890460176) (lf 5906137148) (lf 31338833158153)) (node (lf 6510206993) (lf 102262634922024) (lf 6510206993) (lf 6510206993)) (node (lf 16175194345) (lf 1135030259722158176) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 107214866432024) (lf 5906137100) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 112159850692624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 6863008549512073887796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 860285395295158292) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 112161864310830) (lf 828752495953510436) (lf 18143619751945)) (node (lf 12416630964) (lf 123151745286168) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 1008906380142968886) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 860288695306485802) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 117661166649379) (lf 801734196187250730) (lf 1826971)) (node (lf 12027736546106338197510) (lf 7896026204447548293148) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 138552156946556) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 122609103093828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 74772696825864) (lf 13355901063)) (node (lf 12550791339) (lf 112159850037264) (lf 108857557303364) (lf 12550791339)) (node (lf 16309215443) (lf 131954818023464) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 860280996443275272) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 123151745310744) (lf 747678906567671828) (lf 1204243)) (node (lf 12416622771) (lf 963856087935844376) (lf 12416622771) (lf 12416622771)) (node (lf 123709890977949) (lf 963869282075672628) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980484317) (lf 1004423673115541524) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959644171) (lf 98966986227764) (lf 90165859614756) (lf 3959644171)) (node (lf 855786745484361882) (lf 131955086458904) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 112162669264954) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 1044957720505810986) (lf 3178773) (lf 3178773))) (node (node (lf 6509830161) (lf 123158993854560) (lf 7453376411968333201450) (lf 6509830161)) (node (lf 15570903238) (lf 927851484870721564) (lf 15570903238) (lf 15570903238)) (node (lf 15772246187) (lf 1080987069293920352) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 1062972120894373958) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1062977062656868447) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1008926174237950042) (lf 1062947375842787378) (lf 88255274414891845003001860)) (node (lf 129207314768011) (lf 8265123215508996046876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980484301) (lf 1080987069562355808) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885787659) (lf 3506557) (lf 1044925280483049484) (lf 2885787659)) (node (lf 11745452175) (lf 819734301314039824) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 1008926169741606952) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 122606552645644) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 112163273539612) (lf 945837291111677972) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 112161863352344) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 927840487338524724) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 1004413778584485924) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 981886984287633466) (lf 7453286337776762372134) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 131949449314328) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 123158993305664) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 105015709040696) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 738665111585325064) (lf 2483101701)) (node (lf 127005875298439) (lf 783705503086870544) (lf 8560181064089500958776) (lf 127005875298439)) (node (lf 7449731143) (lf 1008905279020367912) (lf 7449731143) (lf 7449731143)) (node (lf 16040714415) (lf 1080977168320561230) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 109964250185744) (lf 101160975794188) (lf 1206980094170578948)) (node (lf 92487031319406406334308386) (lf 927851484065415184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398278219) (lf 1008901980485582894) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 12818513932) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 13691543592) (lf 8117315080136474017828) (lf 3691192343)) (node (lf 66524279136297) (lf 1080963973643681816) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 109963377115190) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 105014501081126) (lf 8657838145) (lf 8657838145))) (node (node (lf 778267) (lf 123156241842240) (lf 1062940778772791334) (lf 778267)) (node (lf 1663171) (lf 918829991964557340) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 1080987063388209216) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326251) (lf 122609103093820) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 828737102253850632) (lf 4764803079)) (node (lf 10920724715757726105608) (lf 6862891436130552741904) (lf 108857557303356) (lf 10920724715757726105608)) (node (lf 184724396556304) (lf 113254932676648) (lf 184724396556304) (lf 184724396556304)) (node (lf 1153054011731837160) (lf 14965792828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745222791) (lf 13086752792) (lf 115454627168268) (lf 11745222791)) (node (lf 31339638579221) (lf 963849493148254224) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 8264961099116549947444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 1004403881905946644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846101) (lf 981880387217866798) (lf 828752497295687716) (lf 48932092846101)) (node (lf 1515700) (lf 13691846680) (lf 1515700) (lf 1515700)) (node (lf 1925351) (lf 927843783054721082) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 122606955495466) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 123158725419104) (lf 7453313361573549899818) (lf 1564815)) (node (lf 113812943986823) (lf 8264979100320919928860) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960491) (lf 1080977173689270350) (lf 7449960491) (lf 7449960491)) (node (lf 3506487) (lf 14965997636) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 945830694444744712) (lf 22541666230281)) (node (lf 15772115115) (lf 1008885487810969616) (lf 120952453791812) (lf 15772115115)) (node (lf 133605361377491) (lf 117661435084840) (lf 133605361377491) (lf 133605361377491)) (node (lf 2072819) (lf 1004403881100640264) (lf 2072819) (lf 2072819))) (node (node (lf 5570224147) (lf 8053350424) (lf 765693304540315668) (lf 5570224147)) (node (lf 101716973625493) (lf 1134992876326060056) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766861) (lf 1135006070465888308) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 1062972117538930708) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 837769597188259894) (lf 909817290588504100) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 981897974504865816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 981886981401952314) (lf 7315693605) (lf 7315693605)) (node (lf 3293461) (lf 122607492366386) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 13691543672) (lf 8707773023381373927466) (lf 15100813457)) (node (lf 127556839325832) (lf 1080973872201596956) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930661) (lf 1135039060915486832) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195205) (lf 1004423676739420234) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 74770817318920) (lf 1204359)) (node (lf 1026919682161262724) (lf 1135026965952036954) (lf 945857082320977976) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 9298167905236374257692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 138552156323960) (lf 7584210991) (lf 7584210991))) (node (node (lf 80396297311661228071944203) (lf 3441023) (lf 91263491948556) (lf 80396297311661228071944203)) (node (lf 16040452239) (lf 900822189719633936) (lf 16040452239) (lf 16040452239)) (node (lf 999917328870719638) (lf 123153356161064) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440295513) (lf 122606955347980) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931263069331460) (lf 1008895937198424092) (lf 81369766592532) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 819754091852234776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 963869284357554228) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 990896932388569124) (lf 1827007) (lf 1827007))) (node (node (lf 87971467575444) (lf 102265521111098) (lf 7305739406784581795878) (lf 87971467575444)) (node (lf 70922862567481) (lf 819740897712603164) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781927) (lf 963883575726948416) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 909832140437930040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 6789149491433807593480) (lf 4630618117)) (node (lf 1035927981061849222) (lf 79169132363792) (lf 945857082723811384) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 100059853537320) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211053) (lf 9298140915524447191126) (lf 7584211053) (lf 7584211053))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 4563894284) (lf 3154255887)) (node (lf 100617462112403) (lf 1080973871396290576) (lf 100617462112403) (lf 100617462112403)) (node (lf 104576584825608357357961242) (lf 1080973873409556526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 127558314950668) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 119859854393384) (lf 765702100633337892) (lf 12282159251)) (node (lf 66524816023605) (lf 963872580610506776) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 112163609296950) (lf 942181) (lf 942181)) (node (lf 141304157569248) (lf 1004418176765280294) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1319067) (lf 131948912074816) (lf 1044926379994939430) (lf 1319067)) (node (lf 1459221259480481796) (lf 900818891990007836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992019110461640) (lf 1135039055815114816) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506479) (lf 122610311200828) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79187223900077411688054791) (lf 3342697) (lf 8560117987306438590472) (lf 79187223900077411688054791)) (node (lf 10920940896786378424328) (lf 7600761199080276983824) (lf 1044946171204288572) (lf 10920940896786378424328)) (node (lf 63228026216531) (lf 131948912050216) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 127558314950719) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973581) (lf 13691543576) (lf 6567779561946705330196) (lf 1140973581)) (node (lf 33538930286629) (lf 9298167898639304491024) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 837768491032854580) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 122605479100436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 95668451344430) (lf 90164517371940) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 123158724870168) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1080966172667019322) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 909820588183773226) (lf 3326217) (lf 3326217))) (node (node (lf 2214830105) (lf 13423370360) (lf 93463052255274) (lf 2214830105)) (node (lf 118211393151111) (lf 109961632284700) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 1008923977697722454) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 129755190755396) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098481635332) (lf 3375481) (lf 8560280116893024223240) (lf 9740061028098481635332)) (node (lf 1941675) (lf 918829991159250960) (lf 1044943972181147718) (lf 1941675)) (node (lf 1728661) (lf 138552156323880) (lf 1728661) (lf 1728661)) (node (lf 16980418741) (lf 122604673859592) (lf 16980418741) (lf 16980418741))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 828743699323617300) (lf 10134659219)) (node (lf 828761849185206420) (lf 102258474024984) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980386013) (lf 1080973873812209716) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 860285396368900132) (lf 974943) (lf 974943))) (node (node (lf 12550627467) (lf 112162401181750) (lf 990882084149723172) (lf 12550627467)) (node (lf 33539064504349) (lf 1135020364117164056) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241445) (lf 1135009369001230394) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 1004411580500721714) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 963883580894396494) (lf 828760193877082162) (lf 319523)) (node (lf 50033081278475) (lf 963882480913006620) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868452) (lf 1008919579919646798) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342661) (lf 115461539430482) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 122610311200856) (lf 155653)) (node (lf 1400995) (lf 981902377450422358) (lf 945853783786160178) (lf 1400995)) (node (lf 129206509478091) (lf 1135019266753396764) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 1008923977966157910) (lf 15906726093) (lf 15906726093))) (node (node (lf 900799099506311300) (lf 3539321) (lf 81368424022028) (lf 900799099506311300)) (node (lf 25841409253391) (lf 7600869285471334072336) (lf 1062970465587003480) (lf 25841409253391)) (node (lf 65426915254355) (lf 113257751363624) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147479) (lf 1004423672310235144) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 89620667170844) (lf 828743701202665492) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 117653515862040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 981896881033134132) (lf 16980353229) (lf 16980353229)) (node (lf 2105567) (lf 90164181827620) (lf 2105567) (lf 2105567))) (node (node (lf 15944730714125) (lf 1080963977066709046) (lf 6789167522324991524902) (lf 15944730714125)) (node (lf 68723839311901) (lf 1135024762163740696) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 123158724870208) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 1004423675128807474) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3293523) (lf 666607515668217864) (lf 1597579)) (node (lf 30239724199943) (lf 1135030262339436640) (lf 891813885987291192) (lf 30239724199943)) (node (lf 15839371466) (lf 109962840096808) (lf 15839371466) (lf 15839371466)) (node (lf 16175194343) (lf 9298122896727891165262) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 10939293736) (lf 828755793682972684) (lf 13624500363)) (node (lf 1974417) (lf 963849490866372624) (lf 1974417) (lf 1974417)) (node (lf 53332287348761) (lf 8855247898978539700270) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259286072) (lf 12818284556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 990873288056700948) (lf 10537312389)) (node (lf 31339772813353) (lf 1008905279020367896) (lf 31339772813353) (lf 31339772813353)) (node (lf 8657838173) (lf 1080962874669400116) (lf 8657838173) (lf 8657838173)) (node (lf 8658067553) (lf 860280998456541222) (lf 8658067553) (lf 8658067553))) (node (node (lf 120957017759892) (lf 13691805760) (lf 8707691956389057855526) (lf 120957017759892)) (node (lf 11806492703664705568800) (lf 927827290380107804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 981902372551442496) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424553) (lf 1044940129259290680) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 8560036922513145774088) (lf 11074084997)) (node (lf 31338833174537) (lf 981863889643962384) (lf 8707908139066776682552) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 112162668757032) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 1008926171352268890) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 107214463729688) (lf 127550328635404) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 981896878617214992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 8265105211006091182126) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 1004393986301149204) (lf 16846315739) (lf 16846315739))) (node (node (lf 963870385950048390) (lf 837765199141748782) (lf 801730899531415588) (lf 963870385950048390)) (node (lf 66524816023593) (lf 13690732568) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 8265069186607118663734) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 860285396771553322) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 138551552344128) (lf 1062940778773020710) (lf 1269911)) (node (lf 47834057990151) (lf 9297969746852769595420) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033566408) (lf 123158994157664) (lf 131957033566408) (lf 131957033566408)) (node (lf 3309875) (lf 108864469516356) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 990866690986704904) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 837748699420753936) (lf 129749620555836) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 117661166649384) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1990867) (lf 860277697908342792) (lf 1990867) (lf 1990867))) (node (node (lf 9731956873) (lf 119859854393368) (lf 8560027921910960783380) (lf 9731956873)) (node (lf 11363464596172608782356) (lf 85766202163224) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 15101305051) (lf 109963242897460) (lf 15101305051) (lf 15101305051)) (node (lf 17249050861) (lf 1004418175557320724) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959660571) (lf 109964250480692) (lf 990882084149493796) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 117661435084824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1597603) (lf 1135017069743407162) (lf 1597603) (lf 1597603)) (node (lf 3293453) (lf 122606955724842) (lf 3293453) (lf 3293453))) (node (node (lf 4362346521) (lf 117661435977814) (lf 909820588183814186) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 85769960554524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1080983770759037018) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 1004423676470984774) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 1044957723861254236) (lf 77978150488493595035746308)) (node (lf 10773132748219717271556) (lf 117658683899990) (lf 945853784188928050) (lf 10773132748219717271556)) (node (lf 129206375243915) (lf 8043744272225569259548) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175177933) (lf 1008926176989413466) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 3391869) (lf 90163980304396) (lf 1138699)) (node (lf 11142328850567594852366) (lf 8855247882485865283600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834326425623) (lf 1080981565829988392) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 105013292728332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 112160655302684) (lf 81368424349716) (lf 1220629)) (node (lf 101717107957911) (lf 8053391384) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811278492) (lf 1135019268364009524) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056415) (lf 122606552907812) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 107214866481210) (lf 8117333095634495160358) (lf 51129237020685)) (node (lf 516155) (lf 1080987063388209176) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 113263388508224) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1062972119552196658) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3490135) (lf 6789140484234552836104) (lf 1089541)) (node (lf 100617059360903) (lf 138549404860536) (lf 1044936275599589432) (lf 100617059360903)) (node (lf 1695823) (lf 98960341893160) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9298140911126400680014) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 107212047581200) (lf 101159096745996) (lf 9887580933094851559428)) (node (lf 32439284424723) (lf 79172890787856) (lf 32439284424723) (lf 32439284424723)) (node (lf 1549304248486510616) (lf 837765192497971246) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056315) (lf 122608834625548) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 10939269160) (lf 747687702660694052) (lf 1237015)) (node (lf 35737953558553) (lf 100059853537304) (lf 35737953558553) (lf 35737953558553)) (node (lf 140752589668572) (lf 918836590779252790) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034753) (lf 1004403883113906214) (lf 8658034753) (lf 8658034753))) (node (node (lf 778273) (lf 117660831105088) (lf 91265371176998) (lf 778273)) (node (lf 614467) (lf 85769960357916) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 1080983764853276736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 12818350140) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 7453250292487068925960) (lf 1006706695)) (node (lf 57728185999397) (lf 1134986279256260624) (lf 120952453627964) (lf 57728185999397)) (node (lf 7583948817) (lf 1135009369000722472) (lf 7583948817) (lf 7583948817)) (node (lf 16175177961) (lf 122606552866852) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 4295254040) (lf 127550328700940) (lf 13892722831)) (node (lf 1482805) (lf 1135019265948090384) (lf 1482805) (lf 1482805)) (node (lf 138003407855771) (lf 819754092523339828) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 1004400583371014164) (lf 16846119099) (lf 16846119099))) (node (node (lf 48930482233365) (lf 112163273687086) (lf 7305739405685070168100) (lf 48930482233365)) (node (lf 12416630964) (lf 131948912050200) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 1080963974181027894) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1004403883382341674) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 117661167542358) (lf 828755793951522858) (lf 1237135)) (node (lf 12027736550504384708614) (lf 837755296893321244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 963883583377424462) (lf 7315742795) (lf 7315742795)) (node (lf 3408183) (lf 115461539381316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3441009) (lf 1044909887320522760) (lf 13356032135)) (node (lf 11745452171) (lf 927820693310341136) (lf 111056580591684) (lf 11745452171)) (node (lf 14430134419) (lf 13422755880) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 860285394489851912) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 123158389325848) (lf 747678907909849108) (lf 3422724115)) (node (lf 99517816152213) (lf 981870486713761816) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 1008905279020466228) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606910172) (lf 1044940126843371540) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 107214464286772) (lf 1044925280483311652) (lf 6107389979)) (node (lf 1126004372998078634) (lf 13691191320) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1135019268766662714) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 860288695843356722) (lf 3195157) (lf 3195157))) (node (node (lf 6510092321) (lf 123158994116704) (lf 7748542331546732412970) (lf 6510092321)) (node (lf 13490503816) (lf 963880281889751068) (lf 13490503816) (lf 13490503816)) (node (lf 9224444023324234301610) (lf 123158725066848) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 1004418179181199434) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1062977070374420584) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1008926176385433690) (lf 101159633649720) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 981870488727535644) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9298240007368016167116) (lf 123158993502304) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5033271307) (lf 3539325) (lf 765703198936973324) (lf 5033271307)) (node (lf 16040452267) (lf 900819990696345616) (lf 16040452267) (lf 16040452267)) (node (lf 135804116164807) (lf 1080983764853276712) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 105014500835340) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331474) (lf 963877533110681628) (lf 81369766526996) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 963865983540641816) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 8043744285419708792884) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 1004418176631062564) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 1008908582051905594) (lf 801731999043043366) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1135039055815114776) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 131955086458944) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 122607895085112) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8117306057544056471560) (lf 4630585349)) (node (lf 819750800901554310) (lf 810727101253746704) (lf 8707755016679445807160) (lf 819750800901554310)) (node (lf 5302181903) (lf 1080962874132037672) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 8265123247394833252438) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094371930116) (lf 112161125957648) (lf 990893079265738764) (lf 1206980094371930116)) (node (lf 92487031301390908245950482) (lf 963880281084444688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978131) (lf 95665565204526) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332443) (lf 14965997580) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838675991) (lf 113260637044776) (lf 8560036937906308562980) (lf 5838675991)) (node (lf 66524279136281) (lf 100063611633688) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668512) (lf 112162400370742) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050865) (lf 122606687125542) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 123151745310784) (lf 909818389160558630) (lf 188431)) (node (lf 1728707) (lf 6715425576528734748700) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 123153356161088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359023) (lf 122609640030268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 828737102790721544) (lf 2617368583)) (node (lf 10920940896786378440740) (lf 702640711002193936) (lf 1044943972181000252) (lf 10920940896786378440740)) (node (lf 184725470298128) (lf 117653516058664) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986896979) (lf 12818571332) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 13422059544) (lf 120952453791756) (lf 13892706439)) (node (lf 33538661834789) (lf 8265123208911926280208) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029609626) (lf 8855256909476329340980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 81368088805396) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 8117396144929766834212) (lf 48932092846089)) (node (lf 1531963) (lf 113263120072728) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 963872580610555962) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 105014769516586) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 123158725681248) (lf 828755795830571050) (lf 1826959)) (node (lf 127008023060679) (lf 8855274910680699322396) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 113263120416846) (lf 8255266891) (lf 8255266891)) (node (lf 3522871) (lf 122610311200836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79790579942186610048679940) (lf 3539313) (lf 990866690986934280) (lf 79790579942186610048679940)) (node (lf 15771984011) (lf 1080943082922639376) (lf 127550328864836) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 123158993305640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980533429) (lf 105012487749640) (lf 16980533429) (lf 16980533429))) (node (node (lf 3422773267) (lf 10939727896) (lf 7453250299084138692628) (lf 3422773267)) (node (lf 12416622757) (lf 95660598951960) (lf 12416622757) (lf 12416622757)) (node (lf 121510733389981) (lf 112163609280564) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 860278799299035172) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 100066497396790) (lf 8560199067492894195748) (lf 14698127515)) (node (lf 35738222026805) (lf 1008919572671741976) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 9298140900131284402234) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 105015306387506) (lf 3326229) (lf 3326229))) (node (node (lf 123156108116112) (lf 13691805816) (lf 1044928579018358826) (lf 123156108116112)) (node (lf 15570903176) (lf 109961632743452) (lf 15570903176) (lf 15570903176)) (node (lf 1639371844329750628) (lf 138551887888504) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227973) (lf 1044946177043005514) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 74772696367112) (lf 1335431)) (node (lf 1368103) (lf 1080987066810892384) (lf 101160975827000) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298239962830412316700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 8043744299713359953998) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 3473791) (lf 91264028819468) (lf 11476787339)) (node (lf 131403384971431) (lf 9297996761853464100880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553951382) (lf 1135030259721961512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024345) (lf 105015306240012) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 1044916484390289428) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 98960341893144) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 8855419039062914973748) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 1004423674189283364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 990879889489084564) (lf 107214866939962) (lf 7453313359374526644262) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 837755296490520604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 981897974504865856) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1004413779926663224) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3277149) (lf 747672308961034248) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 109960826650640) (lf 8707809059874974351416) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 109963377033256) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211049) (lf 8855446079352376918102) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 108856349261836) (lf 5301739535)) (node (lf 133602945179827) (lf 109960827437072) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357895706) (lf 927853685101936686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 129757338238988) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 123156241842216) (lf 7453250307880231714852) (lf 14429642899)) (node (lf 31339638497305) (lf 1008908577555300376) (lf 31339638497305) (lf 31339638497305)) (node (lf 827427) (lf 1008916279908368438) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 122606687289382) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 131954482479168) (lf 1062940778772856870) (lf 1319063)) (node (lf 1459221259480481796) (lf 918833290499489820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033582820) (lf 138546787582016) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522863) (lf 127556167467068) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 8707691939896383438856) (lf 9597689991)) (node (lf 1400875) (lf 8043483056850111528976) (lf 115454627168316) (lf 1400875)) (node (lf 50033618214931) (lf 8053588008) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 105012487356424) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973577) (lf 13691805720) (lf 6789140490831622602772) (lf 1140973577)) (node (lf 33538930286613) (lf 1080943083460100112) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 900822192135553076) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498287898684) (lf 105013293121556) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84628054252196339615170568) (lf 107214061633582) (lf 891802890870947876) (lf 84628054252196339615170568)) (node (lf 67623924883483) (lf 131954818023448) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925315) (lf 102262634971194) (lf 1925315) (lf 1925315)) (node (lf 3522827) (lf 909820589593149482) (lf 3522827) (lf 3522827))) (node (node (lf 2214830097) (lf 138551888470140) (lf 909820588183748650) (lf 2214830097)) (node (lf 127007486173319) (lf 112160655540252) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 1080981571735781462) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 129757338239044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421956) (lf 3408249) (lf 738671705165299724) (lf 9740061028098951421956)) (node (lf 15906201765) (lf 6715425569931664982032) (lf 1062958370959065158) (lf 15906201765)) (node (lf 1810581) (lf 963883575726948392) (lf 1810581) (lf 1810581)) (node (lf 2072757) (lf 1004411577682149384) (lf 2072757) (lf 2072757))) (node (node (lf 10403094675) (lf 810737553593761820) (lf 828743699860488212) (lf 10403094675)) (node (lf 1499191) (lf 4295295000) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 109963243356212) (lf 15101304989) (lf 15101304989)) (node (lf 115457138689183988937637950) (lf 1004400584444756004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 112163273752630) (lf 1044925280483475492) (lf 14698111115)) (node (lf 68723570860085) (lf 981902372551442456) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941733) (lf 13691846720) (lf 1941733) (lf 1941733)) (node (lf 3391773) (lf 1004413779524010034) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1008919577168183374) (lf 8560118010396182773810) (lf 352291)) (node (lf 12175256455500754599946) (lf 981896879422521372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1080977173957705806) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 122609640079442) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 127558314950744) (lf 548869)) (node (lf 1466531) (lf 981902379597906006) (lf 97862441009202) (lf 1466531)) (node (lf 113813212455051) (lf 7896134290838605381660) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177957) (lf 1080981572004216918) (lf 16175177957) (lf 16175177957))) (node (node (lf 109960357789828) (lf 3187075) (lf 81369766199308) (lf 109960357789828)) (node (lf 61026049810471) (lf 7896017190651223769104) (lf 1062977062656868440) (lf 61026049810471)) (node (lf 48934106587159) (lf 1135020364117164072) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 1044940126038065160) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 85766403784732) (lf 8117396136133673811988) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 119852807553048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 1008918478797406260) (lf 14832738461) (lf 14832738461)) (node (lf 2105535) (lf 105014366797860) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069837) (lf 107214598504502) (lf 765703200144965670) (lf 51129237069837)) (node (lf 68723570810909) (lf 1008926169741606936) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 131954818023488) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1044940128856637490) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3342675) (lf 666607517547266056) (lf 1335443)) (node (lf 56628540203047) (lf 1135030264486920288) (lf 945857082321043512) (lf 56628540203047)) (node (lf 129757137707210) (lf 112161863352360) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194319) (lf 8265123242996786741326) (lf 16175194319) (lf 16175194319))) (node (node (lf 909820593553129611) (lf 10939293760) (lf 909820588183601164) (lf 909820593553129611)) (node (lf 16107552912) (lf 981863889644290064) (lf 16107552912) (lf 16107552912)) (node (lf 66526426882073) (lf 810743598491795502) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543862660726840) (lf 14965768204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12147990677) (lf 95668450738216) (lf 6272640672762163413028) (lf 12147990677)) (node (lf 31339772813337) (lf 1080962874132037656) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321697) (lf 9298239976024551850036) (lf 6510321697) (lf 6510321697)) (node (lf 8658067521) (lf 860285396503117862) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 113260637044800) (lf 91264028999718) (lf 270363)) (node (lf 1597507) (lf 963856087935942684) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1008923970718318656) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457321) (lf 1044957721445335096) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 8707610875103090622472) (lf 11074183301)) (node (lf 57728185999399) (lf 1008885487810838544) (lf 108856349327420) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 1008908577555300392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 1135026961187274842) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 100066497314840) (lf 108856349327372) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 1008918476381487120) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733373595) (lf 963865985822670894) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 860280997248581652) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 95668450885678) (lf 8560090981101837107236) (lf 13745439023113)) (node (lf 66524816023577) (lf 113254932676632) (lf 66524816023577) (lf 66524816023577)) (node (lf 106994141370981130044981282) (lf 8855401025763917086774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1004400584847409194) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 13691846819) (lf 8560280133385698639910) (lf 1269903)) (node (lf 12027736550504854511682) (lf 6863008536317934354460) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 131955087179888) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 122608834625604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 1044909887320457224) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 79169132494864) (lf 1044956066809086012) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 119860189937704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990835) (lf 1004392885984198664) (lf 1990835) (lf 1990835))) (node (node (lf 10805715081) (lf 123151745048600) (lf 6789149498030877360148) (lf 10805715081)) (node (lf 101716973740197) (lf 109961631989784) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890977997) (lf 112162266153012) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249050845) (lf 105013293285396) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 112162266964020) (lf 1044925280483246116) (lf 6107144219)) (node (lf 138001260109995) (lf 119860458373144) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1008918479200059450) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 1004423674591936554) (lf 3326221) (lf 3326221))) (node (node (lf 6509830169) (lf 119860459233370) (lf 93464394498090) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1134992876326354972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 119860190183514) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 1044943978019749958) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1062972122370768988) (lf 1106053)) (node (lf 10773348927599102173218) (lf 117660831383638) (lf 990889780731117618) (lf 10773348927599102173218)) (node (lf 129207314800843) (lf 8265105201110486532124) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 1080983771027472474) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 3416479) (lf 90164517175308) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 810727105817378832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426780905495) (lf 117655797940264) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 122605478772748) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 112161126055964) (lf 891794094777925652) (lf 29139004465171)) (node (lf 135802102669491) (lf 138546786926616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 8265069185507607035956) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 1004411579561197604) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569877) (lf 109964250529850) (lf 801731997163995174) (lf 51131384569877)) (node (lf 516151) (lf 123153356161048) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 117661435084864) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 105015708975160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3211609) (lf 738665109706276872) (lf 872488965)) (node (lf 127005875364007) (lf 702640708586242064) (lf 1062950674377506872) (lf 127005875364007)) (node (lf 5302214727) (lf 109963242799144) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 1008919574282502222) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 783715955024183312) (lf 101159633616908) (lf 1206973497100812292)) (node (lf 63225878470707) (lf 1134986279256588304) (lf 63225878470707) (lf 63225878470707)) (node (lf 1549304248956297240) (lf 918836590242381870) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 8389615731) (lf 115461539381260) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 4496818216) (lf 7453232293481722200100) (lf 1677910035)) (node (lf 66524816023607) (lf 109963377033240) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709958095008) (lf 837769594302578742) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657969249) (lf 105014501015590) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 119857706909760) (lf 990883183661121574) (lf 221207)) (node (lf 680003) (lf 1134992876326158364) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 119854821228608) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260715) (lf 14965833788) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 765686709349597192) (lf 1543577607)) (node (lf 57727112224777) (lf 702640709391581200) (lf 127550328700988) (lf 57727112224777)) (node (lf 7584096273) (lf 13422297128) (lf 7584096273) (lf 7584096273)) (node (lf 17248952557) (lf 122606687084582) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222795) (lf 10939269144) (lf 108857557303308) (lf 11745222795)) (node (lf 33538930286643) (lf 927820696129224720) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675210) (lf 900819993112264756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 828743699524943892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 927837191689322542) (lf 7453313358275015016484) (lf 31337759285257)) (node (lf 12416630964) (lf 8053587992) (lf 12416630964) (lf 12416630964)) (node (lf 1876163) (lf 109963645550650) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 105014769451050) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 119860190535770) (lf 828755794488393770) (lf 1564823)) (node (lf 118211393167559) (lf 900822190524940316) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 981897981886939214) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 122609640030276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 891787498916200456) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 963849490866176016) (lf 1044946171204288580) (lf 15772016811)) (node (lf 16309248211) (lf 138551887888424) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 1004400582565707784) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 131952334995480) (lf 8560036929110215540756) (lf 5570207763)) (node (lf 12148170917) (lf 1008892084880637976) (lf 12148170917) (lf 12148170917)) (node (lf 16980353243) (lf 1080962874132135988) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 1044957719029415956) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 1135006073083625524) (lf 1062939679261229092) (lf 10537361555)) (node (lf 1126004372998078618) (lf 138552156323864) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258149) (lf 8265069188806141919290) (lf 7047258149) (lf 7047258149)) (node (lf 3227925) (lf 1004403883919212594) (lf 3227925) (lf 3227925))) (node (node (lf 10805813393) (lf 131955086876784) (lf 8117477213021594533930) (lf 10805813393)) (node (lf 127556839325832) (lf 981894680399265820) (lf 127556839325832) (lf 127556839325832)) (node (lf 1941613) (lf 1135030264822464608) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 111063492919370) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 738665108095467528) (lf 1597573)) (node (lf 12148056197) (lf 119859854639194) (lf 891813885987225656) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 8855446047466539712540) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1135030265090900064) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3359103) (lf 801731996492808204) (lf 2885902347)) (node (lf 11745419407) (lf 819734305072136208) (lf 11745419407) (lf 11745419407)) (node (lf 135804116066455) (lf 119854821228584) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 122606686879756) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836929063844724740) (lf 981874339434151964) (lf 1044916484390223892) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1008901980485435416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 8265105214304626065460) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 105014367027236) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 1008913531397734458) (lf 828753594928267302) (lf 121506572230805)) (node (lf 1564847) (lf 138546787581976) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 13691191360) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 891817741928415288) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 8560027915313891016712) (lf 1409392645)) (node (lf 1035927981531652258) (lf 819734300642705424) (lf 909828285704781880) (lf 1035927981531652258)) (node (lf 100949364644899552838074382) (lf 1135006070465789992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 8855419057754612645974) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 112163273441296) (lf 1044936275599491084) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 981894679593959440) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961290) (lf 112163609231406) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332411) (lf 122610311200780) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691175955) (lf 113262784528424) (lf 8707610890496253411364) (lf 3691175955)) (node (lf 35737953542185) (lf 102258876825624) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 1008906378532094006) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 1004411579695415334) (lf 17249050849) (lf 17249050849))) (node (node (lf 778263) (lf 123158389325888) (lf 91265371242534) (lf 778263)) (node (lf 178127595151426) (lf 6862999529118679597084) (lf 178127595151426) (lf 178127595151426)) (node (lf 132506789404873) (lf 1135030259721961536) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440943) (lf 12818513980) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764917767) (lf 3228009) (lf 828737104132898824) (lf 4764917767)) (node (lf 10920940888539839889416) (lf 900805697044971536) (lf 111056580591676) (lf 10920940888539839889416)) (node (lf 184725470445584) (lf 119852807749672) (lf 184725470445584) (lf 184725470445584)) (node (lf 7986896947) (lf 122609640030271) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 13423108120) (lf 127550328864780) (lf 13892968591)) (node (lf 33538661834773) (lf 9298140877041540218896) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 819754096281436212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553852) (lf 105013293056020) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84626873552489231146975240) (lf 1008913530592428078) (lf 8560118002699601379364) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 117661166649368) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 981886979388473402) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 122606955561002) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140627507527822) (lf 131954818703472) (lf 8560118005998136262698) (lf 8191210140627507527822)) (node (lf 118210990497927) (lf 837755300651417628) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266859) (lf 1135020369217814606) (lf 8255266859) (lf 8255266859)) (node (lf 3359035) (lf 127556167467076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 1044909887320686600) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 79172890591248) (lf 129749620555844) (lf 8633913991695749628042)) (node (lf 1810643) (lf 131955086458920) (lf 1810643) (lf 1810643)) (node (lf 1990837) (lf 122604673794056) (lf 1990837) (lf 1990837))) (node (node (lf 5570256915) (lf 13087211544) (lf 6789203541226405904404) (lf 5570256915)) (node (lf 12416622741) (lf 98959536488472) (lf 12416622741) (lf 12416622741)) (node (lf 139103053766813) (lf 927851486481334324) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 1004393987374891044) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 107214598045750) (lf 945846087607533604) (lf 12550627475)) (node (lf 35738222026781) (lf 1080977167783411736) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906709733) (lf 9298167921729048674362) (lf 15906709733) (lf 15906709733)) (node (lf 3375385) (lf 122607492431922) (lf 3375385) (lf 3375385))) (node (node (lf 1335331) (lf 138552156643452) (lf 828760191998033970) (lf 1335331)) (node (lf 1663051) (lf 1135017067730141212) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 963883583645859918) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260741) (lf 1044957722653294666) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3293521) (lf 1044909887320064008) (lf 1597575)) (node (lf 30239724216359) (lf 1080987068958376032) (lf 990893079265771576) (lf 30239724216359)) (node (lf 130306960629963) (lf 1134992876326813724) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449927727) (lf 8265105228598277226574) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 3506559) (lf 909818389160312844) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 109960826978320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 131949449314344) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 122607492284428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312403) (lf 1080953531236483100) (lf 891794095985967124) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 109963242799128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 981883682867068980) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 1044940127917113380) (lf 2105473) (lf 2105473))) (node (node (lf 990879889489084564) (lf 1135009371618508858) (lf 828753596807315494) (lf 990879889489084564)) (node (lf 11806492703664705601592) (lf 85766202261532) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1008919572671742016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 1004418177973239864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 747672309497905160) (lf 4630683653)) (node (lf 31338833174565) (lf 112159849906192) (lf 1044936275599753272) (lf 31338833174565)) (node (lf 1071978770998051014) (lf 112162400288808) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 9298167937122211463254) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301723147) (lf 107212852920344) (lf 111055640952844) (lf 5301723147)) (node (lf 102816485367955) (lf 1135017066924834832) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825607806998102042) (lf 1008918478394753070) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 860277698713649172) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 131952334995496) (lf 765702102512386084) (lf 12282159239)) (node (lf 66524279119913) (lf 102262634922008) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 109963377573942) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1004423674323501094) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 10939727936) (lf 891803991590617126) (lf 1319055)) (node (lf 1459221259480481796) (lf 8264952078723155656732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080992019110461640) (lf 113263389507662) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 127558314950716) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 74771354583048) (lf 10134560903)) (node (lf 32438747488267) (lf 8264843985735028801552) (lf 1044950569250865212) (lf 32438747488267)) (node (lf 63227757748243) (lf 138546787123240) (lf 63227757748243) (lf 63227757748243)) (node (lf 13651140118578511626290) (lf 122604673400840) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1140957193) (lf 113262784528408) (lf 738671706776043540) (lf 1140957193)) (node (lf 31339638464533) (lf 85764591550488) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718605853) (lf 918836590645035060) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599021) (lf 122605479165972) (lf 16980599021) (lf 16980599021))) (node (node (lf 84628054252200188107210760) (lf 1135002774548742190) (lf 909817289648865316) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665770) (lf 13422755864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 1135009369000771642) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 1004413778987139114) (lf 3178765) (lf 3178765))) (node (node (lf 4362346525) (lf 113263389204558) (lf 990885382684377130) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 981870486714056732) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 117661166927958) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 1004413780866187334) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110510650499207) (lf 3424633) (lf 747678904554258444) (lf 110510650499207)) (node (lf 1941669) (lf 810727102059282448) (lf 945866978328461386) (lf 1941669)) (node (lf 14765670548) (lf 981897974504865832) (lf 14765670548) (lf 14765670548)) (node (lf 1876149) (lf 909832137216704520) (lf 1876149) (lf 1876149))) (node (node (lf 12013707411) (lf 878300893853155356) (lf 7305739396888977145876) (lf 12013707411)) (node (lf 31339772796967) (lf 13422100504) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218701) (lf 1135017069340753972) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105595) (lf 828752495617966116) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 1062939679261392932) (lf 14698373275)) (node (lf 68723570860061) (lf 1008923970718318616) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876133) (lf 113263120072768) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 1004418177570586674) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 1008919579315667022) (lf 97861098766386) (lf 417827)) (node (lf 12175328513094792527882) (lf 1008918477186793500) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 113263388852302) (lf 16175177963) (lf 16175177963)) (node (lf 3211591) (lf 1004423677276291154) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 129755190755416) (lf 90119)) (node (lf 1351717) (lf 1008923975214694486) (lf 1044932977064706098) (lf 1351717)) (node (lf 129207314784459) (lf 8043708243428550230044) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 117661435363414) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 109960827576454) (lf 3219847) (lf 747687700647411724) (lf 109960827576454)) (node (lf 61026049810447) (lf 8043591143241168617488) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426915254343) (lf 981902372551442472) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 1044957718224109576) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 107212853215260) (lf 8560117993903508357140) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 123151745089560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 1080976072835465268) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 122606552842276) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 1135007172595253302) (lf 765703200681836582) (lf 33537319477261)) (node (lf 1564735) (lf 119854821228568) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 13422755904) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 1044957721042681906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3359063) (lf 8559955857719852957704) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 131954482544752) (lf 101160975892536) (lf 88859811120685952419553314)) (node (lf 129757137707210) (lf 95665565057064) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194287) (lf 8855419053356566134862) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 13423370275) (lf 97860561813516) (lf 15944059559947)) (node (lf 1466419) (lf 1008885487811166224) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 6863008546213539004462) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 12818350092) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12147925125) (lf 102265520603176) (lf 6789149506826970382372) (lf 12147925125)) (node (lf 66524279136309) (lf 98964099989528) (lf 66524279136309) (lf 66524279136309)) (node (lf 8657838169) (lf 1135006070466347060) (lf 8657838169) (lf 8657838169)) (node (lf 8658034801) (lf 1004400584578973734) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 113262784528448) (lf 909818389160493094) (lf 270359)) (node (lf 565315) (lf 1008892084880736284) (lf 565315) (lf 565315)) (node (lf 66527500738601) (lf 1080981565829988416) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522857) (lf 1062954527768805432) (lf 3522857) (lf 3522857)))) (node (node (node (lf 90169886703749) (lf 3514795) (lf 6789167505832317108232) (lf 90169886703749)) (node (lf 57727112241161) (lf 1080943082922508304) (lf 111055641018428) (lf 57727112241161)) (node (lf 7584096335) (lf 1080966172666970152) (lf 7584096335) (lf 7584096335)) (node (lf 16175194349) (lf 1080987063925211232) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 107214597963800) (lf 111055641018380) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1080976070419546128) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139035) (lf 1008901982096457774) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250203) (lf 1004396185324437524) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945346069) (lf 107214061174830) (lf 828752495416639524) (lf 48929945346069)) (node (lf 66524279021593) (lf 117653516058648) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892581) (lf 963870383869182006) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 828755794152849450) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 113263121031246) (lf 8707908129171172032550) (lf 1564827)) (node (lf 12027664488512300269574) (lf 918834390011133980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 13691846776) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 111063492804676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 1062924286098374664) (lf 11208417415)) (node (lf 90068884532267569981440010) (lf 109960826781712) (lf 1062977062656868412) (lf 90068884532267569981440010)) (node (lf 14698602707) (lf 123158724870184) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 1004393985495842824) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 123156241842200) (lf 747678906030800916) (lf 87970662170760)) (node (lf 101716973740181) (lf 112160655245336) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 927840484519837748) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 122605479329812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644179) (lf 112163273736244) (lf 1062939679261163556) (lf 3959644179)) (node (lf 138001260044443) (lf 123158993305624) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 1080976073238118458) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 1044940128319766570) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 123158993305635) (lf 1044928579018194986) (lf 4362346513)) (node (lf 128106595147913) (lf 112163609083932) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1135026966287581274) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 1044957722384859206) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1062977068226936936) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1135024766928781398) (lf 1044932977064869938) (lf 10773348921001831055364)) (node (lf 120410416439435) (lf 963856090218020892) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676941) (lf 1135026966556016730) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812045835) (lf 3441021) (lf 90165859352588) (lf 1812045835)) (node (lf 11745452199) (lf 9297969740255699828752) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1135024762163740712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 105014366601228) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 112160655564828) (lf 909808493555843092) (lf 29139004497941)) (node (lf 101717107859607) (lf 95661806960664) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 8855364995867386429492) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 909832139095752740) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569869) (lf 112162669617210) (lf 801731997700866086) (lf 51131384569869)) (node (lf 516143) (lf 1135030259721961496) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 119860458373184) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 122607895019576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 738665110243147784) (lf 1409359877)) (node (lf 127005338427527) (lf 79167521751056) (lf 891813887195267128) (lf 127005338427527)) (node (lf 5302214671) (lf 112162266054696) (lf 5302214671) (lf 5302214671)) (node (lf 16040911023) (lf 9298167932724164952142) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094371930122) (lf 107212047908880) (lf 891813885987192844) (lf 1206980094371930122)) (node (lf 92484965266054652776169490) (lf 112163608985616) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 112161863499822) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 122609640030220) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 13423370280) (lf 747687704002871332) (lf 1677910023)) (node (lf 31339772715033) (lf 112162400288792) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564941984) (lf 9297996782744185028662) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 122606687060006) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 119859854393408) (lf 1044926379994873894) (lf 221199)) (node (lf 1630403) (lf 6862972507520915324956) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 1135026961187029056) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 122608834625596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 801715506368626696) (lf 2617319431)) (node (lf 57728185999369) (lf 6641530507245635469328) (lf 129749620391996) (lf 57728185999369)) (node (lf 184725470445646) (lf 13690732584) (lf 184725470445646) (lf 184725470445646)) (node (lf 17248952553) (lf 122607492390962) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 4496818200) (lf 111056580591628) (lf 13892706443)) (node (lf 31339638579237) (lf 8265105194513416765456) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191345281055680184474) (lf 918834391621746740) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 860288693830090772) (lf 2072701) (lf 2072701))) (node (node (lf 48929945329673) (lf 963865988708352046) (lf 7748461263454904713252) (lf 48929945329673)) (node (lf 1515702) (lf 138546787123224) (lf 1515702) (lf 1515702)) (node (lf 1876131) (lf 112162668806202) (lf 1876131) (lf 1876131)) (node (lf 3457287) (lf 93464864194602) (lf 3457287) (lf 3457287))) (node (node (lf 1826967) (lf 119860190797914) (lf 7305739408983605051434) (lf 1826967)) (node (lf 127007486189767) (lf 918836589034422300) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960523) (lf 1008919579651211342) (lf 7449960523) (lf 7449960523)) (node (lf 3473719) (lf 12818513988) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3482023) (lf 909801897425715208) (lf 1122313)) (node (lf 12550758539) (lf 981863889644093456) (lf 115454627168324) (lf 12550758539)) (node (lf 14698569875) (lf 113263388508200) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 860288693024784392) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 131954482479128) (lf 6789167512429386874900) (lf 3422740499)) (node (lf 12148170901) (lf 85769960259608) (lf 12148170901) (lf 12148170901)) (node (lf 14832853149) (lf 98964100087860) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1062954525352886292) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 1135014320561684532) (lf 891802892078989348) (lf 10537361547)) (node (lf 1126004372998013082) (lf 963883575726948376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 8043744288718243676218) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 105015306321970) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 131955087138928) (lf 8560199070791429079082) (lf 15100813469)) (node (lf 127556839325832) (lf 1008916278163537948) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930667) (lf 131954818089072) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 122609103208522) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 828737101985054728) (lf 1138823)) (node (lf 15369412773) (lf 1135026963804553306) (lf 909828284765143096) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 1008892086491807772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 131955086524528) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3383707) (lf 828753594659684364) (lf 5033517067)) (node (lf 16040452263) (lf 837748699823554576) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 1080987063388209192) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1112522164304265398) (lf 105014769303564) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182836931262867980292) (lf 981891931620196380) (lf 1062930883168141332) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 95665565057048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 8855401024664405458996) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 122606553071652) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 1080966176089964602) (lf 828753595465138214) (lf 121506840682645)) (node (lf 35738222010401) (lf 810733698323644444) (lf 35738222010401) (lf 35738222010401)) (node (lf 16577781959) (lf 138552156323904) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 1004411580903374904) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 8707601867903835865096) (lf 2483134469)) (node (lf 1035923583015338118) (lf 837748699420622864) (lf 8560199078488010473528) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 837769590141796392) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 981902374564741206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1062950674377408524) (lf 1140973575)) (node (lf 102816619602099) (lf 1008916277358231568) (lf 102816619602099) (lf 102816619602099)) (node (lf 104575551798932480008470554) (lf 1008916279371497518) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255266875) (lf 127556167467020) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838921751) (lf 119857706909736) (lf 6789167521225479897124) (lf 5838921751)) (node (lf 35737953542169) (lf 112162668757016) (lf 35737953542169) (lf 35737953542169)) (node (lf 876645) (lf 100063611715638) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 1004413778718703654) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 131952334995520) (lf 990883183661187110) (lf 86441664369572614215221262)) (node (lf 178125514752004) (lf 810733699129049116) (lf 178125514752004) (lf 178125514752004)) (node (lf 132506789388489) (lf 131949449314368) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457327) (lf 14965997628) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 8117396129536604045320) (lf 4765048839)) (node (lf 10920940896786378440712) (lf 918820095554453520) (lf 990902974870536252) (lf 10920940896786378440712)) (node (lf 1728595) (lf 123151745286184) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 122610311200831) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187857) (lf 13423370264) (lf 6125057704176870785044) (lf 1187857)) (node (lf 29140480991253) (lf 1008885489422041104) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 9297978767246163886132) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227422780) (lf 81370236289044) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054144109948558278664) (lf 1080959579020197934) (lf 8707691955289546227748) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 119860189937688) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 1008908577555349562) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 1004411579963850794) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 13423108216) (lf 8707691958588081111082) (lf 1318945)) (node (lf 127008023109831) (lf 9297996768450533867548) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 981902379933450326) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 127558314950724) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3252619) (lf 1062924286098604040) (lf 9740061023700435124228)) (node (lf 1400997) (lf 1134986279256391696) (lf 1062977062656868420) (lf 1400997)) (node (lf 14832787605) (lf 13691191336) (lf 14832787605) (lf 14832787605)) (node (lf 2072805) (lf 105012487815176) (lf 2072805) (lf 2072805))) (node (node (lf 5570453523) (lf 89620666974236) (lf 801722103438393364) (lf 5570453523)) (node (lf 12148056213) (lf 100059182333976) (lf 12148056213) (lf 12148056213)) (node (lf 15101305037) (lf 1008916279774150708) (lf 15101305037) (lf 15101305037)) (node (lf 974959) (lf 1004396186398179364) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 109964250497078) (lf 8560235096289913225252) (lf 14698111123)) (node (lf 68723839311931) (lf 113257751363608) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908965) (lf 9298239979323086733370) (lf 1908965) (lf 1908965)) (node (lf 3424537) (lf 891817741525762098) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 138552156905596) (lf 828760192534904882) (lf 303139)) (node (lf 58829979639883) (lf 927853683893977116) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 981897982155374670) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293509) (lf 1062972121162809418) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3162451) (lf 6124985639985762959368) (lf 1204363)) (node (lf 25841275035655) (lf 123156242038880) (lf 1044936275599523896) (lf 25841275035655)) (node (lf 129757137707210) (lf 837765192095219752) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449731119) (lf 8855401038958056620110) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 3539327) (lf 990883183660941324) (lf 11476885643)) (node (lf 1433745) (lf 112159850233872) (lf 1433745) (lf 1433745)) (node (lf 9076798001593970114710) (lf 1135039055815114792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417176) (lf 105015708942348) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12147925139) (lf 107212853674012) (lf 909808494495481876) (lf 12147925139)) (node (lf 1515577) (lf 112162266054680) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 8855446060660679245876) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1044957720103157796) (lf 8658067577) (lf 8658067577))) (node (node (lf 120957017759898) (lf 13423370304) (lf 8117396146029278461990) (lf 120957017759898)) (node (lf 96718788228421268288241696) (lf 109961632088092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1080977167783411776) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 105015709204536) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 747672310840082440) (lf 4630814725)) (node (lf 22542605918217) (lf 927820693310210064) (lf 1062950674377670712) (lf 22542605918217)) (node (lf 999912930287337614) (lf 100063611633704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969261) (lf 1080981566367072342) (lf 8657969261) (lf 8657969261))) (node (node (lf 3154239495) (lf 95668450738200) (lf 5906071564) (lf 3154239495)) (node (lf 133603213615283) (lf 927853683088670736) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439179) (lf 112161863958574) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 1004392886789505044) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 138549404860456) (lf 6789203550022498926628) (lf 14429642887)) (node (lf 66524279119897) (lf 1135009369000722456) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 1008918478931623990) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 1044957720237375526) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 13087211584) (lf 909818390100131878) (lf 1564833)) (node (lf 1630279) (lf 8855247889082935050268) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 117661436018774) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227955) (lf 129755190755388) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 891787497708158984) (lf 11208302727)) (node (lf 58827831894059) (lf 8855139796094808195088) (lf 120952453791804) (lf 58827831894059)) (node (lf 63228026183699) (lf 13691846696) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023667) (lf 860268901815189512) (lf 2023667) (lf 2023667))) (node (node (lf 2214731789) (lf 117658683621400) (lf 738671707312914452) (lf 2214731789)) (node (lf 33538661720085) (lf 810733698323546136) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 837768494790950964) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 1004411578487455764) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054252200188107194376) (lf 837768497676632116) (lf 945846087204700196) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 138551887888408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1008916280176803898) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 1004418177033715754) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 113263389466702) (lf 1044928579018129450) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 1008892084880932892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 1135024767264325718) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1004418178912763974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 828743699054886924) (lf 110510650499205)) (node (lf 15839084708) (lf 900818891184701456) (lf 1044946171204403274) (lf 15839084708)) (node (lf 1761367) (lf 1008919572671741992) (lf 1761367) (lf 1761367)) (node (lf 138554707312820) (lf 1004418174752014344) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 30239992635415) (lf 13690535960) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890863261) (lf 927853685504589876) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105591) (lf 860288694903832612) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 8560280132286187012132) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 1080981565829988376) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 117661166649408) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 105015306551346) (lf 3522845) (lf 3522845))) (node (node (lf 1351843) (lf 1080977171206242382) (lf 1044932977064640562) (lf 1351843)) (node (lf 12175328519691862294538) (lf 1080976071224852508) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127639757) (lf 1135020369486250062) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227975) (lf 1044957723190165586) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p33189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c628b853081a30ebc06845638ac64dca995c57d26554b2e28d92caa5a70e4c969539d80824dac094539b90861dde43f8776a7334a8411c859107dd08de2cd82368f071e0c0db5397807a0ef29cad34307794e4e07683baa72315dc2dd938f8aa619fa3d1c87f0f4520ae423882a8f9b21fc3e6538d846608d4006854704310346035859b07c9033606880cd00514e2e2aa801d262930ee28787310a5114be27c852e965b4e2c5968afd065630ea596c34116594e2e5a08d31065e31329c4c17b018a07529c3c5750b7d1dfe3f6877ea6ef07ac9bb53858d820daa9c1c5910b7d2cae31186210ac92bde421887d90fe21f2198c33116562bec1968af696570d141998c3886630d1c198834316554e062c885baa6ff017c9bec04101014dbe3de87ee87770e9c01e811526860eea61fcc3f26dd4dee28d869107a612729bccb5d00e22aea9bbc50f0e6214a498383a0a6eb0ec42f48564a6e7155400e823886db0e441b65371808634de02f80808f631f7c3d84c3f9a6e0d041958c3e9a6f316c1978d36a6df2ccc585832916994db600a801d01014dae00c8080a6d3017c11c53678b32165438d42b383fa0aca9b2c6c106d935a66ca8c0106ea35a297ec73325f92cb6596832916814d8e42b8757907a1d5a9b0c93511ba0d044d3535f8402164411a535d81720a321b7c39106dd4d6e1c886c106dd4d660b8819ea6af1c7c36b53558ad616ba317c62f0c561592255c48109554d4e0fd809104c914ce39b8532a6a312942518deaa69f15ac1dd4cd5a5521d7258cd29b16324d3c665834519a94d3e195833319dd2c6694d8b2716320cb458d534d808a04a2406c3ab0bae20349a443b980720ee29a5c3910cc219941b5534983f6025c13252d58ade17341d381fb012200e496a47f7907a1fda9a3c57d0cfd1dc641e8770a68b193c324871aa6871fe43b9c7df0ee54d062a885530d994a862cd92a0a67f1c343848707045a0c740e5829c8883145c0658440a67b18641c780b9051521a6445888d10d14cee392839ea65707fc17b932aa6730e9c1dcc56f07714cde04892dea66b4aa43c65333875e147428d83e4a663054c0a790faa65f025c131532d889602b23dec8850f790bc60ff82f12657011410c53298196039a993d3270492090c8955327a32e08fc8a45325820e11ca182c38d06094c8e01983b900ea4c863a987f0a6070e24981531f80660ee298ec3af00ca03541f24237840201ac14b8236a63711342238abea6331f843d9c8970f654c5e0df81d101cd1dee446877aa56f129c95b41b38d0a06ca35dc6bd0d76159298ac201046d4a8610092a0a627179420b841300421b0c2b253118aee16ea987c6bf09ea1baa986c16509754c2e30c821d05194ab628e80d525594c26361846d09a14c1e3f48845908e2112982c38d06524c0e0f583a283670e3410e8619051a06cc18353018d7205ac1af52ff87221b2497ec6210e35068e28b84fb0a5d06860d081b903454b6e2a292db0bed4bee0758116a5f30d041978d32a5ef15b410852f58b12015c1e552f3813e155c2aa855104ea05d401452f1847e4bbe10792ed80ee1e3c3a9c8870ea51cf639e857724794bae2e59234a5d31b0438d52e78e921e42972c18102514b8e41388970ee94b86126820ea5bf00b496ec0dd0159217e3f9863d0e871d0c42f85f2876b0e9c1da52db90b62214425420d83ee083296cc1f7006e084a96bc5cb0be50ef61d383bca5a317342f952cf877217dc410c7f30e9321dc42f473da5a21cf42be9151244e00fc0fb85670a9e151c7cf8fa10426083c120824d233a415402f8237052a1d2488182df24351ea696787a88e93153c2a68041005203e407280808e7b15f48a89227007e0e9c2b383b90afa45442bd923f0116005c913803f03ee159c2a785470fde1fdc39e87490f521e541078241233a08dc14782811042474a968c7950e921fdc2be9151244e00fc96852d584ca1ea439e87ef07794b4e34a814106314b461d385670779201640292cf910a1fba966c18b01614b2e34a814109354b260ef81b70a521e0444b883ea58f045c962c7930edf21943b752c3836e20cc4468782a58302b495fc44b0be54af640288850eb94aee099868302ba1a9c95cc779108e220295bc38d02621a1418386a70f92225c43c40898d7e1342043c089001a021a958c5170a6517e61d892b08beb17e429b85f4a56b03e409452b38b9617da958c5e90146105a957c6c906d503ee29e85ac81f303ec07c81d4a55b18c42205299840a0bbc94c479f8a3a11023a6c74d0f3d4aae44288048ff71cf43fd52a9910a1ea2403c7fd100d20862e682628e8b1d1441048538b060f2239fc73f10a51f063a287c08ffb1cfc3fe480d87fa20343d7479b910e1e6a406c74910191e6644287988f7f1efc3d5c8770f554a9e002800308c504ee09d813f00514a9609e813900514a8e35f817309a14a860358238a53f14642008440a53b1f5444b888887430e241d0429181360a4413a529ba5364a7419f832716554a7694d8d37064a2d3294dc33906420cdc599529981fa199416252978376070c0cf529596d6384c2518e06a52705bc0b98418a51b05c40b7928ca52306f40e2819e841f07dc107528f89622792946c0fd0052157c163528ba43e18f491052899b86113455743b7874e0eda943c1eb073d) (ReplayFast.packedGroup 6 0x21141c4850f089a112426f8c3b1a4633ec6888d09257618949fc80b5087a0f3468c944b1a3a13ac210544b8fbe059435781b7090a12e2a24c96b12d2112467d8d111a12189430386510b6a16dc35d94488a5f1cd429754498a061baaa23c3cd07d1068e0f78737034551161d0819328871df43f454418a0610a2a1fd40f0779140639a8500a87b011410c436182c60d82a1dc16d02de00a21b0c37d06c150e60b6811d033950de37f87070dd550d62fb94338eca218aa18c27504fd50be39a86c10dd550b6346871aa85719a438d54298c3e0a2aa13c5af284b1cfc3c754238d920dba98fc4d709b24c7c0cf53ef87064fba1b0c6b106c1508639b8530a83f1c94a0ec3a128371b64a0cc8510fc5505e0b993d0a82b4e6c0ae54138246066a9d7c73509fa4ebaa08c2a706bd503e3cb87f8a81b0e7ca05d3ab02b95026952831aa80f1b2c26a54058c0a1592a01c6d90eff1dfc449540182d61ae41b053ff88024ff668e86af0dad4fee0b584baa7f30fd420092b71a394fde1e78564a7eb017c98a53f38b224c529f8c13302b94fbe39283a08a0307bc2808530a7db13fc29853eb8e6e4f1a9f4c17309a54f9e2cd83e2a7cb13fc9f1c1ef0a594f860e280e6a7bf13dc9eec1f10a594f6e0b284dd27b31abc25d53d789ae14b29eac1ef09f614b29e9c50327694f4620084d2a79f4e8497385f6a79b101405253cb88024ab29e4c40102fa1b2c26953c789ee14aa9e2c3cd08864f0e387849ca78307749dfc72f07414ef60f892b0a7771d9c3f453b98e620e829dbc04304314ed6308842890e71fac43953b38e761fba9d8c4d70a554ebe0f88530a75b010c991452f83e214ba9d5c7790fd14ea61518a8ca74f0a8c69153a58c3e0a329d1c59126d14e663a287f4a7131abc25c535d822e0024058534f8a521b644288840a67714848a852bb8c4a4dcc95d879ea65f0114991c57904314c7e0b98d1ca627016c02e81d4a61b163c982c5750b754bf60db884ca5ef189422152f18aea4e02967c6250ca14b261e6849ca57734741fa92b78d5e214a946c723250f137c2944c3f8eee057244fc50f259122761d392ce913708049cc4899874e4c8a44bc03125e1225625292ba911b0ccc95b488b840a4a32297c5170a5d221e28c9388910b00cc9a746bd8d7a4bf2406c097101921fe1c7935c90ef0cc461f487587124cea437c3a7263d21b62eb932e90a7144498648478752214a41ec1f725ed0ff63989304855f0ec498941fd83fa0aba105c1f704150e8e1c483a285170e3c145426583f60992133c1fb04cd098e0fd8262878b0ea41e243cb87520f2a183c38d060d08a60fc8228844f07e4113428d871e0a32144c38f05110eae1d583fc86070e34181435d87160d72108c1f7042109860fd8260842707dc10942b583fa0ad2158c1fd056120de1c49286873f0e241cf439d87120e721cdc38907351fb601e83b688c70eb423143c787520f1a1e4c3a9079111861d68460896f144425b44bb8a2212ea25ac51109691d6e3f6875a81331fb404c47eb8fda1faa3eec7ed0fb91f4e3f687d28f771fb43dd47a78fda1e9a0dbc847036d1df6423877c902b211c40a47df908e20da3b3c8470ecd1de6423877880171f7c00547978fbe1e5a3b2c7df0ec91d663ef87588e8f20f43a3481d907a20723b1c83d0ec5208e41e882280b321bc02c486590de21b2409c86f10251ede43787b68f4b21bc3d2482990fe20a2428c88d111520ce44688328faf22343eb47c7911a1f1a3c5c8970f151d2e44b874a9063225c4184827912e209a408c89710211f5644b87d48f93225c3e4483b90ca20ea417c865105d206e43b881a901321dc404476190ee1d82416c8871059206644388188f1322143c4473b910a1cea40fc885103d1bee44d86fa909f227c37d484d913a1bea425c8990df51e2e44a86fa8cbb21d432e4545909a15123c4c84b0a891e1e42885448f0b213c2a241b78f1206da3c0c787036d1d6e3c581b68e9f1e140db474b8f0206da04cc75b013101663a7805880171d2c00547478e8e002a3a0c74100151cee39d800a86c70e2c1b1435f87160d7a1b0c38b06c112f628884bc8973144425c448f8a26123a248c513092110d628a843487f70eac1fd43ff87560ffa232c3ad08c914a62878528987707ac61d538587224e12044c519011114ce28b8532a6d308049b4537584064dd29b2c39126c94c0e3989302a693175c9a453258cde4c929d0c57125b14e7e0f781a2a6030e2c98052f587524bd2984c51926114abe1c892aea54713d4951429d872a0a7210cc1ff0431111628e8444899b1464266441b8762106a20ac3b10829104e1d88412887f147421f443d8a3a10f2221c51d08850c5e1c9831686370e4c18d431d87260c721b8c39106e10dae1c8836a86d30e441b44239840208e211ac201046908ee100823a8523080c14842c1840a0b02162c205058911ce1d984728467080411943e3875e0f8a24fc51b093d127628d849c8937146c24d431587260c5218cc39306310b2610282c88587081416142c7840a0b1a13ac20304e90f961d783e487c30ebc1f043dd875e0f721efc3af07bd105e1d8841688330ec420c44978a36125a24cc51b09314dce312929e89ab146426a44d18a321342267c519099d134e28c84d2a5270ec4949452d8a2e14b2295c5170a55)) (q (ReplayFast.packedGroup 6 0x24ca67c7950ec602c2a66c56d299700fca64d43f0425531e03083e2a98b025c2eb83fea987024c05854c18312045aa5fc3910726041e083866f05913cb62ee86129e53082c792cbc301593c8e000800304ca1efc15a4ec18f76213a749d4bf1d823a4c38681bf038e09dc79681991e46062479294c105e63ca2792cf2d0e1a0e447928bcaa9833cb4386839129820ca47928b9aa9833cb4386839107262f14792c35505da3c92a5fc2f70e1933861ba8ce0a97b024405854bb86aa52e62e6935297871d843c84bb7976e2ed41bb8bc2a58b0454962883ca95f160ca56c0510795529e01d8cd7822a4b141084ccf8b064d52665c03f28f5332632d80f708c52ece0a881148e1b0e441c9870d294a3c92386d4af1de60e4ca5694a71e5a0e4c665839119921c34382835506ee0dd47918cd7176609e43758509199d52bea538391072652dc79294af199209dc79683551e4552de1c8839305860b042a594b580220862a53c3930692529aa59c7970425529ea538f2929660ca41978b1aa9672bd41958c2aa9630e4c1a454a7a94e52bc77954a7a94e3c941c994ad859e52b2a57d4a71e4a0e4c9958ec105a252b61a48f28a957010ca54c57d0431529e1c88393294b199416154a387260e54a50c05f0465123e252848ea93f0e2c358878aa93b06f40e28198a937526c671837719b5526e1bd83811a9952663e487e0956352645588dcf08962ada558c44d088e2ac2a4ccab91ba211246f45497807e52561da9493a81e083a1b1c6b902d60d8aa15c66d2855524635886d8a91f00ec1054d558ce219dc3174cfb99f6355c27b8d4e9aa706f43cf4cfba91e2f2c26b9491152e33ec2268d5899f7135c23a948f1796353c27585031aba524454b8d550d5e05940ef8d5b0c160a846558cfb10a635461fa842299f702e41c787290a1e20e4418875b107e04ac2948449094235346a88cfb1aa552461518d5b03be356462085a9166a1ca425383470a522bdc354548f8a0a353aa46c1ed033d522e027803300f2522699083b6a90f05f436584d0a90b03140638028a7774eec1d1548382c61ac41af44fd89fa1cd4a40c6110dd551fe349831ca8fb137c0c9448f82661a0c247547b8ae60ef2688c37d1a21390625384a31c8151e6952802905720c6215ec2bd06d951de34283330d4151d682d814f2211374e6f784471ba551ce2238bf0a8e3129c250849716a951be19981310d0a0c1aa36cb5928d74d446ec54698282127aa33c4d915e105760f2815c9bbb51946ee84a716a9519625084a316b9518e34186a2820b129c94a4101820a04040ea546188ce125aa2fcb6d09be2b9aa1cc1250331504e26e83fe9c63078c1c08725066e0e7a56dc505282650e40144acd959a391c56d84491c612b36566844d089638b2566cad7088e2b32a2ec63101aa110a9e6c0cf27994fde3eb87e2a7a34c6414553b983d64ee29b2c17126c917fe3d987e10745170e28186bf08024f4433b84cd083e071423685ff27ee10fa2e0c5c10a8e170aa2dc467093551663a794578eee0552a2ac57b0cfd514e0278228a89b1abc36c4d199a320642a01c13906291a2e10d82a7063904de09b868aa7ff050424e468b8a260e2c34582a9060a1f4c42753a988ce1c1c268537387660ec426752bb803204a2693c4011a4d434e0bb81d49ae31df40c84d278dfa1c04691c4d31a4307143cf4d1d8d621abc6b84d198efa1f6a688c1630d62500c0c94d098eee1d3a67dc3cd093133be0e284d299bf119c9654bc180720ef4546c0ad12d71d943fc49698e7e1fc20abcd2327522f04a268d23284234840f484491a1233ec6888625151a349c4b4896b19be06f49e4844319de2c9c68e83cd09b23464251813318760684421810b0eee055c06e90d2951b2f04a268d2328424aec690496b978251344b4935919bd25a64b4837719dd25a65468bc103da51344b5896919f643060d09291033e515c0734a8d9782513469194211a422a3486092bb1a4d4c7e38686eaa1832a3486081bd263e33ba860d0c115194c7e5e0944d1a46508469081e927721f8c4288723089234443128d0926e61e7c68e84d927fd43066918bc1289a508469084491a22189467d896b12d20684948819f263e4304221816d02de03741e880290082418aa10c1ef2841348e6919453151a51546888bc103da51344b5896919f64ca40d0819f28af010403e943aa8ab2f040f6944d088e14b46905453a89a2f0422693e31a41502ea0583a2a89b34242828bc0a7fb1b24138836ea7f301049898028994b4c4c0404bc1994a4ff45e093dd1a412f066848bc11a4e4ff49da53a788ae11f25e0cd09194a2f046888447274d2f065e08cef03ba4fbc3f487df09be4ff49fc8420a7fb342428193fca89307c429953fd9a122f0467781dd1a4e4fbc3f188510e4a0e0c26b84eb27f93296652944d151a514c6918733289214ac6905453889a3484a28c7350a554f4635f93d0a89b32945468d0909fa34842268d2325771ccca244ca59a4e3424546944d257634846528d23289f1cdc295533d880214b429581b90dfa134a652c44b1a2251345e08ca509ba347492bc401084132962258d11289a2f0467781dd27de1f843d987e90fbe1c941c193f9255a495c2128ca50bda4cf4a0e86b11019513695d8d2109ee342295dcbc119de07749f787e90fbe) (ReplayFast.packedGroup 6 0x83c74855539d56034474a55518a321474aa7c5dd0825553603083de999f15ac28d851d199e3aac0688e950b0a16baaa5c7230db55526365817d06dd528e1c1837d1669507639286af283951ce2b794a2a7cf01ac9f35467a8e62fa2575caeb28ce2bb2974c73325d1551e4b485acaa8b15ac9f0c69d048a16ba568c1b927c12b3e5678ad090471dc44118115094a118aaa1c5912a4d550614793148f87024c3e147d78fae0d7aa9fc2b50f7e52e23c8c0930b961e42a9ec58f07c154ee38484ccaa731c3c32855378d7e1332963c2df03124b1c10955358bd21062a12d425041d54ce06e80b2aa63024c056552f8b9654b631e85f2aa57024c2e583aaaa53160c02883c8908f1194a138846aa4f0c2411c55258b0a514aa91c309058954863b98114a8d31a54a34551587ba0f9403083f2a99309bc0bc83689e4703dc16982b52a2a084a3c9c7930a7208343c692a90f7a53223c9c2b11e461f043c9820aaa3f00ec1aa80eb04ca1eb495487c10f1a0ad429c8212aa3b3a6c96082d31d45546e9cc83bca9930ac40fe85430012099276ace8f1d163a9ca6492c105a60b5c76a54c98ae600fc7648f6f05be5322a8cc5732a2f00fc10955158f7a1e32a89d3ef0e961f82a22c1dd2889540e07b865b08c953c63f588829ae735cc6ba84db17ad3c6639586a311061fac1d14d2f8e560e8a5e2c391072634a46978383178933ee1c1837d19f63c62a5bc3910726199417682c2a91f0b94a5b4e8b9d160e441c9866505860bb47474e8b854e08ec7458573294a0b2c17482ef1f223b6c11e803b29ce523c3ca8771022a05447e754eb8b9a528e1de88210be53dde1de8eada732118a745cf771d16528c7568ea6a9cf03a4a814ead847600fc11e82dd04221e543b894bf1d5a03b408a81511d61535e0278e76a9473a7c7eac3910726199417482c280e7013c0a680729eef0e4c94c4f31854616f211dc23b1e611f0e25883fe8e1b062ca5e423b8f863f5411d870d049a528ca758e6a9e6308ec7ea856d1e623ddc018820f0f1a1e543c787fb0eae1cfca704f77a9ae3f5411d856d0e1a083c3ca87f7077a539a798c7c30e1a3cc47bb54ef81ba53a2a70c58300a216b403b844b079150fe10692e7a5ce17ca9b1c5830c7a16b2749d2b30b963a4a7e1c07726c616b23e1d4d70e1a1f0ca738fd50e1a3cc47e18583047615b4126805129c11f0ea6b823b1faa15b4a1f824d29261f0aa1fd4d704763f542b6870d287e084c16994f0a87f08ec7ea856d287d535e11d8037007e3a9a7eac70d29463f54a6b823b040e54027ead4d704763a14018870d1faa083c1098249059653ac7c282d329dd3f56a6b87950fee1f0c7ea5511885a024c1d547c3847600c41de423b8e1a528c11d87c31cc600b4747550d8b0616b2777c8610ec653a211dc23b0f863c22403c807075530e6a5d87af0ec652f23e1d4d70e2e1c1413e86510e1a528c13dc395262e0a9211dd4d70e1a528c13d8f1d1d0a08ec437827729d609f43f78f671f0a403c7dd8eb7255252ea13dd4fd04f61c341ca8635054a528c98b427b8e1a0e541c98233072208d42a8801704ea15fc024856b29460ef413d8e6918721f0c7a4427b872a1c341c982350afe15ac1de87f10e7e16ac13d870d072a0e4c11a854704fa53ac1de87ef25525434a888eef05e23dac7c694bb1f4d3bbe7778ed529763b22a88ce8b05e23a7aa86c1fb0e1a0e541c98233009253ac1de87f90eca0e9ca8680eb0016024474f950f87260d3aa86ce9b1ede542e0c494bc98731fc439f87f90eb20e4c1278b2900f24d541a28c38aa130b5c7b5550781da0452a82c3551ea5540e1c8839329f319941644fe58122024c7a994df1f8d39de01983bd264201da594c24f00661fe43f887590e7e01e419993548f531d6403c43318f520ef213dc393066108ee73b8fd50ade403c3e1823b04f63d9a3e1c20107260e54179938c847739dc7ea8f311fca528c74280330a723e8c3e1823b1f0a53e47dd47c39f463a141c8839305960bb417b8f851f763bac1aa814d01d62cd459482b506521f0c3ab94fa9cef528c1008391037e071c1c983950ad639dc1198235271a4caca7580170aa20bcc76d8f731d4e066413a8f911f5605340c48f5306aa2b82a7cc2cd29f15406a80856d0ad63c22a80cfd50ae63c72a7fc5510c2553f61c98877069e3bfaa7dc05100f153e61c8835507de336aa7bc5590cfd53d61698faaa9e71cec3ae80a8a9e3528c73954ef872653bc1a48fa2a9df09347394f779eee53ae1c88393072a53ac11954ed807e50fc10854eb80320b242a98234a9c701440a680788583538c107423b87220e4c1ca82c30582154c00c823aa94b0e441c994a51ee553a604880aca9cf528c73b54e58ff61fbc1de54e380661e543fb9338a9c3083c3c687950f1e1fec3ab873f079601e42d784a51f9d537e1c8839529bb17a40518274a9b750942d654d98b9a1e22082d2951c0604145b154d79de61c32a65c5d707554a5623f9295094212945b354278e8a200256bc56d284e20f2567c4a5094e2b3a568cad11492128c56b54138a2a030c0db52c581d60b5c9624f3187260e542cd806b04753bce1c9839526bd3a4e049941301611c367498ef30e1a0b2c79892c18ae6532a3c8c78d0f2a1e4495587630e924b041d554d58492534e0a98078a9a3))) (q (q (ReplayFast.packedGroup 6 0x146c28e8f3b01a23f82728c0411ba7017c0424c119e5e03447d7480ba6563c4a05bc053016e3ba477080931dba15ac01c83bd0ff21d94058870d831e3b621fdc56d25b103d62589502816f014c23c80b707f602440fd80f520063ff47f88fd3075a175c2b58039077a1fbc3fc92a9103e1c343c18f8301ee196c231800b0f121204024857f26663f8a07ac05308f202dc1fd81c90e16202c7f58fef1f9215ac01c83bd0fde1fe440f8c110a86374c07a8f7a9ba711e47f58fef0a2e03dc23184212529304640f92a9075a02440fd870d0f063dec07b865b08c6002c3c48481009215fc9998fdc9017175c6088fcd09621f0c407880b0f621d14a818f750e1a1e0a608c5d70ad600e41de87ef25524aac3e1870d0f063df47d9835526911e0e33280fd05de0b1a386c35326a50fee38581c91eaa3d747af8f650ad600e425883bd0fde207ca818f4501eb199407e82ef06de0b1a05bc4790a2e146c28c8279084e0fec05b8fd11f9a3f2407a8fd2816f014c05b8ff109c30e9c1dc87ef2556172ca9587f30e921fe43b280390ad24afca9840b7874e0ee43f987490ff21d943f792ab0072014c2b48e9304ee02dc78843fb884e145c28d85191fee4034804900101eb12c47008e0b09462d92078c18f016102de01b856d0fde1fe4955881f0eca1e5ca8b820f0496090412680f1012602c405680d709c23ee47d984b1016d03c67d882d301e102dea8180b701e33cdc7cd8f7b06124a6205bd50301260fec05883ff015a150c06b81db0176119407880f5016e13860c78e8326fe3cf205bc50d1ca20b8c3e3878280a73ae402980b71dda11ec7f3900a816f3ef4029cfd71ba63c7c2b98eb90072138477680530e1a0ef2029c0b71fae3ae401c80530a2e146423a8fff200a03b41de87ef103e11842518c110a0a382a6e9c0530afa3e1c2708eed200a05440a78fa51d0e20ee17993b68e1b13848058eed1fae3ae401c87f90eca1c340588f690126374a270c0b71fae3ae401c805308f211ec7ff900b200a0edc3f787f90fea207c3b2883b0162138400484a308c13e1e05b8fd71d7200e40c08fbd1dda11e417b934d1ffe03f47c383b72732540a7decfbd1d7102de75c8ff5201611ec77680b71f7b06247de40b79fae3ae401c80b7076e1fe43b294c29feb3f5c75c8039016e0edc3fc8765012612c47ff8479259a3bb205bcfd71d7200e47fa84851ed2024405b8fff08f211d4776900b03160edc72cc7f90eca02c205bceb91fea12147b4809103f63f5c01c83a700a639642869521201611ec77690050296051c076955520264ce43f787f90e761d9405b5555883a554205bc09100724b5405880ad02d61ae442980b72585548675c8fd700720edc3fc87651d7212147b480911fae00e40588fe7831e3ef2386ceb91fae00e43864f3f8d3e21f44254dd3890a3fd25bcc0570b120f22593c65b08c52026404952a95d70794394852915ee1a9a44ac3471129223e03093328db71fd41db4587aa421fe2242c5190a3a120e05185e90835089e33282c68183374c6f54053a00a3f5c57580c109ae555472c85170a36143428c851d08f611d47768fff007a03b4240848509063f9c0688f3f16f21fb43f787f90fea1fcc3cc87730eca20bc3a48115070a014c5b98b85095a1abc38f9357111e222443e878b0d42187c2c3833d064e089a029cfd7007a2c9c575851b0a3214740298ff5083a54548098eb90aa215bc20d80a31ed21734a74844d0be5014e0ef80c10e46147428d80d11e7e07e40768fd7007a0e9c5938aeb09ae396428683f51d72024c0c1873b00a61d2c44484230bda1b6a5bcc03d02221dbc3fa87ec964f03043678aeb0a2e1464285818108f611d47eb8eed1ffe00f43f680ed2add030659380c10e2a1c0c28b865116f22d9c5c9c44716d12de628e8b6081832c9c57585030a2e2e3c28e8b790e2a1c0c2238651172502f605e80c10e752c9e5938b6d0dd22baa593caeb0a06145c28e8b79171e111c3058b9295d7402c28b8519164e55d45755419a8321b52abdc12515d52e2628d85192ab12c9e0e081c9033e2e2433d8b272aaa073c28d87110a3a401423c8fff1fae12047f380d12af603f4abec31d069955ee28e851b01a23cfc094934d00823c7c7439577847e522a5c4c70b0e061bac7de900b03820724776819d031a18445734b27a016145c28c9577164e55ec33d8aeb95d655f45c284df171155f626d84dd171d55eeabb8b2703820724abcc12503392c9eaaa851716462c9c2509004aaef55d47d28fbd05960b6c16682d91dda3e1caae8f1eaaeb07040e4819eaae7030ca1455718a36146470084d91c1155be9a18110aadb030c30f93d0aad7146c560851b0a3a55ac2248df4aad7145c28d8e028e8302b43b08740aac71cbc1ce55558a361c54381956316fe19443059554aac7146c28b8b7d0a3a111c5b755558a362d8aa35d4190dad397628b851b094e51aa667ceb90ad63accab18e5d199e1a74750956b077a1fe43cb95550af60bc2ab5c03f2ad34cac7484ccfaac6397475c856b199e215c3fb83b49cbb3ae428d851d26563a44120824d1d2a3974ab3c05f01a20104ab2c3e90109558e7468eb9007a15ac1de87f90f2e3a9413e8e9105be545aab0c3090691557e2528d14aabb03f49a6555b863221daaacc3b32649555e17d82b2aaab) (ReplayFast.packedGroup 6 0x20ec0178c110222053c7434c118b461c342cf8d73182206249a6470d8a3614747c345a38b3e1c3442f85a308f2540a2d1c3ad1d2616849d38031110a168c3fc4e938a361474749470d8e1a3a1a41dc0ed01d620eca81866f2a41335e0188fd69823146c28e8c108e1b16849d38031049a15b428d851d029e4b14a908b892a0603b466b82df1821168e3cb8fd68b4316847d785a10b3e4d3405b80350312168c78694ef04fa54847f4827718723d5a2d1c5a30aa6167c2b6870d1076223e01d92c69077146c28c80e901da11cca8145a18a361474068888f1dea168431e827d1e81168628e851b01a2223c77a8f331d0e167c2d0885f0ad600f41de87f10e7e168c2a385410b561a7441d9354911f147428d80d11e66167c2d0885f0ad600f41de87f90ee6168c2aa85530a32223c992847508e6548479e80e905ae045c0c5934c911f167c2d0885f2a0603b428e851b01a23ccc2b5803d269a4b1c79745a18b3e042c2d045a3911e3ae4a9085a329de3c322d1ceb92a42168c9aa888f0a8215b41258fc5007e3a1c34e92cc976703b45d94eb9911e3cd402f81cf0e220a9c75c831904713ae64478f3526d24fd475c8f0d1f4b0bcca554eb99d7215b416b82811e6a0a3c7ab934d00760244109878d25521ef413185432a993bb62cf83e89d73167c2d0c0b7269915062cf857f0b0a160c2a093a7111e3cd42d0885f07d239422d1c88f299916862c285830a824e9c2d182cb0afe3cd42d094ab1f49168616b82dd2a423bb49aa45418b460b2c2c185850afe167c03792d90a8209342d08fa51ae6053c75c93331e6a0fbc98a82a116b53ae600694a88a83168c2c185850a82548475c949305aa3cba75cd2d90a6a167ca6c8fa5292e3ae2a6cc51d0a3603440378d73029e0fbc57e4541a5b201bc2d182cb0b0616142bf851b0a3a167c2a0935502a61a745ae866529b203441f754d9839e1c4479a831b2666006416245418cca16142c194930b460b2c2bf85411e6a0c2416280192a4d150696c814f005e15042bf94d90eb21fe4aa954938b3e35cc7d280310a82524caa9c8851d71524e29a9492aa43146c28e95208b47160c2c285a31d0d55461268210aa9b0bec1848f7901d60acaa66cf351ddb017ca9345a38b06161429a853f0afe146c28c85a32a060ecc99284790cc63bb475c8473007a03a400c83bd07764ccc3f7814f1e6a39ec7bc87bd299954fe3a9876aaa2f00ec08a54cdaaae4da22d1d5170a6a14fc75c85a308f63bb4076803d07760ef43f7881f08c612940ab82f3299a3e922d1ceb908ae545c29a859f08fa042c17a8d731f4a53b42d18156aa2f16142c193550b3e545c6b98fa5049614d4a768eb8aa2f16142c193551d0e1a7428d85190a3a054447a951701da03aca8193252a433de40688f26aa2f160c2c28e8726aa054429a83bb1d71540e28d851d1e7203447ef54ef8afa4ede17693b6a9b34ccc0248078a74f146c28e8e7b01a2399a9aac51b0a3a3e5c0688f2aa69b146c28e95529f4b146c28e8fa4a65b146c28e954c9643145c28d8b212abe2c8a590c4a1094e2c82970c0b701e14afe77195591d9535ce6b980b708f63a327d8c7fb25e93a960fd856929b135ce385870304fa1bac13e80b71ae63ad475d86d11d4935ce42f80b71ae53b862588f9a9ae7011438585170382072428c82771d6a0dbc74c819f1d4a35cc1aa8e9d1d8f03f417582c70a960862667c33714bf056452cd3ab073d217e05b8e8c81e3333c75440b780a6146428e80b7090a1c3442f95550bba106c0458ee114b23d947aa8fb91ea21fe43b280f094b3296428c851d0bba106c00b800f00a63ec47dc87f90eca53a406b827d0102399252cd5512aaa014c0e985170382072428e806f01ce53bc3b287f91f723f4c06e8fad033e063c52e8a590c16111c52f485f816e4b8402992bf265a11d477183ad090a3b1c2e685691dba217c1dc532da5c24afc05b84851d8e0ec428d8519265a3b8c9928ecb1dba4b541aa8ed8a65b4e9c970d2bf0e1a02dc029932b090a3bdc2e685691e1600e477452d98b0a160c74352cd92d24d5295fc70d1de24cac7905013803e04a244bc04f112d402e3fc90058eca53a2774c85f07791c3605b84850e1a081c13f470d806e014c2b6870d0ff20ef4802470d8a3202dc28e85dd0836007c045800f2aaa00dc02987650f2e02c41fd82cb030204a43868ee8a00b146405b851d0bba106c0459555006e014c2b6851b1dba3f4c80287630f2a083c7eb82411cf2559c7995005806e02c40c78fac9fff536c1074ffd885a2de24b4c96907793fde72c83bc9feb1ef41584fe786aa54fa7ebc56d25c13ef62b6820e9f7315ac1de4ee180723ec205bc0b708f63b827d8c27d1e153e962c285831f0f3bd40688f0c9ebb07ac39883a3260e30ea78fc96b07793b860298ee101263c7c76e856b00720ef43f792ab085a54ac1d58f5d1de13da625085aa9e3f3c7c76e445f8e76117c3c44f1f80a63b8401c856b016e0ef478f86cf1ed21ba47784f698fe61d242b592b29e3f3b8401c80530ad60ef476f80b70a3a146c0688ec30a2e07040e485190332142c21187f10e7e1fe43b287ef2556024c7768f1f0b5a4cb41d58f5d8bae09e47634f1f848209f475f4eed8a3614742c285831d86034476f4eb98a3614742c285831d273ccc0688fc49d0f)) (q (ReplayFast.packedGroup 6 0x4a8a87bd0f7252a26741ba8920a52b0ddc1c18900a1ef26244e0837d1205434e2b5886ea18331bc2248c729fd302442e682629fcf12fc20c4fd783da43027e0c405019e10fa7d1c69527fd3e1e2c5858d0e353e0e2c895409e8313bc7a04f778d0a0c127a8c2692a913d062338eac9b9b378455a84491b993ab60b984d087bf01a41ef4e758bb215d42b2406580ca0752727c44d1b89392e72590f705a64382725c2df05aa450a5aac39b263221fa593c1ed018e075250fc23b048208f47d14a0baa3a3a9a4e4c51d01960752470c1e302b1237e26d8528910b237c4708564907b07740f381e3145920ee94a8e03094e2d8a256c4a1095920be50584a3143d1fd6818904f05a64182171c2a905c518a631485648d67139499e469b8e121e7a34cc51921a5194e0f69328896f077c0c844ad8e52518a060c4d916d901562cf8055016e3acc060859f00aa217c23c8d73016e20ec2b585a11d3a3abc748865b01ee120401f8f768953120432d80f71d590ea640f8462821b120466440c18b420efc2cf883b00aa35cc42f92e108f2194c94c83091dda15ac0608f1720123e8401f824b110a4ce2060c7150e06145c28e859f0ca2043434e80c0821b1c54381859f0ca2146c7ce8fa9090218f46ed4055907615ac2d08653077e167c01e83bd0ff21dcc3cb84b716aa3d441f484ad17121994a77805501d203b473a8f13021a20f41258f9d06120ba41624055971215ac01e83bd0fea20bc3fc87730fde16841df83bb00aa0b7c1d484ab1f650ea65c485170e223d0202ac81f0ff60ea42a0851b0a1a14647258f13090212ac1e283cb0952375c4e48054895b16841df859f1ea20fa45aa84b7107615ac01e83bd0fea20bc3fc87730fde1a6c1dd82cb0d3252ac25646998d3616840fb82d70d311a6e0748e551e791a66727881f0ff60ea42a0851b0a1a14640888b271efa120425583c5079612a46eb805588c61a6405e80550d661a6a593c4751f06062c74e44ad8b420efc2cf8f5107d22d5432984b700be20ec2b5803d077a1fc440c87f5105e1fbc40f85171df603ac59384751caa3c6c0088521010612b463380d70b5211527a8cb55096e20ec2b58f511f0203ac1dd82cb05ae52ac78b4f5196aa12dc41d856b171253bc7fd8f1701da0eec16f8fb69e8351c45ac4b2785ae3c4c2408b269e7b03b40758f7c9ceb046408882cb01d203aca558e551efa3c4c33282c505ba0c247ce4e558a361464608c66308e52d5632984b70b420efc28d85190b3e2d5433184730022017cab24b5596aa3fec07684b7107616841df859f07d2194c02f803d0ad6021475980431e2e4b1c7db4b558b420efc28b859f16aa0fa49a84b55907616841df85170a36167c5aa83e91bb12d562b5803d077a1fc439f87ef0ff615041e284a7088e16aa469c4d708f912de41d856b007a0ef43fc87970ee6042c25b88d309ae11f428d851907664c94331847300222d547408f81029a3e847268f1705ae55425aac5190cc6146c23980e900220ecc9928151029e39c47368e4d1cca0b5c08b818d1ce9234e25b88d308ea400c0a78e8291a712dc2d083bf0b3e0fbc41d856b007a0ef43f8873f0ff21d943ac87730fde1fec28b851b16aa053c73f848111a637625aac7fb007a15ac2d08e811ff605347d094e10ca616841d4824d1e2e3934179801118221994a9148d3877e15043889471094616ac22383c4896f16841df859f07de20ec2b5803d077a1fe43ac87730fde145c28d85190a3a2d545ab8b5316b2234c1e18f3d1ea212dc07694651ff512de1e183a9022202f439d81df02ca0fe425b8f411d0112de28684890902395496184b69ea3145c5ac851d16a600f41de87f90eb211d47418f41889201d279ec10b0a36146426b84db08fa044433180e908e520ee2d083bf0a2e146c2cf8fd11e7a20ec73c83ef029e2d54a328b589077146c28c883b1f9a198c23980110ca6017c2d083bf0b3e559241dcf3d0216194c076883b1e1615b401d8ea9258e3eb279ec59f016e3aa275cc6650cfd3a66076865b05a20eec19782b2982303b401e8e991d223c1c60894c09d331ef42a0827d04ee3a647b88fc11ea2196c7524e9981da00f475c865b05aa0ad408b835503123a6275cc03d1d3a542c7a24e958cca0b1c733c27706dd209e41388789cbb0b741084e4d8afa372e17982189823304477d82df1ee1304616b82d51e0d22163f8873f26c5194e79d8f330b3e194c05b8e948ca7167c608856b110a168472683a90a82145c28d850d0a3a0ef43f787f90fea1fc43fd881f0ee620bc39f8e671e7a3ae423a8f390902118c23089c91b9637641e586530d6602f402a8e5d0d370444255869b02ca077c0db843110993ae628d851901da03ac79c95591e4d397644285a10a82145c28d851d1cba16ac75c8f2f9b96111c6ec4eb9890211d479c4e678216221428b851b0382072428c84d71cce375c6ec84db03362faa733c59f182216842b583bd0ff21dcc442851b0a32120479c83b3264a3c9c331847300220064733818d1e5d399e0758111029e02147334c11807a00fc6b98ef4910b16841df8eec907707fc22b81cf03921c44021805f1f4a53bca558fad06323dd408482cb0ac608cc32d802904d609f47aa8ea91fce3f6a2d1c02f29c5168674983a70b424e9c44287f90ee6167c2d1870d1ae6) (q (ReplayFast.packedGroup 6 0x419c9339167249e00cc869940f282d56fe31e8dc4ab77025ca414aed95da56fcadd55f98e5657e41d1562583d6588e0f188e6ab53078c0ee8ae49af356a46bc562182ca136c25b56159b0658546c2561f885a271ab0ec56d1c7d586e39783a2ac3336942528b48a92f15cca4b5617888e36f2aecc49d1bb956a6aec83452b5158562238d7cac27129c6c1561183860292b07c72f0c8558360a790f8ac171cbc3218873277d575e0dd81cb01cd35d62538b5098330ebc1f54aedab7e078c0ee8aec97a330641bb838317a130666ba83751831560e35881632b0512e6357816509ba12e2ac1d5830db1570eae18e169af3575c47a4bd59af20ddc1c18bd49af330741ba8d78ac1315ec75c4d098b263422b03ca5115591f5e3eb8f76ab7b1c5c38a85e304ea56f404d81d4ac0b0e2c34283270552213c3e987dd2c073ddcb00c1ad06bd57fe1bd8d4eabfb1f8c4289490abf711246be55f9a9e21a92afbcaad070a29f2a2bc06f28ad57d602b8228a9031c243808509290157ce09281a0a50f04946a54a978e3e129c9434a5194a2294c1be8a96abe30cfc253959e8faf1f5c3e5529da53a0d825f2c37906f62f926dac72b1b6957be3548ddc8eff0e143bf4a5186ee0e0c52855eda9e2518aaf5c1e303b2294a5eec4d917b957a687c91f505ae451aaf3c60d0ac919e6339867916555796af295e715560cfc51c55e7866e0ce452455e582ae29f41a28a32ab6b0adcada836caa5f54bc95855e3889a364aaf0d5e107020e0c52755e194c20dfc54755df89ee107aaeec1b90a6133162518cc49987129c2528cc2abb7046c0cc55878e121c3cac355d9ab520cb44634db58e3e36d2376c0370dd9575e4df832b13092d4e5a98b58abab0de46a654c9856e5322ae9c26f014956f604f95bc93a3129c4e855d1807e00ec88c55cf8e560e7a6abcbdf1aae0df46da55cbab96300cae6c377179d572e41b83751ad5343e1bb8bcc96ff343c71d8b7f171538ee25384a51c752dfe2508b7eab93164c1f255c78cca0b12ae2c0cb087d570e2238dfca5df014401892eeaa3f1caca8f55c180624bb41054d458d061a146a255bf83d6077c0f28ae2ab7b178c13a546d9f4637726accdb917c20df46ac4daf97ca136c6d74ddd9bba51b2354d5910d512f5e1b9837f07022f5a8dec585237956ee5a481d917bd56e64ec89d30942272a69ec3391a79267e2b78e769213267c484837f12c54d1e3329346a183430453455b79bde12846ed55b583860c62ad9c47d0cc619faad8c1410cde0c7294ed29d292156be095831c8eff1abc26e81650efd340e26c8d02913f136c0b2889eab5b06ec18c55ab90561fa25a9c44716a5530615f94c0ab5323441998974aa2b54541f455a783ba0dfc1cf55a58aa61564319477f83221dfc9ab55a3866e055aad0c163269904f618c8317027a4c52acfc723021e137c3bd559d88d2126a044c1c30111566e22b848e88db11b420084ccab330adc1b64d4b8a0a0682420c201040a0c5a3bdc1d90a52210c42087770ef6352c0ac458b8b1616ea68cc6c106fa058c68c55978b1616e2314c62d0c51565615f836c94bf0cdc0f1810f06fe297aac9c49b092e04fc1f0559187660ebc24b466f840a0ecc3378564ab1f0aec18c558d8d7205ac25c46ed8ae2083a354c13b09391a9635486ed0d49562e2348496ab1311a4965558789aa070c24f52e3a5c60572ac2c6af02ca1b5cac1c77f03215606099940caaff1414214556789ea4fa265dccbd089232eaab2c1410639430628f90c0aabf128c646555780c210faaa9c1b909a15476a8e8de8906f137c1c18836aaa3070c18e554d82623dda248c683092155162538d86aa831a1419986a69a130f343194a599a1205620adc1e3021e0dfc52c815a88c703b4231553d8062335c02892ecaa67050418d552f83761272a96c1bb2561549e0ee8e47870621d2419c8330fc538fe01b94e91786083a4e4c1751391057e23a92ca82b7057c0d3815a9a9706b40c84d0f9c8e2e442518e3e9663343c54584491a3d2a565a88d7b068a371a51aca95166228cc1938a3496630ccc19f8a7a952b2a540ab8325149129ce539815719a60ccc5924a7394e60cfc1938b3094e7352c1928b9094d729cc5358a71888e29c2a92c347169550360f1940caa4730b457e810f173d54860be8370a64301ac98a407ba64201eaa4cc72b03c652626cfcd9f089236c2a8fc1e3073e53c4353551d894e37ba351c71f0d45542e00780170109538e342813125f9017602f805d0639538623b8496a9b312949f85499a8de52641cf502f805e40ba983d2a910d920de61d9307106d02ce34286a6815f02cc00080aea99b0f9c030953ca98305c41b654ab853618caa54c1ed0331524eaa383bca59b15ac966543f8ae250fa791c65b1e45520e16a951e913b15bc44e4b5583ce2d52505ce8b141501ce1218072a8fb00b4a9954718ad254b2962c03b258951960ef947c9ceb162c73a48df83be237aa0bc56d2aa1504e01b820e9cbb00ec72e53ff8ad64e5a974c39125d14fbe2c29544a71b00e41de53638ade4aca9a8c5692a5d4d361c79412a67b07fc9c6530b871e4c2a446c72911194c9612395248d830df4a4144fd8d8213f296cc4f70a594b1e0ee93eea58713cca0b43b9874e0ee2436c1fb10d920de3988836a547042c6b952958a32) (ReplayFast.packedGroup 6 0x107ab76c17d0d960db2b75c8930fd60e8208cc57b02315ba61d194f1a9e21a82249c707092610e224fc1d10396143438d849f2d9f0f34b67449f893e132421e56e78c5a0f5c22156e5883a5a0ab57c3b10af65abab71cfa10cc6197c0e6849aadbf1bfcb6f56e18706582ab6fc4e328b606ec29656898e021bfcb4456dd8aa6155c1eb96d4adb7138c29656d982ee00a2b6bc4eb1bf11046233958b28c212643838691038604ec2b2841109a95b56314843d088610340e596d3ad221592b68c4011c051a6e0e181cb0d361352b67c50f1b8510e60e2843909a95b3624c849703961c3c22156cb8a22143c6f04e018a261444700541ba8360e7ab41d6830ac95b26289851109ee3802b45c7352d15386e28a85110a2606ec0de937b1c360f3c3168442ad8f14b4b62c4f70a223702b61c4030ac95b0621e843f0e1e5afe0e5849e99df10f421f870919dd133e26684cf0e1234823c8c7912741501e0be9406ab0f13ac70146c7ab0e10f2361c6c30d8e1592b5ec6250f3d5aee0658442ad73144c2878e02ad6f1c3c21b849ead6b0184b54468d8b1a1a342b256b3851e4c82b58c29f2641388628a85131c415abe2ee8564ad5b003c04056ab879a0faab54c04301095a9e02f8f82ad4b1cdc96756a385964b02b50c23f292d535e11f94d6ad3f0ccc2d74757847e00c410787950eae013c03c4095a552025413281670e755a7632d82b2ad3700b403b54538f2e335a594c585009e1fbc594879928a53fd611e82fd04161e4c3c685431fe95a66226844b1a195a5e5578dc3089236f2a02c5fd280922560f08071112954d60519534ad2701acb4956959aa614b2b49c59b07c15a46348849c8cd715442a485be8ccf19ac333871aabdb1a3438d866b093d4eae5a88aaf00e2317a9d2c4551037206c3f94fa18cc2197c38d4f9f8e5657b41d1446d8d8611b2470c11b02420332423c0c32749195e7d08f9f03a918ee30f821d10fd12ce39881eb07461f9443e86830d4e04cc9d583450d061cc40f5850f0712111c31d8f5d07461f943f0877710521e2c4708491091e195c25980ed00a2211a9d5c3452755579e30095e6ad1f0efca2e568d8d061294353568b89f214aab44c3cd2592072c22152bdaa624af4a9553ab82ba4eac9814491826612942485687879a5172b42c34526055a0e0108418ad030e4c1a78877143e3bfa09bc321026d056e19b815aacff177420d567d8b2e1c6a2dccf870b7159dea4d9676acf7080414e4c11982211f2b3cc1e7074159de6c483731ac53b0628a838f0c3e3b0414655f983ce57e2041c061010558c61a196308faf179420941a7834e06943eb56018fca1f843e687d52c020c12b3ac5b50b6e1aea08cc5770ca1015602a8052822704640018112ace7163c1f385bca40703b4075920297370ddc5cd5663875e598a15ec0a329ba0af40144d57973a31741be8c4098370ddc60d4bd197a2355a14dc29b2ca959c66f68d8307062fbaa55c56b271901ce01780728bc7178ca55563f8ae658fa6dac7291b6957ae0f095eaab3b1a34ace534785da4d1aaaec2eb2ab9563e347958eaa9b0cccaa6558b8d1a562aa60c6c52981559e35f9566aa671a54a9953218b364c8222fc3ad08bd512e288944a904703b4411566fa47a4544120919cacdb37a46f184db17e159aeb35824b048a44bab35d17b047a4702b34d1b5047a45a2b31c5930ac9410eb318e1691e7410cb3488f31b2959a61a183471685599e3948528accb20841da500ba0160ef2b31ce11094e2da2920c245049644c28cfd19f248209048a948f386822daa473c01100320212417c8e7105e23ca473d66311ce12945035663894e1284442566184ae597e3d187e49887310c5d04d679b26359c1ba8bfe9887310c1ba8c4eab6356c4965565d8026006c042565ba49246acb269160acb3326464484a5160d595e1e68fa2a35749848d5824122c1595602f963aaca7070c26856519f621fbab27d0cb031243a2b26c57329d9592e8d2915904824932874d0df21d2090488d50cba136423412090caac930d0c5c6563783e24ca2819d0332c6e093411f91c4ac8f165411a5617ac2e586ab0cd6191b6530e60c48c38ac8b3134635834515f9557eaaf8b0b09422c0aaafc4a72abd58b6b168c58a9571654a55504585d20c7261ecaff189e0cac61e5037a08a455cb229036a08b591cb22823d2089591e82d823f2345591612482432269590e83a903f048240c2b20d33719aa3fa2b0bc8732c1d032606480e696a72d4c5ad54cbac2e3712820c097299540ce8209033048241e2b1bd17f048e44c2821caff18ee0d146275029ac82410c81a9029048a40aa821d637049608f48215637ac6e4162b20d641049e090c1249132ac835904893824722a95906126823f234158fe2b7856b230158f62b685710ae649dab1dc595262958e62ca8297262958de120903895af090456b4211847e0842b1ad63520ca40b4120903aac6b58d48b28247225158d611f824d235d58ce40283aaac6316a4afc562f8aea16f2b16cc4706ea2ea2b15d05522a208fc8ce4c4598ae2e9c1ba8c44ac5331ac63384a118c5589e6348c61088e319a6bacd751b8d50d66358c67094e2bf2108c04f04214bb62b4856f24e5084601892ed042101ee437803300f53ca60488f289c7f15cc71f54178b9a0244a1a80aca81f))))) (q (q (q (ReplayFast.packedGroup 6 0x6c675a82631fe212147b280910361098e75a809303633f4c0d6c0370ae6069e43787f90eca4b720b4d6331995059e029824100a9016626584c708f9002e19382a90d0a1ac438f96010872069c3e28879111221d417182e10d461a8436a803b03ee15a418187d90d824c041af835d035e06b40d8816702d217347bb96050f9e1f4c31b858108760934120800b02221d0c3b6400b894e1294131800b10021ff43a280590a89098e24989b28017002c412878700b3118432e400b8f62002c13180590c3e0f12249c905034626e221dc03b1ffd0c0e358871f05520c9c21c868510f21a843e282e12c02069c43a87cd060655341208afa834f0c9c15481a688731f243ea9602836b06ec29941ab8c0e19420bbc1770872145428881b5035613dc6fb41ab8a2a10e428881771b361bd40d586ef27c614ac5b88c070e6e1cd47148e270d3638aa0dac1770876139c0dc865f092606d232fc4e302ed139eb6d8176887705dc36384390a2a10ec2728bf6887710ec21c851502ee1b1c2bd842917ed10ee0bb86c70872145428984e72db610ec0dd8493180a4dec5f4449388ce05dc24984390dea14540d586ef0a2636647118b6f0706138c2958e210e6e0d1432f8e1e89cf05dc27386610cc6138caa9852c8d8f13a49f144e782ee10e428a85130876139c23389f889cf144c28a843902ee10ec1d996db03721b0c2b284e308ce134c2038df489271cd4273852a88775b6c0dc84e3036b134437e852a82ef10e428a85130a1e387424986c7181206d421d83d507a605dc2cf85150a22143c71285131c3a06c40d586ef08ce4b2c6a18b730ef219d4338959d1a1a38bc71681c3021e0e14a3b93091102135c6b847798a1e14544fd89fd0a2638742888e2508ce4b2c6a1859f0dea1bbc716947710f221ec3e488512a9a0a9c3bc817d0df235b41548d0d0cf6049c717847d06fa135c36b477993fa27ec36184d509a24dd426b84ed06e238bc6b6837d0dad1be60bd96d882ef144c28785150872387421d85111c4a119c0da83d513fa27ec1f986f902f605dc014804113991be6289850f0a2a10e470e843b0a223894233849313fa27ec0da83d30d865b5c26841b58a2a143c21c8dcf08721454288850f1c4a0fa41f5806f0a2638747d18d430b3e06ac0da86ef16e61be4716947711021de40aa846702162736b6b847c8df30cbc63f46c788721454288850f1c4a13bc21c85150a1e37e421c85150a22143c71285131c3a10a437c86c71ad91be62878515087217b46ce86f90c2238ba37cc6f503561bbc1bb96eb0da91b1e3658f40893f0bb41b644938a2a143c21c857b092610a46fc44938872145428785112dae389221dc4390a2a143c6e7443988761b1cb4484930a1e370c21d849f08711b1e21c843b093e144c28784931c05127e2758d26892710e4359843b0e6a1cdc2898493093e38146c68e0909c61bd40d586ef0a264f8c5b18bf90d370d141c1865f8d365064ae7449f892610e435985131c0d124e21c96df087510e621d8511092610e4b78968916ae0d146c0443988761444289850f087238ccb448de088731444289849f1bae124c289843b0e6e144424f8e351b461a6c21c857b0aee40442d48c868873144c2888a03140a10ec21c87011c024b6427b8e1b2d865a5224fc43b0a225a2424f865f1b811a6e37c81ab0dde18f4b74465f8af6133e27b8428893f10ecb448511139a1bfcac884390e02127c27b96950a5a100c0de96e70ac9127e21d85112d123702249c4930a22144c71b449388761444b448de4887310ec24987350872127c28985111c6e368c71c86f903561bbc5bd96f1099e197c2cf86a111061fac71888751a260e0c1bb8c0b298235ba32fc5130a2238e40d581b50cea4f546898c0b1c620fcc08794570fc9133e28985111bad127e21d84930872198c38086ff08da0f3424d81bb2d8d124e21c866308761c0437f85110a26143c71984cf08d910e6331843b0e021bf421c8401092613440dc81c30a5a144c287959d1c05124e21d86fd0e02198c21c84010a1e138cb5c96891b8510e621e84390f3d11b6b5f844288774f14236843b0cc6197c24996c1079a5b2c34d849a892710ec331846d0a1a5b8c21b96cc8877127c21d846d278a143c2498577288e13ac6e1449388da127c363843b278a1434287849309d627a2363c3b307620ebc36344938c525b74b6a86c30aca10343cf81d109261c6a24fc43b08da4f14288850f08ea133cb66443b88da4f14288850f0876133c236849f0cc65b3224fd3c508da10ec288850f140e127c5088a130c52110c0e58e0b08065b4a503c5110a1e15dc1f48de0893f4f14287851108762844509846d093e281cb60843d0cc618a2503d3c508761444287846d099f0f346f0449f8a22143c2bd841f1c1510ee236843b08ce133a21dc46d278a100450381c508764ea424f4a07880211b49e28a070e125b3c2214a07880211b49e2850f08ce13440e196b708860f346e1446dab0e4f142878513140e28242888e331bb25b442368401083e15ec3148d212d895b469e296b8ad9315ec3094dd98a22143c2898e332da2144428785131c6633bc1e78dd8ad8b1b0c2b2840d09a5561e9e285130a1e1444ac38e32a78b14ac9e284e32d914f1629592b1037606f49e284e32d895bc628885131b460d145bd56ef8802) (ReplayFast.packedGroup 6 0xecc24c49cf87620ecc4c69407139d37966f28a210e5a289a6f2c7270e5228726cdc55f0a9a0ecc6cd847c9433289426d8a189bb3128c45e4dd78e4e16a444a4da387620ecca9b4995942626541be9584922f245c26e84df1425245e48d84d9122d25d61d783b30d0a1a0c4ba9469135536661508d989b37049433f4d999ade269c4dd844b115d35de1d7839707d135be3188d6e9ae3262c3579407135d35be1d783b101aa11126b6c625087935760b9937299c30e0c3ec4bd78fb22f5c67046e7868e0d0c5a746e18dce1b8438d481b99ee129c58e44539036114a41bc837173d356615b83509a87165c34a94c69a4f05e4ae94d21888e3182689c37729213436278841a9957028420d4ca78bb2176c38d415d894e04c4199815c990f0cfc6154c81870a57c2623c3d30d2a56c225ac833096930ce30786030ac930a617a835098371c8c26f929c84474ab41114bd39ab2306c5e983831aed306e1ba8c1a983f1524a7b4c0b9902112464b4c07ac7a58fc8b6856922d5301664e833f18652fa61c28d5c9797557cb2c4bc598e62bfc2538c76976f0f942a8841a976b59942fa4baf875e0f4cac485649727010c0404b9180722dee2b5858529252dd60c485d096e310747964b6f8a6e0ef2531c6e92d91282e2248b74940f12841a3813325c61242502c6252b91280e369886990d2190a4fcd3950225273634a956493730f34b5d49b384e21b241b8496b82a653ea46dc04f11b5117602883ad0ff61cec22e94ae8447088c06842f18af20bc2482c2770539236e12194d28ecf0a047f4418386da53720aac0bb0a2a1f943f487770ece06dc0aa818301c121ee1ba93c090f3058c1be819290eb0934a9e47d9976e2f5c5f28bca8f8b03bc3e2900704fa3ed478a87d91efe1ff616992c08fb33a2c2b983910f063b94a73888f1f691f161c883930f8a3dfca5b86651e2a5a8c16147d385fa195a3e2ceb10f8a3d847da87cf86aa4b523e2c7c500723ac23e2cfb5072a0e44a6e8fed0ade1f1475887cf04ee3c523e7c0930b960b4c9d093cf0f2a1d8c058837d08f23c8c7fc47c59f6a0e541c894dd1fda3b942b78eb1012606247fb47c18bda10923d8c51b28591eb614a9314892b12541f2479388821c049de479197262d823c3c1c306d91de6392816509ba51123b6c68f06360c7415d83508eaf1b14aca4747809e15ac73b400b86f6002a263c571098d1d0e4d189a100511bd646d88d900511bbe2d482568d8f03dcb4e46a38e1e595418d469b8bba106232fca0b1d1d02ae01c83bd12d602aa32ec20303fe09fa32cc4212cfe10a232ac96b015d18de2b9856d2455175601b8213178602a22e9c5750732184a2e8cf1f015d173e1a195248b032e441a08db6898f00dc3c8446186822e521ccc5510a9216ea1cbc5550a9a16ea1c3c5570a9e16ea130c2032cf5088e96592a0841b3e8c990953283fb0e5439b86270e3504d615c831481e750ec0cc40ef9f560e5c16580ef1e1208ec1c8839501e63d4ca6e82791f8e3f6475385cb0ae24e847f28037279e1e5436787630a4e02c476d818106fa0bd41778bc508c23e42079c397059603bc784823b07220e4c07983551ee6041c7458fcb006e3f543c18f911db608f410587950ee22ecc7e740f381e63dcc7ea8393072203cc7b981071f960eb40778f091d1600dc7f28397059608ec0fc8f91047a082c3c687952552098409a82230e8e03a4a7c413581de3c2411d8f91047a0e441c98c3681e70e5c16580ef1e1208ec079950f1f2208f417e820d0a6e1e4a079c397059603bc784823b0f1a4aa43de81fd1f2204d40798543056a0ac4004821d04c107f617e8ff5000607f2079c78d026a14dc0794135a5520e5c077935305ea3b52079c31f0f1a1ef495483970596394c11d8391070e150c2e885d5056a0ac4004813501d603cc1808261050631041cc8af903c651621ccc39118823a9c0778f091ca608ec1c38399188e0a8c06e8a6287331cbc42681b703c61d5a1cbd4a501de3c24a7a94a501de3c2411d839329623e4411e82fd185103bea5b8f73098e394c11d8391070e0e4c2c08f9105fa3a9c13e82770b9e3eac7ec8f531a520b34a5d839707320a1414187ad0f8207f415880f301de196432a92fc8b030bcc9958edb296e3dcc1c881bf038e173c7d581991d4e0b540c48bb4898f1604263948f1ee5131e7d5932b1db60e440df81c7072a173c2638ea68b031604a5b8f730b9f09dca828faa8b033e441c88393072a329c6558329183d149e01a81890161139e2b892e70dd9132e1be8d4e898f06640c48bae88c30bf47b9443b83c6079c52241b18b9a17da06fc1b11d6a3f4c01c93390ff21d9421d8fd30bda00e499c87f30e9215bc06f8f1b04ee11847b2430383f6024439d41b1a01a037c13e8f1a82d30454a9f807882cf164498840df9cae145c28685190a3a3ad401b81b11d060c0c0b394cd1fc63f4c2b983bd20061fe43b2843b01ae037c06c84c71fe21084049842d2ad602c40b48df71bf2121c24485cf0ba6059429392fc898f3ad401b81b11d063f4c2b983bd0ff21d9421d80d70fe61d2428e8519090a3d94230967f0927005cb56446181ae145c28e900d08524b4498d844b1bf110ee05694e901263d942428ff086070c0c7e94439889a31fa181ceb5006e15cca4a42e1951a21ba131c481295d)) (q (ReplayFast.packedGroup 6 0x435417990b10762433c1d790cd072e28642b143f783ee153400a8219075e0ecc86490cd21a20fdc85885830ad60b2c99582ed210a42a407693ff07761fbc3f887bd0e7e3a64b4f86c687ef153400a8dca858f0b64a8c420b99c22f5a0fbc3ff0416157c2a681f72492332c3f98749058e19fc1d8925524921b3c9b1861124c50b1e9248ccb0fe61d242af854d0cfe0ecc92d83b124aa4924367936324c61ba492f8da3251d07de10581f707ee122c3c38503058d1e1e01380150252153475c8e4a8917259c281878711f90fde0fb820b07ee259c47e848b0f0f25bc1c1860689170ec4308841e87ef07dc16383b108410b1e488837f0c0d07de1ff820b08b6007400a83b107ee07dc9358ccb0ff21e5ca8c82d305be4824163911e87ef116c00e8015076649bc66587f90f2e546416982df24164484163c88b26da11eca4641f787fe082c24581f70a0a259a0fbc1f70abe009c1d283af07620ecc16c82df0a0a11ec88c8e4b220644742b98ccb058e0b143f787f7280e51a418487fb13ca278c87584590b122de41fb878489170ec46ae848b096210844f2448b88b6007400a927119961fe43cb951905a60b7c9069123111652349b643ff84160ffc8b083af22de0ec48b89169004e0054847809309161d743b292ab0ff20ef429b95108917149c05892e521c10ffe8b48039211d0f0e07b83b70fde4aac40f873b07560f0c664420b84160b2c96083af22de0ec48b8842d04160ffc06b908f0072024c056875d0eca4aac3fc8b6f07550ffe9b6845a841745a4165820b07fe1e342458213006e4322245d1690ae215b493a92730c960e5a1ffd1690aaa0ffc2b8856d24ea49cc22fc64b26210ffe1d8926b091645a40fb83b324de0ebc93483a507fe4e2c8da96690b12489c3c4865b05d248121ffd2ab2552122c0fb828110da479414791b52192015c2c480370126117c1ff420b876249ac1d79269041635bc216893484170b2c9c591b50f0e489c92487f523ca229c3c6820b05ea5742453c3b124d60ebc934855f004e4aa43cc93490e860d4c1aa82fb059248123fac3af24d24e2c8da858900ae0ec4935848b03ee0ecc93780230ab609e413a92752192501c2b886ed006e024c49c845f0f19122e2e585d7091649d23c3c45b26da0ec493583af24d2251c2b1c42d26c1122e13c91e488bb0adc18b83150e0e1e1a22dc45b183211742b1848b0fea153460c8555091625d449747f58fea24bc8e08243047e24248bd47f5925e09341278247233a0bcc897448b983224bc453903f20ea0904122903105e6415222ecc19125e1fd422e848b114e41d42b58245049640fc818938b04fa0a04147901b20ee4134198c03906623fa2453c3b120de0ebc8368c190a9a1554453448b875e41b460c83b328d2272c838848b0c0e235c4ec81e30e56502a22ecc19075e0ecca3489cb0fea116c22e88b10c0e235c4ec81e31f3d22c6497854d0aaa0ebc1d88249049e45c48b7917b114f16f450c961e88bb00cc49788a7074a0ebc1d9827d04ee25dc458890905e648e491790b1247e474c2c1809121a61fbc22e8ea492130bcc91e48b18762093c12191f324fe4a148e092ed10de4e2c3f78281260d1fd660c9069125e15342aa88d700e222c44ec85bf24e616a415189d488b73064491845b20d245a4497824d12ee49ca22dcc1908b6258c3fa8c1911ae0cec49747f592460ecc8ba83b122e2258c3fa860706e6242425889ce9213258c1c08f5d1212276c28089d28feb248c8b0445b9832248c22d89630fea252c169892f049a25dc93047f59832248c22d87f5292e0934124823f12ee48f418491c092ef15342aa89759e6222c403888d6929715342aa9497049a08fc90791930b7a0a849c547f58abe009c16287f5125e08fc2b191928feb258c16982d7222625dc4b182a9131a157c2a6867f0abe009c162801526ca04a222dcc1912c6157c01383b1076641c4837903108b625dc162904f05ae0aa44ba902488b740c44c590550ae6252c60c89630fea30641d783b328d2272c1d8906f20e241b4453855f004e0e9418482c7207e0d4c02b89cf08b60ef43f787fb0e760fe45bc498b876241bc1d990711832258c2af802705ba0b3c812904f058e0d4c4bac9cf096211ec839494b806600fc81849238a9a005410c49078c32185c4a58d6f13bd22be2b785f3104221ba3a1c5892be9181e49189b50c0e22bc4e18027003a008c00a83b1128e269c3a189bb120d251e1d783b12b89248e30388af0a5e270a303cd99054a22bc4e1801d002a009c01187430c0e0ec4483c503083d22be4d188af120e0ec4468c505084122be6b88d99128e0e3c1d889a3137e25d438f8d6d11a226d4457837d12461e2c4448423084217b426b86d89247144428a89af0d66269a457c8af03ae268c46892d9136922be6b883b30762262ca0389af02ca26fc38f89751b32251c1c78d6d0a22213c457875b1c02248c4d54e01825638026b8c3b107661ac46b848d19ada26fc38f89751b32251c1c783b10766143c0ef84df11a214a441f8845109a527c6b84d6d9b32251c1d783b10c2a187c21e89a691a3129c468492382662342457cd99128e0ebc1d880b90186248c4574a19875e0ec46b64923ab8a269a48bc9171432248a4ddc607088e26ea6ccc29f1b31382618882389c0f129c5004e01875e) (q (ReplayFast.packedGroup 6 0x182c21440279156250c00e8945054622b40f3801d128a19742f6860912ba0ddc358941e803b2514442895d003a0e0c1bb88f91156250a00ec957110a22d44ae89450e5e007447c88ab1286212c35886d511261facab1820503fe0c7c09282f8803b22144ae8945003a254419688b0803b25144ab888512ba1cbc2a689430d620074013432d91261fac963401d8a9a250c358894503ba1cbc1c484df12a62524359894d12b2145430b801d12821a14196878b0fc2391a00ec9450712081410089cd129e1a0c3c587e1003a22fa45ac5610a9e19fa458c4dd0f0d22ae102820307fd22160ff82031109229e308865c910b09fc308894890e30204b1a484b83fe080c413c5ed04fd2016102854f0aae47fc900864b0b7515360be854c8feb1004691462b8c560a723edc1d90d82137c3ed8d19108a05441cb40b38e5202ca3e8cad100de095a3e5c247049a44ba3e3d68d104e12423dfcded17de13746f047798b0a15b412085ae8deb00f4ab783bc8db31c94a35839c8c0f0e04601455f8a1630422adc5cd006622722aac37d19e1153610282030d960dc226ac4df0db11336b4492ce8767441c31e910887630e0c9bb43af87120594a8943978e4614a2182c1e32c350bbe40f8cc885c74e6cb3341f786760d1c0ab40f589be4dda013d46b258d008e15b82f8803b0d14a93401583ee009c00a83af07620ecc00e802328d2564424c86ff0e0e06ec29884cd08fa042c07a8129059619ec17b82f5122e35e4162d2292582454a07ac3b3003a11f40928d9b00460ebc1d994690abe009c1629365163203d41d783b3004612640dd801d2b221bfc298870f0762072c22286f50e0e1334095868128d20bbc47a8985142a055c4cd81e502d60aa418287d10f964d343e3895b05c60dcc6cc42ef81ea0ebc1d98023093206ec00e95910dfe14c438783b10396111437a85150e0e1334095868128d2129c39488c711c6230c464838d0d720aa47bb87cb0f9a1f1c42582e30c3e0dcc6cc88c081eb0ebc1d98023093206ec00e95910dfe14c4013801508fa03d4512867b252e04a207ac01d0766008c1d784990376564437f853111d62884a34847d2532042c1d88707099a070c367871f1b36245c48d81d906da2652011c01d072e008c5048779003a0e5c01186070ab615542a6855f110a009c00a83b10766244c23e8129141a19ec17b82f505de0d1450783832426485c8fa921d228e03d490c402380461efc25284d513b11efe46b84d589aa35da3bcc5011b350e5e1cb855f0a9a156c2aa8885094e28321cbc4a1072d1bd64fe8e0711b913e61c18778856b196c15a4397894623d2011c909144100761d783b1003a008c488839709f2128c46b44f989f2274c01189630039008e27c83af0f7e008c37a83e913a51bd61cb83af0762111c22683e9138e571437a47bf89f20e5c50e84a311dd008e27c80230fea25541c7859f003a0e5c1d783b108462014ae289fd0186229c43887be914f135c475892f0a0613ac0ec8a252896284a3dfc5ed0f7e190c39085031449201645889d28feb13e4011801d072e0ec46cc84230bda1efc2cf88eb0a0624bc0f196e114491efe30b861913fa35bc4aa4023872e008c22686f5894622aa011c3970946251c22388dc803b13e41cb8027003a008c00a893489f30e5c49184f889ab0ebc26a44f989ee27ca26ad449114d0e5e1cb84d5100a009c00e8023002a13e44a586f489f313e43df850511791efe2538505123513e6282891e89ab0ebcac8870f07620ecc24c81cb088a070c38384d50f7e1a040c084f9116a142c483896712c637943fa8a211402111c51347f583b20ebc1d88445071a129c1998a1313fa2874512851102ca185c35794e30f16030c3f087f512a9259e4e984a713b1258e1d783b112230fa43258422920f0ebc1d888eb11ba235c1f48423088e192c47748b5804e0074011801512221efc27b81d9075e564438783b1076612640e5844503861c1c26a838d03761bfc4f989e513be27dc28881650e3e1abc29993bd13de22d448380bb29c513e627c8027003a008c00a89630a061bd24b1c503129727ac25389f29273192c1f4439793c613dc1cb95b8925f009c00e8023002a24bc282893593d6128c37a492f9bb2246a491c4a5004e00740118015122313dc37a4909894212944754397875e0ec41f484230c160e5a47ec3892896222a458c3af114f4db41f5488b8fd24b1a402c4f709f624423facd2f1b311efe1d783b328d2231c4c284a7130213dc4bd419183ba05940c847878d5e122e39286d688b7024c2eb826487ef4fdc36043a5a6860eda11cc1c90e3503d601f85732a3603d20fbc3b3047249bc1d8926b03ee153400a821905960bb492492050cb60ad413b91e484730ec41d2925507620e9422d81f71f4a48d41d9927d07ee00e400e854d0aaa005410c932b05960bb488f920901da062408b87690f7a1b1c17d82fd047246fa1d2c1f704fa0e921e1d10305d647e215ac0f706aa0ad43df9348874b0fdc049803903ee116c1d283af0766122c29b853b0ade15ac93d9281250a4eb417683c32421122e1fb83af0762108c245927b085a4e344ef87ef1ade1fec5bc938b2385122e1fb80930072122c9c687f90fe61d943a480ad08964b5a2b1c42d09174e34402952a87ff05c41b443f787ee07dc2a680150432) (ReplayFast.packedGroup 6 0x4ee4b11448d8e4a0d8419186d7003a0a0435786b1132224040b9898f065a13cc245d48d05490d86191801d030243dc25d848d06c206bc0b18989124e264c96384df26ee1f843f187b310a2122c379828d043a0bfc4b843618646060487b84bb091a0d843f48891096d0d86191818121ee12ec24683610faa1f8444484b7a58e07fc101898913621ac4391882709a90d863ef877d0646060487b84bb091a007414081ff0a9e15740fa820104061534452892b131226c4360836109be519412e84b7256e20d401a80eb135a09fc1528613136e035c22394e9134a1d74200873b043e469a2a6c1ff04064b1c3f1885111c6264c26f827f0bda552a246c4bb0646060487b801d0a9a212c47588bb0cba17b4408848d1312265c0ee86192c1616a44cc481183fe153c1008557235a458c12085bb24c912360b185ed003a081410084dd11ea26dc4d687210d662694061881110ce1ecc246930b1171123600e80c30e4218641c7848d03ae4b62408c01d0c32190c28ac5a91379123628a8811293e1d2c246843491eb1ac42f6872511df506496348eb9256249c471c725258e1ac43f188510cba17b436a484b8a9a060487b84d710961ac447184bd1255238e26b801d03fe153c10082031176139432e85ed16e223bc8d3915d23b626dc4d68285048221a639088689097135c0c090f71312265c9e087e90fbe4adc4c884e5131d15362a68737278e263a2a6c7370a9a4f1c4d0483583fe080c13f861b8c1626822a6c737276212f229bc1ff0402080c13f864b0c1658d449844bda58e1f8c428872503fe080c4138d1289770c8c0c090f71382077449f801d03fe080c13f85ed07f628a422dc6192c1616a451543fb8c1627d21cec8bd082d0c8e10282030a9a0dac1b488e30d561bf40b081b902e20c8c4e0893f130e285c490832903ba0e7422d83fb0975116e41c87eb2606586c511853314510e7610181ff073a09fa1fdc4d709b614c4511439d86a60c8c49f88e3130e080c1fa801d043a07fc100839d230a44a484c934919aa0fea1cec323127e238c4c3820504060da40b8892107ea007410e89c103fe08041bf839d224a424c1fd87630f2a54648c3439d86462704102820306d205c4490837f12da0d4c49f88e3130e0fd400e821d065208049a485d7012e1ebc3b1839d07f6425425e909687f700dc47a89f4873b07fc1009087224e062417a90d686470814101836902e20c8c1ce88e311d6116c4818329003a153448a821d037205841b586fd0d560d4c0ff827f07f60fd441a8531123213641fe883327b10fee481838111f608140ff820104060fec84390952126427484b85d7012e12f6a4182f520f90fee4818381003a2454102820104060fec425803711f246248c8809126a614dc30d8f230baa12f443f87bb107123e601b820104064d240499187299e5462425c1ff0402080c892934922590fee954878d0f5e1d8c2a7855d0402212c01b951907f623d48dc864b0c25212e0ff82010406449489580392979116e00e820504060da40b88323073a238c475821d06d61aac2a6835303fe08041c189ad09ba212c13f845b106a23e4892912d210e4d244d087af0ec644ac01c88f491f30e1410088ff11f24aa43c69519213523fe1c18385003a00dc4d0860b11ea26dc3b186190e421e541fd8a0291f3080410190932692427247ac01d05020804101860b054a035ca7480ad0126462241ac0150ac2153c2ae85572dc9116e101838303fe15344d684dd070a0074102836902e20e7447188eb043a0d4c100918b2262427c048803711ea1e343ca92a90ec6116c9a992b70c3620d43db887f015923d60ff8201226254648db48eb92e60e0c47f439d92560e0c47b4323803a0e74191821d11e90e76102820306d205c41b586ab11c615340ff897312fa23ac47f43238402238c47a839d05960c8c1a4919491eb0814101836902e20dac355854d03fe24ac49b88f711d7077426e8827283d0e761a9854d040a080c1b5836902e208048c281b902c21bf400e88eb120624543928329073a1fa43f087df0f66211c47a880d27b123d626b84d90a622462475c20103fe44a41019185040a0dac3558353109646c447591ad11de268420e91a7234a4d2499a951891df0774a0f48eb840a080c1b481b906d61bf42a684d709be13742988a1091c70814100820306d60da4383955090d321a4a2648dd89ae136449b8173033d235e00d8013010122ee0ff854f0aba080c309827e917325cc4e689a8916f59acb37482f848644ba17fc205040227342b0854f0aba155c417426186b20bfc18092fc803b0074150826083571ccc0d548b19362233425189a884c3235c458801d04c222ec45b89fb089622e245dc8b1003a098445d89ff0892286a45bc44d088e22da46bc29f003923268d19243118f09048ab4873ac1e21ccab148c3a33a090491e48c183ce586a45fc4ff252122c645f820304020074380829d037a4b6445848bfa78e22c245ec4e5083522d684b9089047e405a459c1cb053922c600e829f116600741008203116227b4313829d037a14ca458c01d04c2112c4ee426181aa18c41304885829e4b12013c1730cb1007601388f9128a22144ae8383003a006c0ff820100260a8c492865d10e3192c43848ad83fe080c455c60904fd0cb6305865c804f009c26b801d1292)))) (q (q (ReplayFast.packedGroup 6 0x1f84ab3878b0d7224da155c01303fe080c13f8611040a4e144d0898f06e619ec4b2428781961e7a130c015002607fc101800504fe18442b0854f0aba155c9499683044b13d4a464005803a0a0419180130a5e001205fc01d05020a92002c3fb0406004c0ff800504fe18444864005840a080c0099385000a0dd41bf867b12bd001624580050026229c4bc400585fe12b425d850f06c2004c367801d071e08140ff81f50402097c112918d22520d5c15682a9017e186430e828704c24ee43f481b7026223b430491b10ae217dc96d8863000a52ca130c9b7040207fc89480130d9e07d430488a50a2a46c205fc205040208948c682a906c2007412f80bf0026098430889a084c308040ff912900261b3c8d885710bee218c3cb9519234902fe1028201044a463415582ad06c20d6400e825d04be12b4287838f0e624ee413087e1017202fc3c5868906b646c410081ff225215c400986cf03ea4b6c1bd88a886b708040ff9129002607d43089099006e22a43a04261a7724c64146422586c2007412f84ad0976143c00986cf071e08140ff81f5050a08941309141097a1cc49dc87e109aa12dc0b1835b0c2222843c592010d0e14562b892da89ab4ee43f087d5003a089410e801306be1ad426a86111261135610281ff2282004c36781f5240215c445192da897b007410e892a84c3007410e8283050a143c1c7835704c21cc449544bb83d6077c481448b891612b61bd89e88917080c00981ff091612b425bc2050406004c9c2898f02c62432245c3fb09164ee43f087310a1e0dec1008361003a0a0c102918d050e27341018013270a0e3c4c789e106b21e2c34189f0895b184413f448d8cf60d42245c50f040a08044e68013003a0e3c32e8611134207ac9dc87e50fd221f40db812b062a0c7c4f084ad13e1116e00988a712610cb6287801d071e0814100873127721fa43f081b7065a1e2a1fec4db10a50d861b083fb86f626821b0c2ff06c20dd41bd890c86c3080c0ff9139040246142ab836106f624c4120931123bd0dee453801286c3080c00986cf0c6a18248f085f510c21fdc10181ff2272332c8ec4323854a080c00981ff11550bfe102820300264e14453898e80270c8c1fd8013125624fc49383fd0e4a197435885ed11de24fc4958537127615340f5941e80270fec1b082ff0646004c0c090f706f60a8c32e85ed08b626244db8721091a12bc26e85150915123606b89ad091a26c426f81df1836560c68894c5006a4014407448d83e21394296445b8cba17b422d84b703e212344cb93d70979123696387e310a20774392801d0c32582c2d4848d133112de96387e310a21c944c9848d8d621b5222dd2c70fc62144392820309aa137c35786b1132e2644223880d09d647721bdc3230026060487b83fb003a27040ee82a30cba28a42f6845a80270d8417f83f500262344490401386c20c8c00990f7091a26241bd928712c112361c083770dad004e1b083fb05fe0fd4191865d0bda123430d8811002626244c889930d5e07ac379941e8027186c151865d0bda004c2cf842109ae122c39295fd096d122e00e89b7135a186443440138546006c0ff8201002658d4042848b2c4a26c40f288cc89171ac432e85ed097626dc4d88721091652442238891134a2114ae28397079a22c225dc65d0bda507c26b8420891b0a8c32e85ed003a07fc10089031202247429b86b10c3224640f587d1283d0fee1b0801d050212ea1b0c9a111760c8c15183fb06c10bfe19182ff091a43dc408801d0502068c152481183fe153c2ae820305462042246c5370919204613f93e50c2514de15193df1175123600e8281054a0d8646b8536865b1a04ad742ff86460d8424682ff14460ddc4c942ff891a43dc00e828103fe153c2ae820305fe135c19682a5291a09fc0b986130de60ddc1b9928712d91bce4ce84d913210cb619683fb8de627d217fc48d03fe080c17f832d04fe0fec379c377131d0bfe24683fd003a0a0415290f703fe153c2ae820304fe184c30d82ff133a0e0436bd28712bd0bfe1bb82ff142d0ff649f8377124d0bfe39881eb06ee1ae49fd883910621fac41f83fd0a520bfc4c3448da1ee07fc2a7855d040627044c4837b12c209fc24682a3250e184a30dc17309e65232246c01d0502186c152436186c20c8c24689c1120626244d886d70917007414084d709b226b44d08173065a122a36bc9c10e461ac4495801d050207fc100820304fe17b4a4888910fbe4fec4d6817309de46b48b1948d04820a943259264891b123451186f327721f9c43281eb127e00740ff820304fe1b5c1fd8a290c3217b40ff854f040228a45b8960b234e09048ae46d783fe080c13f85ed127e007410091ad22c6477436b828504820a8cb078a288de707ac49f801d03fe0804101827f0dae17b41518811145112361b08725096e1f8c428848d0a9a00740ff8201040609fc2f686f3123207ac486860b123a204630c87d1ac16167c29091aa8de70d8439284b70fc62144246854d09ae1f943d1820504024a5c0d086d7291a1bcc18a812506a11bce0b980d7003a07fc10086f3102208748949099006e1f448d2856d0ba120464bf84d912f91bce1a0832911891b5e0ff820304fe0074140801b0402004c43882a48a9b007414088f71276237449881ed09770cb415244b78742) (ReplayFast.packedGroup 6 0x3e0417e8801076a1fbc3cc8743047a4cac78b48019fa215cc2b78f1704fa40223a6c4d708fa1fec3f7874d1fa20aac759474d8ff61fbc40087450e321c440e7821b06364a641df874d051a3dd47be83b5076e14e4953474d90021d14401874d05fa04343a1880b847a202a452c71903a6073c0e081c90cae229447c8f6d11f63cac47f88ed1f3923fe23c88f491f71c6447c81cf0e220c6445283bf118a4e8c1f548f9914a0efc47a8719118a07240e981cf0382195c2bb851b0e221464102955901fa3e7494c866509020c6c2c883590e3207240e981cf0382195c09b85170a3614641f5805f008214840148e3308163b82452c719114a3e5a47bc58f07c923d609b84d70a361464477cc11003e147432c48c58e32146c28b81c903a6073c0e088c51bba195a476c4811156509c66448eb8b82238e1518086918b1c640e78711118a0c6c43b48e18c96170246ec71903a6073c0e081c90cae3c5c46bd29911a33f447c08573059e53b2466c8cd06760cd45a048cd95fa0cdc626481183a6073c0e081c9102122e6aac8fde8e3322e438587190e061a1c10d80550a36147406888cd0aee4e041f582a127e904a60208128919b22e410d8055118b15dc9c148bb8b2216f2413cded104e2d7a451d2c11db9215e045802890ab014c2a0856d0ef2215c42a87f70e92332c7d688a31fb64b8416f868a91471b4495981b1114522e60e7871106a20ba418e834e916315ac01e89f8915b0904a4b43a589ae146c28c851d07e63044030801f176d045e01e83a5022d22ae24092f491533bd47908f0d1e163a447898f170772229e2409650914b04dc26b85190a3a163c99980170cb1228e7e484851ea9228628d85191ef655647f5488d8a3614647c59559200121a65308a5b09b22972429d55908f91f463e88bf4909739b48698f74904f128c6ef48118cae3a040a68ee6901f053c0a88e708de73dec2168f788daf014c02a826184c2434a345c03b15ad14360f186d6851b3df42408f78833b092403c41378a3204dc146819d0e161c0c26b86eb0c122044407428d89ae55d20cec13710d2135c0e081c90a32147441395710de652340ce810b0182128c0f28133051a05643bb87e510a638c46ff844915950a3628c8137018221a4379833710a504de26b85170382072409b8d65051a067c425428d8e161c0c0e4935b04f21baa09bc51710d2341409b850d158904de28b85191c161ae428e8df90a36380c0e7871105460a7c7088cbd1b2231cc30b80c306e61cbc19a81372ac634fc3f087b30faa0a3434593008a1b145c28e8df901761464705816b071621a4682851b1c0614346c88c7306e6079c19a839b0fd206dc0998b6690e337e42258e1090d3135c0e081c90cf655e44254865959613645614863809e1682429cd8f09b2365a060c0c116c9212e28b8519106b209c70a8e0b09ba2ff2413c827180613645fd482789b6137c70746f38a2e14643798d0a9023111c5ff84db1c19203e28b85190a3a37dc6fc84db17ed20360c68fb2900b02eca1442a9943e0aa23e8cd0f17b11f0ea518ae106ee2b8a3aed3211f451d06aa482c88df315dc75c46f39a06341236bc133199d1b0e25295808cbb137432e46bb837a4ac2279c4f302e61a22032c06900c905f60be86cb2b311a361fd819a8d1307b40cd468784364d9c2c880548cf3034c014408988ce516c27680888cbb05949c488332a4d18be99092ad2d2518a62258a708c3b0a84a6e45b381da11922abc5570b22163c03680288b63138c29881bb28b5164e2d985350b610af62c9967c802b005415e45f7802a30ca2eac0152bcd170e00a86c2882300542084565802a1a322b1c0150df103ce00a80f28ac30054a1d454f802a23822a6c015281114de00a96748a1f0054a0244f5802a19e226ac0150c5112f600a8fd68977005473a44b7802a3552256c0152909125600a94788917005456d445b802a18ba21dc0150b850fee00a93f886f700545954361802a1aea1adc015254904ee00a813a805300540144359802a1592196c41d2a9d0cae01a92bc86470e9c9c6803927650c06883824121b50bfe2b78898855b087444642ab80720eda154c23b1e3a091477f4285a12e090485a4239838e08e2141c56f0ac509861218b2884bf146cb71425d8b2e12520fec1eb087504d628b81fc819b04e409a401d802a0a0400e80cc843f00dc79441ff868a547a0fac3852b3d03de0ec8a96817f0dcc5f240a982da576a009c32b2931001600988ad06f624c40098005017e0984ab382a901ae0bfc1558181003a1584102802503fe080410180f7230a46348949099234e097c12e803701521d743de92ab03ea273423991a90d8e1f0c16b91ad08f6439a0fac37b055225e207bc37b055225e410181ff055603dc89c82ff040a45041ac8357003a0a0c142800506f6004c28089a113d207ac19640f7803a087c00280bf03fe080c13f85ed00260984ab382a901ae0bfc15581810ac2081401281f5040208f412082ad139a11cc1c3880524ba477c86183ad01ee097401b94f2855b00744b989830c3221ca154c2ff003a0ab412e80bf01ae0aac0028181040a07fc100855708b608748c6912921320aa42ea856d262246ba156c0bf05fe0aac0028013003a0e3c1028201040646148e48f4f043a0c0417e892b127a558c13086190e5e)) (q (ReplayFast.packedGroup 6 0x3441de8edf0a6a1204a564115875a0c9403c80df0a32147477388111d0e03b41dd8051022a14ec29c85350ade1da480487fb103e1cec19683c90b660fe47f7482d80f2037c23d84ab0a3614740a988251d86034476f896b09022e0428d8343168d209619280ed0b0d12ae03c80df08f60c9476e8fd1029a2ecc3b4876b103e1d4c41688db1d2612ac0868b2105da3dd2113c1cf044e1c2c0e4871105e60154726834d0436004474a831c901b4e0418e480b81d6045a113c2f3044d200e0758189022d089e2bc870b03920864006801104ee0dbc11393f305424e02113c1cf0e22089cabe480197123d123d4c23f041d0c96192874585960d4238cc5170a362f2a386c05f2a850e9613e8ef0864b0c9438c805300aa0e94192870d1eda19941658711039e1c6402a821b06361ea4161471981d21d14192870d1eda0b2c38c87a98e16072473347198aee52d4113470d864a0b2c38682d505a60d44768932b1e011c3619282cb06a23e3a37aca451482128452446db801a4aea36bc04f01ba01d2192c32526561b5c16882cd1db11b5e16583250dae15e410c80110e16072413b836f044e4cac7b882db1d951b5e02a831f0e22073c10d831b25350c9618f80e90e89067678984810e1903a603c847b01bd01e60e785170a361c4438c819d00f223d4951805504360c6c07486d7064a0cec19f8d471a92128c46e46d791ea1c640ce80552546014c1d2cf01115a3e4a074c8f5033a015495180530e3203a47808f93026f15b412094ec81d31c6438881cf033a015410d831b11ea4a8c0858053048a237434e88550f523c2a03cc71901d201e40ce805300aa090409b856d007652547c9413781d21c640ce80b71d4103a638c8711039e067402a821b0636014c03c82410a8203a442f929911a21a7409b8157059e3dd401f92cc826f145c28c867b2af503a60ce805500a601e4120856d1cba0b74a53879501d21dc472a86da80f301e436b8e79033a202c6b992a30dae1c6409b84d7039e1c4402a821b063620340c580350dea1da43cc880110060e942104803833a015402987191f26091495184d70a3614647e2874305fa214c7ba4801833a015402987190dae202c6b9880d03163e4c1228711039e086c18d80350dea1da43cc932d10063f144008f74901b1b5c754480b9e161b5e36b803d0f5306746b980530ad61ea41da4803833a4a8c26b851b0a32214a37ac111022603a407580ed05963954ae38f7c8daf0674029856b077a1fc439f86f525461b5c401880b27de135c23e8b891f01202e2be80790e3239c49db8f6c900706746b980530ad61c6407583bb05a20b547c7480185fa1d0a37ac19d00aa1c64780819d00a615ac1de87f10e7e1bd23d4c7191e021fc439f819d00a61b5c37ad3ef1e2d1b5e0ce805480f3067437a8d7300f21b5c7854079833a014c3d4824f0dea217c2a08719039e1c44018856d00aa086c027831b00f21d6442c93e111ad1b5e0ce86d70f53067437a8d7300a61c647c98f0121a600cc12695770ff24d543ac94fa8deb1ea44008b89033a014c38c88031f263db42b580eb0dea06347c748038f5220045c4802f00de067402988030eaa1d643b787f9109603ac16881149007093c01780790b46218a400c719033a3e7436b8fcc8f53042c22b88d28f3b1e7401e80331cc11e7676e802f1cf11d163a2879d1da20b6476c479d85ba0b7c7c747459e023afc16d8f068db7545c08980ed1019099e78995071d7d067638c81cf0a361c4428e88a5033a1d1413380d1299a1b6c18d8049253211e4995879d1002200c01f8ccb0fde1ef44058e7f1cda1ea49d3480b8492534c46e48039fa23a4c73c823d02a600c403c48018ea21d643de87f919963a4c7ba8fcd0f530bf416786c68f3b3c5c785870d1cca1d360a982432915099e3a2819d114a1c640e787111fc23f1413380490e9a4cac94c8f0d063600fc665805f0ff239ec3ac94d48e9b06747e28745114a1c640e7871106321e72133c267033a1d14452932b1e1a0b647d74267833a3f143d48745114a15dc38c81cf0e221d347bc820526564a643c186651e1a0c6c1a98ccb2c9a16443f7824906b24aa498a8e7b1f06171414080411eae215c133474d833a3f143a288a50e32073c38882a706321d349958f0c8f531d140ce88a50e32073c388801901fa1b6c18c8fc50f3b3de49958f0d059e1d36b26823d04923cd49d18e7a8e8b067445284d70a361464608847d01d200645c486db1f8a3b7c7bc82d10b0e3f8236dc51b0a3a23da0cec51b026e135c28c819d11dd161e0a8803d0953161c3f642c782a20eea0cec479114a135c23e932b033a3c5c7e88ccb0ff21e5c7e88f17058e3eda0cec577118a135c23e88a50e9a1c6499584a9040216440e78711033a0c64332835901fa0efc1f58201026e135c02f80410052102c210419d89ae11f4452874d265612a494c93a3033a3c4c7858efb1cca043401987450db506760ce8fcd1efa39fc16782492c9906760ce8f751cf204340a98051049200c43d48824833b00fc66587ef0ff2207c3ac810d1cda054c028819c89531c640e7871106363ce477a8f332532332c2548f268e9b135c23e83bf0e32073c388821b06364a643a692f5100222ac1468fcd05fa202c3a1879d0fee0aac757480189ae11f438c8711039e086c18d92991fa2) (q (ReplayFast.packedGroup 6 0xbc02994cd275a0bb407881891d3a3acc0868eaa81e300bc7d2805501da03441928fb70b0e3e3a04cc0d100aa14740178053299a00f419283b70fde1fe43fd881f0ee602647f78fdd176622ac0868f9b1e6e1c347bd4099864a034401e8055076e1fe43b987970a3a00bc02994cd01e22ecc04c8f971f4a5464786409981a2015401e83b70fde207c95587fb090210b404c846281e3034401e83b70fde4aac3fd80530a3a00bca668fe1085a3ff48208f3b2d4e3d8a02ac51d005e014ca6680d1007a0c9403c80df00aa15bc99c87ef0ff64aac07884751fbe3fac2168ffd0b9602641d58f39026e00249d18f7d06120fe41638f9c81e31214068803d00aa4ce43fc876500f2037c23a8f5f1d5e02442938fb280ab01e406f805501e211d4aaa900080ab14740178053299a01e406f84751fbe10b429c87ef0ff64aac04c8055026e3df204cc5430a7e026209bc0eb0a3a00bc02994cd1fbe0c943fd87bd1ffa0acc79c82fb274503c603c80df08ea3faa02ad2ab0ff614740178053299a01e406f851b0a320a9caac888d1fbe0cb445080f11ffa0154b538f3881e3146c28c88a120821bcc21688b881330eac00383c880ab20047af40538132034401e807901be014c7dc87f30e9203c4242955500aa091412080d10ad600bc09b810b1f523e947904137805e3d2c7d28ef6821718f496840f180aa014c0788099005e09141208f9b1f4a3c42078c7150e0603c432880d1007a014c7dc87f10e7e1fe43b9856b0a820264085832500f2037c28b851b0a96168c2d581370b42090478b8e3b08ea099a09bc0f10a96168c38a8703026d168e068803d00a63ee43f8873f013218f42d48f210ef201522a5c0f101a200f40298fb90fde1fec04c854b0c7a168c7fe80548b47014c01785a1048a3e947d4454b81e21c54381865101a200f40298fb90fe21cfc2b58541013200bc03785170a3616ac2a585a3084638145038e108b47108c5b4454b8e2a1c0c07881378ca2147421684231bf503c613e816901a20c9409b80ed022e03c40c48f068133026429cc7ed01a10fe603c80df08ea3fea04cc02f03a6073c0e081c90e22026429c93ad0e323e94176955b0cad02662a587f10e7e026406885170a36014c2a0856b0b5a0fe4029851d0a2e190431e80d10ad600f4017806f0a36168c63f8c8908962f2c5838c5704fa3aec099834516ea50322d1c51d0a36111c63d84a116023144259c3450965152e28b851d1932320c224844714ea0a8c64e45398132145c28d83f997963c5a1ddcc6718c2111c2248c690546299a04cc09901a105a60b480d0826f014c03c80df08ea015478980d1064a04da1d4c05f27e50bbe6fe8ac90892384a0cec2a32d2d054e9d080371e4905461518a7e81d304cca0a966681a33aa47e8807901be11ec23a8fcd005e147406894cd1f8a120476e85170a3607040e481991f5a06245748c0f094e3032068cfd100f2037c23d8edd064a073c388805300aa150410d80d11f260c6c34e815102ae1a2c599867b1e160bf49a38f7481a3014c03c80df08ea3f3423d8edd01da00bc7d28f0b0ada223c7d640bd9ffa10b440487fe805f00bc05e4099864a5932017c099005e0924192964d1fa201e406f8475013200bc1248031064a03a4b2683251f9a034476e87550ede2eca068c8db12d63a4a017c0d100f2037c017847b1d7d00be03c80df08ea034473280991e2e054c785802f02160c94789826701da4e4c3a687690a7206741d4411581ba226204cc099022905ae3c7873f2a1904560688f17022a1e547e883252a3104560688f171d0200c43fb947b1fa1026604c80bd9cf203440b48e64813304542a582ef05ea0344192851b01322e040a785b28133152c068832500f2037c38585170392146428e879d0b463afc78584750cf60ba40a78f3d074e06741338b951e0e0db477d8b77170e2e3447883bb009e1da43b587231a3a2cf41aa856f0e7602f43a9816b0da60fe436b809911250bbe08a854b05de129417a85170942239428c8b850a3a2dcc474868301a20c9403c80df0e1607243ce85a31d7e3c2c23a867b05d23cf40ce8267171e3c1c1b68efb0776013c3b4876b0e3e2cec1aa856b0e7602f43a9816b0d420fe436b80991105168e192807901be145c28d8475179608fc96085a285df152c06885170a360bbc5be814f05ea0c942d9c8a31d7d0bbe253854b01a20c9403c80df05ea1e742d9847505d23c4c1338efb05de1da22d9c07901be1c2c28d81c908ea19ec1748b8306da2ce42d98377168d16ce1928fad1f663b642b993928a970c942a545a39f9a1204749454b9642055a29dc58f07d514d61f5858f0b7512ae147827e8953152c2dd449f8a36146495f43ad80f2037c78984771d7d089e6bf84a3168105a619292c0822b0344780832525823e4a068c07901be11d4113847b01a239c47308e791cfe209474040d180f2037c23d879d08ea089c19281d3039e07040e480d11f3a3e4c32b8ed1101e03b425440d180f2037c23d879d038211d4192870b039203447718fcd1ff6053408a88db2a06168c7578fb30332062456f8ae30cf6127c1a18bd4822b1d643fc87ec81a301e406f847b0f3a089c19284ab01a2013c121874d1dce2044076816881a3089c03c80df08f61e74255851b0a3a045441688250ea21d6476187fb0ff2) (ReplayFast.packedGroup 6 0x231c8d1494b8476252c121823d1cc5254e2b796650be52546916894fa582455a4a6c8610fee21bc665902a929708ec737823f1dfd25269939052928f454491e824d20a925168a892c1244d250e124823d207d250633b89408d0f08ec34349418ce20dea3aec75d139924fe37e87090ca1175e2eb8b4106862d7249ed197048e414a3dfc915069d10663df841917ea136c6f3493b83e2039a49bd1950482487a49ac005033e0684020856092631c4448a466da2c6418c126926482f7070c052835a82f3070c0bc866d063905e60bd81790d9924be1c9835b00520154081831c9257158c09c492781863b02391c723269d122e0f693172bae2b4407381c109152496568868890ab15ac4b485aa8d7b215462b40ed81da1af2478cc5f11e232d20eac1d52d220d62491c03f2111247601e907a867b07dc48e8335067a2d3248ec91d02ad1676348859c9243465c8a482412455247e122824b225524761a3834316350a161429088923731e46278c7715fe31c438f86c292330e4402a49178dfe54e2172c31b063a0b941a849158636356418e4913a74a4e32488c03f0b0a090432b430f861e0d3a2efc2470bbd24265808c83068a3142262c41b098a10a2483c0a10ac6106a229c4532671240e2b994d69203522403b48ff868e0d045f146c7a6de1b1a47dd12f22de025c8b841378a6e04da47cc3d50051201e2538aea8baf0d1c1a08d86812f175c04b842d100e3ff247ac04f047e267a478c21d1a7123be6ee882d0b7d23a6002802891cb0e4c1ac8711020204f246ed6491691236e0ab8b1f094e341204fc09f0051235eb4983dd07be51fa469c9cd2d263e8a468cddd28da5a4c4e648c595ea2bec19c8b0a917345ec1279030855b34e462f8dc31b8e32d41568b508d2f163434b48a98f862bc2452cb6d166e002c59748a39692584c6d948a196be2d0457284f916ad223638883188e371c6c55b486388521394241485f8e220c7242bc5eb06b1215657d84a318a5214e58a8cc3198d212e39386a6906f15dc0e4867e89170314245482d8b1e5a423b3c39100f203460688766904b1c4c0e6849c903717ac2b24811823e00a2404c7071011203e26f8bdc901317ac3884801aa3a2d6a365c6cb2a411ffe14686cc83eb128c0fa437182ea015407f83708fdb0724a2a477f821e1dfa3e9c4050f3d1cee6af8d3b0e7633da3d8c06704651e7638880788e2b0e5403c86950e291daeb148c4d18da20dc6334769a29610b48a645db8bb61d9e36283588ea71ec4348835886672c8c1998cd08e371c6c53f474d8892362a39dc00b1bd51c6e52a8abd1476320455d471983ca28e238ac395057a4c7225fc4bf09051c46349868f06b11bd656786f48e1b179403c470b8e4e1ca46f44227844e360a381cd31064e361a379c5991c111b86828960d24351b5e2bb866526e91af60a180548d1b160c32b468b8dc60722333c76d069d195e2b594928c8315acaa3938c8bbf013c2c28fc28977569425d45b9a17a10b485d405b80b6555a2d9c81b02ad168e05280288b4309c42f5454b806a1dc43b1935c8a8316fc1a8834f0b1a4112232c5430b8a1194257841a8a7f04ec24c4539806e54c228ecd7d0896361228dc5e50835146636885f48a2f087439283292cc20e8a1e2c329043a0f1224fd5fb15390d9e1b38274890b024c0a944818ac61024052446399f233d42238cf68833137c26c8bec87f705e41fcc175005104e60508418821304e408443c584ae597c98143ad98d2299c63396bb1a410eae2b286a8874b4dd42ef8422803b007414e406780ce018c02a432d888e29120d3c033034d0c9602080b685e3129c394954125720572032c09f00a900be0178064858f00bc65242bd805e0af2159c02f0d190a360178ca684cf00bc37041d5805e57b20e9c02f0b71073e0178666839300bc7d041c1805e2c9a0b4c02f1f0d04de0179344822f00bc9744101805e50aa07cc02f020103c601783fa81db00bc98940df805e1af2068c02f25fd02de01792b4813300bc07c4079805e1c6a02ac02f03a9014e017806507c1000e0048003015900be28e807901be00bc068805300aa00e405b94cd02d203b42f680991d7e3c3423b828326723c4445487ef090a0ea495487671ded026628e802f00a6015405b94cd275a026417b8ede813300bc0298055016e4eb4078809905da3b2a04cc0f1013200bc0298055016e4eb41758f8081e302641fc80d100aa00e407693390fde1ef402980b7005e0c940e981cf0382072436382fb274603c417887d31e7503c60298ee68133026408b80d100aa00e407693390fde1fec0178053016e4eb428e94cd00f2037c07888ab25ea127c23b82eb051902660688055007203b499c87ef103e043404c4117805e014c02a80b700be0ea414f8b9281e300bc0298055016e4eb476182eb1e4d03b60b4802f00a6015405b80ed01e23c8417b93ac81e305a428e802f00a6015405b94cd01a200e403c80df0a320cb413e8f0d1e2e0eb478883b70902024c21687ef0ff64aac1e2853d075503b60b48053074a3afa04cc05300f2037c23a932b1dc501560298e8d02d255a2029c0d1064a4b0407680d100aa00f404c83b70fde4aa403c80df2aaa121422b851d005e014ca668ef711523c847488fe905020ea2076c0d100aa00f41db87ef103e03b419281170a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c4208a17000a0d3c38886f306a10a660308135054a001413c8237069e0a64300860d0e22210438a8a17853a281631895c88e2b0d441a786f38396411214cc2a504f20a6414e863110e10a6639c82a505321c543838620846f0d4403086f32d66166c11b827f0402281439c8621039217da502c6730ba91886b6487390519060ea9a92ac813f0c2c07f809f00a904d60c1853303761cdc1518493069e0f9c5028917127e194409a82370c422454a184a058a6606ec0028351069e0a842fe860526421c44822418386a20d3c1f38a050542182c9908423122e24fc174831d04fe070c0c14a15968e12845a64a1388060d62507ca3908922d12502c06105464df41a8834f063e0ba450249ad838626b2502c06105421d745029321054626ec16583e70cfa19d433d8a0f12eb157c0be89749423187413f4975820a25d2507ca11000a19342fe850f0e2251fc11c8a0e9423245c18e81c3141f06eca1c497592ea596a506c23d292d2256225844d159a38745b987271129282e196844d1415282616f95188447088c99048098e1e20224c4c547271d24669a08078901700a407fc0ff13111a2670b8d9316d2270c702447d82e61a220b6c393003e03e40b6847c8d1313bc344433b8316202a161c33b163e0d04672416d87260d6c34c805502da142a081d5c70cca040c07f89190585281e5b48e05094a385a501ca630dd2307a500c22d0bed26365a28b4b088e2d22386c24b292d0cee19d8335168517862f0870c8993132423e4871931a21c24ffd6552d7527f626a96ba93f70fa45db951509860af24fccc1f2d91263698d8ac7089237ea4c5cc6f18ea112c53448cd96625a64541844715111de63bc856d284923164c588cd131a338a19ec33d118a27e41a295a293f3321c62d49f78c32585a196ca47065a28fa4fac43f087a51740de81cb2b7927ce51e8b69089a2d9a4f8cd071502113468249ef8a8e53fa0ead3c303a927b627d95f293a300fc4f6479d904a1d4a2d1c3930f3902a605485610b450a6e379829b00f1173e2a885490ab20e922c0c5811612274462c45818b9e16022dec5510a9216f2230c4611b75247601c891c93db00dc01d908290e321c456249e993d253724f5d5352dda53724f4d6ed09051b0e38f86c293cb532c6e144bf884612fc21448bd917a10a2254c5530951278e57c8377161927860f681a10332071c133823893bf519c5f749dd87063532194c3291879276e6958375178d18a693892c122f110e65358c0b14d618a421c49d989aa110a4ebcc7514d2113463949d598be371c2d48dc493a72ffc5fb844717f927461a28c9c911b0adc44649cf8bae59124e5cbff0b5230024e3c2b706da1c1c48a49c38e561b0a4e0cc7715fe129463849b5a5b213dc9e386750376108437f89b52d5d26fe70c8d95070630024deca3d1592129456049bb80224daa4dbcd691ace16a462149b58b360c724d8d17b258249ca4d7c2b706d526b60dd8198821715a408546c3868a1b0a1d7c1dd075d03ce00280f28977191425d48fd8ae206c23a0c6650e810e762f4839c8d8b011476342bf8d8a0afa37cc1df2519097617486f880d301a412e48d5800a0d62343c21b0d0d05560f08154915f137447e42e180660b82288c8d52bdd0ebe28883ae83f71734457409583f602520fbc1f7180921066238fa28ba315ac2e844b3894a12ca25ec005097912564208494935326a422489ab9bfa129c5b049a9947a129c56449a7953e1d346c849a5a18231ca4d1ccc117620df465649a1868e2aaa337d2d3045a19ba410c82125a124ae8e592210b9a254a00ac5e9125600524ced1e524d646d404b9268917b22f421148fb91f644f242bc00510ad266ea1f9148873b028c1ce44c5898a108a4ccc4230836265e27584288eff1dfc6794329a5f20ca23bfcdc91b8e2f9c5a88dc103b21dfa02ec05d125d26361a08b1c91bb23744c6488d911a080418a4995868a2e724c9c413082a154400b931493230d0c1a08b16931f0d0c1a08b7691bb23741a083471b65263662b8c99068a2c1a4c5c8cd18591c0e18a831b040a1c422a6c8410a990c8638183211a7917ce2f992eb247d073e0e7849a91ab275c4e888d4914b22945b54989820601524bac97517a10afe15f836a930f489c91790b1247e0a0c91a45f3a44e42c491f92350ade00e42f994332a610ca65a18329165d0e7e9e8839e895b00142564985973e31b41c18c4c9307137c6e44975ab9625d24c0c9811aae0e0c1ba8c4a93032eb45cd8b9c92ff360cb388ded08321c94a0d473b8e7637b22aac55519b102fe05f8be892fb04ec24d497b86ea358a42bc37b10ad25e6aa28b4092ef07945a149759a9e2f6c1be8d9692e711f407c8c1092e32ee4671838319f925be913949722a11d4e3a9807892db1ccc37546278c4e591a4b5c5b706b125a68b092c1249108e60b9823892cf07741d14965a6421f2a3ffc7090dd51f2eb2187cb238208fc8bd4239838e08e40b887fe92c707b40734961a05a4b0482e495f9dde4b424aec95d0492090c894495da05a08f481d495b92b625748b2824920c92576125824f2059256e90f9147049a41424acc95920ca090c8d74959849e091481d45d18072174249bc937228e44a41229164926f24dc125823d235d255e81190e7047e437240dc707103525562718412918f) (ReplayFast.packedGroup 6 0xa8c2e0827f06a219ec33e867505d20b2c14f80e301ae597499089d913d227541ce81799b9235ec1c18be680bb0054043835100b227b433d867d05d20b2c1a782a3053e035c18f85ed04f201744e693df2d9227bc79692af298e17044ea81791ace35a44d187270c32190c435887d0d4a1764ad4961680bb19ec151829f27ea4f7c4f7405986a219ec17482cb069e005404382a30b820a7c07280e32a160c7c39c805904fe01744e68ddd12d226c44ea92870852135c2e0876b2ce226c47ae829b9b0e16a46c2405d80be0c3c9fa829b00aa15441b3405986a219ec33e867505d20b2c1a78015010e0a8cb2e827900b227346ee805d0c423cb46a1860080bb0b2c2e092870bee25a4a3f81c306d226045e989b10e2a16a46c340598bda0d4433d8015010e0a8c39c867d0cea30a41a7829f01ca038cb2e831f06224c841879655051a2764a36805513c2168c57686ab00b225fc20c805c8bff35ac6cb8375180516e61c0837f17e910de21b83e28abf36e426c8daa8a9731b41c18b9e885b34d4658821d18ad0c367978dda8473526cb3b8cfc80bb3d74b0a401580ba005418f834f06a20bec17482391f4609e412d82cb05420a8c00283e90b6a16dc327864903920d649ba83a504e210f4339830b0bb20414b4589ed107a513c2ff8475085908e600a805d127209fa10fc8630845017610f834f06a20014186827904b6038c072807d04720ba416582fb00fe005418f829f0abe2734344805d277a4f74297871d0dfe1bf42dc892f06da022c2a5471593022f4c2d48bd48a97571414f80d707d2108c339859f08ea152a1cec39d24cd017600289e901465aec387805c8d13273414f82790596038c00283e9095215dc4ec89e908461c522afc0e501c60c4418785b900a90c3613f8015043e038c072807d00fe0d3c1a880050af60ba4614829f1f46157c1f4839908be162c388830d28fe24bc2e9817b090210744b9455f87520fa21ced259218612148b2421f802a124c152945d0abe09e4136828f069e3e8c1a882e905960fa4988947f0376087c29688bd073a1a222afc2a506a20ba41a7827f0af60fa422f93810b1622cca3f416da58205b45e190cb21d2149c049926d048246ca216c55f2582491421692468bff26fc4d1872b0bfe55ca38ac1050ce51bce6b283771c291b1e5078b488d1319cc4de830b0896281a339c673258245c48be916f0506423a339d16924d6432426392748c672a7c2258d8a89eb182427a86508c1b32ec53c4607951a332a300c8fb258226722eccd8d168612946ca45b983860c7414792f327e9152e0378a0713820c2c2a5855f0b724b040a9924e8a97185c4d195730f6a1ecc3d1886704b2190c9608153218e10b48624441824a03ca19dc55126d218aa0bcc17922b644e4894809722b90c2e6fe8df5094a2d8209ac13519ca2eec1c18d0a847301fc079847b0979088e12091ba843f26644384179a582087a09ac1351b2e0e145ed413586fe181a054d20524de49ac15a91e4813f08e40cc4015815205e49ef80a902f24ef439a87010dfa1bfc14f932127ba4f5403f80e501c60f9c111813506a20d3c030831f00de001413f892f013e005400f94c904e61d7422095150aa6138c23982f505960014603830b0a960cec8b58039212105e611180a9026a0a9413f826d04d25a2c26781788abf459c8a0908b22be456436383b882f30f9c1a78351054a0a3c0bc8061010200ac9be8005063e01bc174854b980e0b2c9ea867d0cea1c441ac831d0afe0f3c0dd85f90a5a11d4185833b22f645ac8c0913322ca438c8a2917322ee0e9c0fc89bf0b96196c4118784867726dc8b3863d0d110c2e960830b130243a48659203111d0c2eb25891a844702a409a8279044601fc14f93bd26421bfc39a93df01c60d3c1a8830b000a05ec822421fac96476410f90b88447001413c80a9026a0d441a783e700c20a949be82230c021cd430686730e2214ac22d826684470d3c111860f0c060cec4208a05053a06f496c433b800a0d441a78309136908de5ea8be284470a041a8834f044608dc31596c8846f27bc1a8834f02f24c72111c9ef000a0b2c18496c90cea5abc9ea85c5255e088c23a8237052626dc8b590e3228a200c8484293a116450486e91590676458a11bd2c1046e26dc903926d23ce56ec88d4237a48e442c92591d9217221b40c5854b0f5d05b64e8821281530d4433d80a907ce04d411b834f00c20a4c07180e500fe0a7c002827f013e05b421189e929ba028c1ad89c9005105b61a7800504fe027c3ae8351063e0bd40b6429980724af20b6c0f3000a0b2c0b68974852704d439c83e7015208dc1a8834f00c20014152849304fe09b414981c902f20a64211842913f60f3c33e83588533001433e8359079e21c20bcc2e9139902a609a823706a20d3c0308279000a0a6407180e500fe02a430786110c061c444208739125e53240bc81c302f64f3420483e5086f4d0415e4179869e1c443b6831d2cc605e2054c3510cf602a2186c6e30dba168a054c299053e01fc07280e3000a09e41f38135046e0d441a780610e7227bc186870f0bb224bc6848633003e10dc0bd80a9063a221c173855e861b27bc03f800502f21d74a8a828706171774b644179861603fc186805500520a340bc8078853309e409a8237069e018415282990c1e)) (q (ReplayFast.packedGroup 6 0xa8409f83a51bba1cdc9cf93eb05465a2c15745b385424c8228bc6710cee0d6225ac4b50a2e4fac47944b58a2e4fac00983f30c6a317c81482770969145e2168511874a273a216c0130c6a0e942168277117a50d425ac86b105e21041da87f30e924b4482d91a3048e490a216d02908590e9600983f2873f278c57d421398d62bf42528c62812f472c90b9195012e48520e7c82d06b215940e740698ae24b9c109401380d21cdc95881bf0c925a2c41b80690e6e14ac27b968b273e0a841518013027e4c841f582ae802701a439b852b09ee23cc009436786ce0d044d0436794720d0c52442ed931e2d12129c237068e1b62009c01300d21cdc95881bb062a0bb412942ad96da2d8c57388af16c9094e00980690e6e4ac40dd831b0b1a0b2c32482a1000a18d42bb825311c9004e03487370a5611ec03488770e6e14ac27b939f0546004c82a91032162486c0c480dd14ad004e156857904ee01a443b87370a5613dcb4592b1037e4e7c32482a1002616d41d2401396a223c469c8dc71af605e400942ad8aee0b2c03488770e6e14ac27b968b256206fc0dd939f0c920a8c0e482ad0b7e20b4157d3ab06cd0ab600286350b6a0d64129c5c511f62542034c2a3054201a412982ad11e64eac82a42ad8b3e377410682ac84a7094c03486350aee16fc2c6858f139e0e7c157842da86a25ba157c5bf0b1e4e0c3d382af0d9e0b2c4c4439f84ee25fc21494e11bb90abe4a2892f08fe3772129c069139e01a41518253286a489c39e923f0ade0ed42df938318ce299c3f7858f233a11243fd8b79245d094e2149441132e14142bb842300d20a8c31a82af0e36094c13b897f0d8e01742d94253a706011c45a903711f6094c06e85cd0146411a157c0690b7e163c2c6938308460fd421484d70c9e0a8c31a82cb055e09dc10a869712fe1b1c0b488ef0b72377428896710d56070c24b93cd2606115c25a8dcc855f2514023891b01461442129c5bf270616342c785110c0104de1bf839e80d301a4479806907d60efc2cf82a3026e31cc63b89a515fe1ca41e687c718e104de216806905420fac2da85b70c92193c2cf863504a609dc34b897f020a0f3409b82af0dd60e96002863503920e941ac442d80d218d4216851704ee2f144bf4517978a25ba216c069054216dc324864f0b3e001431a825304ee1a5c4bf81050a2e14dc3a9932b0b8a141c33d86c7085a2b9c46d837f1685145e15083eb00d2041431a859f04a609dc34b864f000a16dc32485b5026e0f341578753074b1b1c2e2934726564abc2168b6d166e0ddc5a141378c6a0a841f580690b3e094c13b86970b6e19240028517020a0e9440d81368a2f415485880dd0be50e9632786490b6e16d413b87c3054618d408283cd0d8e26a437989a684a70fac99082a30c6a40dc3008949116a1e9c082856f079a083430689a9134e34fc48981fd01ba145a034c42905420fac99085b50b6e1924327800504a621dc19e839311ca156421183a50bc2100c034831505da09fa129c50304a61924327894d04ee1d9a4bfd22720aa48fc0fd91d28ecf16d42db80050c6a55fc36389810ece1c1c9a3836a929b16d42db86490c9e108c4a6827e92a325444a9899a929b4dd4a6f81c89153260442bd213292e451a3e1c00507221d9c383885702020daa129c50304a51e9e81b89490bea15bc4a6425385420fac99085b50b6e192432780050846094c1c988e50bc2100c0348315268e16d42db86490c9e18d44bf425389ae094a3b6c56f034d1b865e886d9094e08da36cc7c311522d3c1ba8b3e8d8f24ac909425388460a841f593210b6a16dc324864f0c6a25fc103827726564d1c34b8837250e265c129469781de3d247d381fb1cdd094e57685b50b6e192432782a10b3e0a8c00281c90d2e0d64b5585e1255e1a0412986c70dc208de5ea82368d8f2e545a687c31a3a1b62216c76d12a651d2129cdb50d42220c3d387eb04a60e8c21688070d8d25fe4a5883703920b2c9ba891a92f32da451e844b16c125d65338c61089631a22f3c5e70d9903260f880c887bb5a4c1ee469786b21a5c2f04947a02e42d4126908892874554960922a927b4b0481849398886034c9f9492fa06e2524960856f2056449c8a5803329ca4bd248dd037129223ec96085cd226d23ee81b8953129118c60b483588c031804b1543df8e220c6a1eed53307ba0f7c2cb831a81ab18c406a48bda0aa467491e90b1244e091c5c848b981ba299a344c9471172092c34440d581aa0a72451ca2f14ea0d14532488f9aea370a436c071158921ae49e922a90c71c4418b48418ad615bc92141138312044a417d1d5208e091c8c14811838a0a72401c0ff05911ebe99083ea8f0b39242528e3c8edb4cc482947158c2e585a361c12710211a2612490748c03250c300467389aa0a1a033c06727e50cbe26e8ad286430c84197413f841a08cc9908235027e5a42300c82f20610cbe6668b1d065e30b22dcc9791145146eb27964a8833135421e40159f4a00521fcc98117a61c542d48236873b57fc6cb432586e60e046b54237846e356c1be8dba861f53241fc836880bb16e46c4838517b10056a878014804f0c940788505004d016621484230986146a00ac3510cf60ba41a7801500de01644f6805d099e0c3c4e683679b92371c5a88d7b1b7e05e4361430f810e) (ReplayFast.packedGroup 6 0x4e3200ec231059609f413c800502da182c30786750bee007417c822f04be116c43b89450a6a208424989bb0f8e1d0414e8659039613dc9bd811f087108be0b6860b0549047e5668b7f0dea16a444a401d8cea0014093811f054a116c00e937f045a08bc44d416d800a0cec11886750a1e192c2fe86090542181432682cb04fa2784249860d034614cc29581d7037606f450c83e909c64dec1e782f9077e4c8434d82a707be21dc3388945137e250c4e085d9061626f439585a7050a02ec1d1816d055a1f9486d81891441183619d864b000a08c433a850f059609f41f483d311e604144a2433b84621fb44f6827904fa19ec2e9857b0c263cb44f78675054a14d49568a191376545417c860d0676278c164460d8cf60b2c30692cb08ea262c479894313960fe40c547ed8af608c433d897a84bf183c30188b305762802118c25f0c16184413e8279067a58243f68d4b0462451c90995e925811fb69c88a188ce324dc42b44b792b6215a12fc4b704fa193430486470c9651543f6825f037e5a043e28533179512de13c8005140627e415286e313ba14c40de8671096e0a724eec2a513f209e4002867113b90f3e1e789d893c30fb4990801292f73cb44f046718ce21b74371897a846308c405f4767859e484a2a7c0050a9d17ce2f98766844b05cc11246918d2228122cec62d0b3911be277846e8d3f1c7c34f45418aee1502457c1dd115d19be3379532944f0f443e944b5896a305c60e84d9182528960bd83de91670aec388831b08b622ca1e8c3d110d5288e3808d52827304e4b334a218f9a20a4248954d179125260e181cb129106360c5818f031a41fa50fc00f20251a3e091811d005112d625a84df09b639120c5d0f9243a062c855418383060352288d5e3153d04e60f28510813b04e404e869a827b154c347813c943b342c672837719b91d4e37f8752943700e472c4a1987d20fcc030937c942f2bcc6138345184114d629a83f2941f451c96092128bb7176c1b74a0587a6125a4fdd60714a22a6c1ba8a6093c70714a1146338c66364a4f0c2a5255a21c20b7c16f0149277606a887093932fbc5f584a315c910fe9569321087d26c622b865c935f125c24c86ff2a59263e0ab8d01094a2c7a435c67908851f4e01486790fa515562aa8aa890a7214c4c7886b162d263e4298cc3198915562aa8aa6925f128468b41d38dba1b8c0e9454f8a9e5272477cbbd149e11345df44b5896a3922442cca11932137c5d5486b8942129c58947d989ba36023e8d2c12115188666d8ce306ea2ee221fc43f087a034cb1d453b8a0e0682118d34b28a902a600a853b015208c4246801504f20fcc9ea805d05260ba447792af09ee298a149c7d110d627741a9837d0fa109ee6c28df107062fc2054c0150a7609f400a848d04f20d442bd82cb05d20bd413d80a916e20a4a054c29308ea02a43109159205a43748af856b029e4e4a149c96905261886960862120ba47f4442910a8c434b04126905c84f74594960924c8417090480f40bf84f61f6410580be8aab111c2268aa0861f37c46f684471ba909ee10585550fb108c61a78621135e4a1c165898f0b82180c307848d002a001413c827d0e221ce417482f50cea011c2fb827b28da24bc4b489b104620c3c1fc49af891a26bca2a48e594ce319c2268c688c430d3c24689ef260a263c00a827d0726188418886951bba1f2c62f427b869e09ec2cd82bd11ca0c724dbc44b1b390cb61968b7308962e2a4dacb9509be2bba472d5d711c919e60678678935f19d41a849a1800a52340918560933b33945ed83791a9d266e1b98bcc931f00544a648e591ca0d3a15acd7b06fe2f9a054c969056a4b04054497fa51237122cec3d70b3925ee34385d492e31d4c24d4197832e065402a4951a07a0904835494d87e64c341f54949814a04ea497c7cb130a596a48dc169260923ee1ad831c8a774c1429d85c091df0dac1b486fd2bb9239699f82a4917b037484548b5ab561242451d163292e492a435c97b1b112036388880c9023001415f836908b6204241bd069236a08fc8b442b5a2ea44f48b882b5228520be67c8cf7089a29fa3a9c7070e1e1c4c3a941398bba04e2410d45d2542035240dc2bd06b11f1e9d192a107d11f0e80a824f21211e9e1a18aee8c1b1b244d742ed931e36841a382ec8be70b3416c8ef88b734b1c628442d955a137c529409b8e521a7a032c09b00c9004e00986050bfa18242dc842d0e6e00143238877067a17cc38883170636168c15d81bb0d9a138c29845b98b72004c305827d0c190d9e1b388a28ecf3bfc1698f6a8bcf375455e84491bd90d961b285e68e37173403446f3abc257dc529405d80ba25c234bca65149a0e0c53b442d8d2e10b2363c03928e51aae2e69472885b195c4e785b9085a182c306449f893e360a34bc27d002519de2b788212719195e2dc83f28c1b40a415186350c1a29a227ac0050e6613d20bdc1cb02f5183632b860d01ba414c5c890388c1b405c85680330c1a425a32bd05901ba42d204ec09d00a918362c290b50cae42b22f9c87708ba0cf2237c46f1d5916e632580128a2307a40ef8a2c896b137472142c197062e3c2508b94855f36546c884a71685004e28880130c6a0abc82a923f244e00cc97684b50d120b048a844b584ee25fa1d2d22b20a609348a442af896a))) (q (q (ReplayFast.packedGroup 6 0x18c208bc1170521102e39586a0822f182439980050a1252045159291286e1bac2bb811726560d8413f858f05425374222840a852314ec3048733261e141c4be94370ffe104408b80df0522104428382a108150a4613f953505221e7a208c2f7265d102e30494370ffe045c20581a10f0609fc4f4842488170a8c00287330c121bac29b85012d2d102615193830757021c00943718e661942175c03729a2504a171d4bd286606c20d7c625079a0fa421e958b0b6e16d45094193835e03640c942c3a33e490444a42ab8e6615dc36e85fb0c8a1a2c31841b3803e020e021808282b305640d9426f8a3a2a72133c1e3094a1a0c1a28f1883670f34b4486bb088505661e681538e021c3ca9740bf9bd23d746c24097894e079417181588113116c1f9401f803e0a8c2bb9672803f0a8c1c384a904ce02fc00f80e301ae00542bb89d9011248fc8589227245e15bc1418039271a48d43fc85f90eca53a48e94089854612a407183870aee27642c580890b8201fc1cc801f012e1ce4082879d0756104436687d71a4d025e15185770b76163425480e3070e276404480e5053e0ea400a85c100fa01fc1cc80bf003e167c03793bd27aa14b437e870512aa11d49c884970596281c4e085d902a600a407f82ab04ee0dc404b4153861617641518a0701ae022c6938873012e054c3b44097840e09dc12c8097144a1e844df89db13461ecc3e481b282a74b040a990ac8113005414f82a30b8201fc13380bf003e038c2bb852f0d9e0a8c1c383990952035c2dd89d90b1a022491f90b1244e48bc141856f007248d4a0b85f923a502264bb82a3020a410c1578089093a586c20987e112921ecc12d89b7088e26aa133c0bf003e038c151827d0aea09e42e084a907320e1c2e9845f00fe2764297858d04ce041420883ab093a553cb0842678546035c05490b1244e474c8a88039020715cc80540bf803e23ca05bc39310ed009e194845d00430b0c6278aff066e30ba00fc02701ca038c15180b70206007c211827d000a17041cc92f108be01fc03e858d015213142ba858b04ce12a49c882f908ea03fc164849704de00a200fca5d05d602fc204807d0042120c081841d016e039407182a3073232ac20d8055003e050ca20857727020054431934704fd00862ae8021083502fe15180be8813040c23a82a307320e1c24b85770ac90bae2758103816e009c151842108524f7408193b509921ce448d410394ba009c05b810305d610a42ba8fa304fa17b400a861127ba2bb42cf82a310ee56cc1658945058a14840c68c09182a1c545ef42eb81ca038c4b94103804e297407284f30a0a10840cd80a10cb102de01380e501c6071c3828015277a02dc0cc82ea816f00540778393275a2c6477f8ecf2582040ca844027804e02dc3828015277a4a1c175c7c507220e4c33d88770dc23e32155c0ed258245448a59089224e453c45382aa81db489c8fb9197244623b491240bfaa1616f420d40b781ca0a7c1d4801501c60264013804114ba0014204827d0af20bac2148423016e218c05f80a101da1594a704409804e2974205800501ca0a7c1d4801501c6026402082a308ba17041cc807d25b200a426294dd081209fc2ba86110976117c388873912311316211857504f22892205c40b01ca038c04c80ed000a010452e82a30b820e6403e89070a99102e002804114ba102c13f85750c06159423c8496881709e425f8423014614fa05fc4c501e102de15185bd081601f4014402794ba03940718005017e009c1ca8713016d009e04c8026816f005405f83a900824c8c52e80e501c602dc2a6c47b084102fea858a1f0a0a12f205bc54d020627a413f967f2dda2c644fd861b017e3e3405b4a5d81c60a8c22185770b1524764e8891c87ef0fdc963497792ee36440f18b6692ef07ac4bb4a5b8fd64efa528c0ef1d3e3bfc71f8f488fff1c043ff45b189c6119c2d885310e0e554a04ec43d0886072c04e4a2b8a120682514cdc5155e112c6de4a218c1202a2256c4ad237a49e250dc3110469048662c8f5d192d046e0f6819f023604840cb48738546281c2ec830b0c2e585c43981e30db128168ac91a504224172501c1ed15a20662500cd8517e2378c27c8df08bbf18f42ef4049809239da4dbcdf92ae632f21b2cbf317d61294572410182020d9403c44ad8b0616248e04197895a065a4cdc8352065188631089b706fe266a4f0c9e11b6527ee27893b493db0bf461b49e38496092483542b5856a33ca100c20100d600a22edc0050bb527866d084471b6d2776a218190936f57545ec489ba55e226a4bec705263d24be497815684df09bc693954916e225ca47bc2a311ed0b3e16792c092f708f48dc48f7a6522792459d167249e419cabb91b0912b22548cf489b857e0d6244ad17f047a471238cc1fd0e31203e0fe880f03c22a9a432c2a10eb91ebe1d487ae873b165c1f24325864a0e7240dc64f0bc1203e0fe871916911fb654f8f5d15891f1e4078dae88d7007c235897c8aab15546cf844d136d1c660f48718851b0a3440d471f907a2b8a2d3c5a702ad1a7634e92cc8da71c7c36940e183ce4eec0704741869e004a306c8651589169e54484a11509116e47b83ea8677182c05442ada046445412690dc84bf1b6403889fa803b0074118c0a90c9608be00a83f282db13bcaf9411f9436) (ReplayFast.packedGroup 6 0x42410d8005067a21dc18f829f027a285c9fa8547079e320c42387b90f664d343f0816307422eac1bb841b19410426084816f189231041a28af882df001419e8877016e0fec02a94c906b50426002833d10ee02dc0d282b702de00a404c80f902ea04220b7c33d299221da066c005067a21dc18f807d00fe033401494c9051a05bc0d2c1a506820d1c6ad41a5967a0d0c59a416f851a01fc18f8877067a033403e80050052104ca9982a30b0203941c5816f0e4e16a41a383430dce05dc5a386b10d0606943c588670c8617b4479831725b2093a18bc405084506961a183470c2a185c30c82ed161e4ab4513840f030505be146841308c20a7c43b833d00fe0c7c066807d000a00a4a64841301ca05bc220823682df0a8c2c081a51966186418f88772a6636a42898b4d02661ac4390838b051a0cf403f80cd00fa001401494c901ca007c479835d062e1a0437f870f109e21343e987bb0fba0bb40b780c32ae60d5c0db81d913c24fb45f1435d969a0c7c153835d17c603cc362893686bb1f6c96c88dc82df1ac4151800501ca038c0b742bb890223ca0b7c35d0d824c0412d8be31b5a05bc49a84810575069635882a30b021c84146831f10ee54cc1a0899106ee2e0430c851306e6222444987d5293e1fac34083a1062e0694a084373851a0d0420980e500fa0dcc26b8935136a23749ef88f286e70a8c2c083770e42524447985ed051a01fc18f8877067a033403e800500520a8c2c0842327be101446e844705d90a3643b833d00fe0c7c066807d000a00a4a648413051a3284624829f18b60a8c2c087211616078c1bb83a10fc21f54358831f10ee54cc646851301ca038c50b8619293e1a0418b82a706ba0fdc980825b175632540b789350c360aee274840f2b862372146c07f063e21dc19e80cd00fa001401484132a660a8c2c080e501c61c9c1468afb18a631742898683053e532450b8c41071e1864358949f109a2224415848f09220dcc15d8981126a135c3694373877e18641c785130df61edc496892910ee0bec2f885ef11e63f0462889272ae60f043a1825b0f3612042a2845918a90aee3588727293e222436a428d85461604393807f063e21dc19e80cd00fa001401484132a660d1458185130d06098e586833d0546160443b80e5053e532450b839f15f21864a4f87e110f64ee456e88dd126a13fc479424f8546263209ec2bb0279090e14f93210453007c1f442138e0e1bfc3438a1a8423084c108867b0bfd084e4ce8213179e0dcc5dd421386ea0dfc66e4211842257345ed42118706132a0c3c737256206fc0dd82a3000a061c30286090bfa25c43a981d504225674287828d0b36021c36689150e81084623884c10519061e271968b0e6e4ac40dc939f0c960a8c0c3827904fa021c1b4821302f2256c1a783092c69061e32587372d164ac40df939f052617f430282a3000a084c043864704fa256c1a785a303921b320a6c2ef134e0d0c4d241139b9235ec1c092c080ef2aec55984a1156d01ce0bd880906350126024904b002a084489d8049209609f48f891d1003e47bc31e82a3084631d45b483411b25012606b80492312013c03991e30066044c8f7824700ee1d443cc932505f60d3458c91d0822701cc108913b23c6476c02491890546035c99790a521e6062408991d1015247c42b78655272d044e121826280e7084489d82f7042244ec03982f323a101ce87980492312035c03987550ede053416590a50226476a024d1db23c642940c391d100920b2c11491ef049e43cc0c484bc849f0844995913a8453084489d8049042e0a8c9c04049842244ec02491ef264600341144049830e4744127804921e6098e0a682db15e901260c391d1049e478c2b582112276035ca1e8547053e012498a4187a14a478c15180d71eb63d6418f80a923e215bc25d829f23de4c8486991e905c21fbc3fc80510b06023404787fb0eca22641e580af0266061c0c7818914b247b4879826308ee47aa25ed0f3029a22c2108d1e30422462425e84bb23dd12f625e904b214a15cc9c694530ff112f625e801f0e1a47ba193c2a3015108a614f93f28423084400f91ef0482525c8f14211a09608448f783270062013c06b823f00ee1d443cc82a3262215fc11482fb069a0b2cae043278062013c06b823f042247bc03b87510f320a8c8e885770b7615fc11482fb10ed084611f8031009e035c2c2856d042201dc16587510eb21e6442c93250b5e0bec193834d23a112f600a91d089770a8c0b344a985a203ac2c3445f81ba240a22dc3e7010d05ae2b6824d02d6335a222ce77000e0b821bec0dd0bbd06c605887f3077102c604887ab0ec21d24a5c80b106fa06c2210c421070a0e0c6154421972e0e045ce441b8826016c08b86cf083648fc91384212479109e2e68ee8884315bc31e8bb48837016c00285010a0e50dc3ff92970342048c08e8479252a126c0828ddd084e289c241932b04fd104e33d833c844b26b424d405b8842104c30486110a02542c04381ed044a1a6c4f2805b083510862808609082618444bf81ed0a0e4a44073441b8a0e24d2209c01d0a0e12f2208c6a908d623e20fec1fd0745045e2bb81170a0e14ec948929702460474208801f1342005c2ab93108823141c9488117000a14042e085bb09520074a2083cf10e10a4637286df0392)) (q (ReplayFast.packedGroup 6 0x21c2076c47b252e4cac02082a3003e00040f680ed1ba64d642148783062a0ca462f8dc502c2041a076c47b252e01040008dd303da4d643c18315033e071c43b93e301da0426000801c81db4a5c9958041010a021c6e98061038205c43c18479093203b46ee921b22a21ff48fc4107a45647ec90f87fd22a903e613b90a2819b15ec15581d2815b37246bd838119e5028648f892081330264815915522921d1c89340998c6e525c8298897232d01fe00095d680e70fcc000c015000209f4066801f01ae01cc85a91552456332c3fc876500fe09e48ea407f806e53a2039c00104fa090c066801f00e60a148449497215901ce000827d019a035c0399149007215ac1de87f90eca09e403ed4e9226d01ce03980d70482587400080cd00fa09e48e6407d915a01ce000827d0486033400f80d7212e09e402ad127230602448d0856d020d01269189199229618f42b485850482536c37640298b0a216c430885d0ff6207439f92f51ed21152000c243019a007c00090b5216e425c856856b0c7a2444844932b04ee41fc851803d29d50006066807304860394071807d00fe007c06b804904060154000808b012600a40508841077a1fe43b280af01fe0264056928b03120eca056c0e501c6007c024820300aa022c014809301fe03e404c8001001209dc42083bd0fe61d243f7881f01ae0424056915522ae453ca38845308561192056c0d710820ef43fc8765015e1fcc3a48797041e4b0446480ad0be9042691b919b1222453207fd4df1f3102b61c295e88143090c039807f003e01f407180e5019a01241018055011600a4000922d23ee48ac8cb80ef013203e487d92250cb609dc8a4892105ae1bb40b7894510461e5202ac0d7028648b4915919702ea15a42c28055015a1d7c39f85ad04ee248202ac03704ee4522024c0d70092050c91691f7239a48ac085885b255252ec909404982ee0a8c06b80010116024c047808d01223d248ea91831e8e01248e691d70ad616141de85d10c7a3ba43f8891308a617142e485c7000a1cfc0ef842b120e00a42d5805528061ca4095813b1a8a4bf2039c243019a0394071807d00fe007c06b8205014201cc12a8109011600a407f8e9f01223d22084c10902ea050c85a863d216d05d6916863d24550426a778108828721045e04109980e041c85a9097215a24448444107978224840ba407384860394071807d00fe01cc0838713039a52fc24d4107aa66081407f80291a4e53e2039c01f019a08a40508109020e108c102824301ca038c03e807f07ca151c2a98105277a4f544e0870501fe00a469382c9042201cc13b8936821342c491e923f246a138491341078452028421180cd01ae10ac1e68793020a42c491f92350532489a050c229040a090c06680e501c601f403f801f01ae09f4050829f04f2042407f80291a4e02940e18107050e1a8c3328802820f041ca99839d0635041e40181070aa619a424d83e48143039407180d7003e033413e822900fe01f412a8109040a03fc01480a100aa098c20e852d0116090c3078611126a093c2ed83d302861174b04424f91520a1449089370586093c99d8bd084c7039407180d7003e033413e807f00fa0954084820501fe00a405085dd04860a8c2bd861308364d6c108867084ab0814a6f80a31015093e01c860682f73ec48e74175a4564524b0e91cc82df00dc120877882c318f4463410985522942066c0e501c601f403f8877067a0014066821b021205bc0b0824f068e05d4176829f19664c8442387b91f4636a4099825502f62f8a12ac1d92b41093e0b782a30b0205845a685a902ee1c9c46788cb00fe01f407180e5019a04241c5821b000a0cf443b831f00de0a7c09e8b0f27ea4c8430c85470afe0f3c1768fa3108e2d1c3da87b30f6e1a0c3d188670df6095432186b10d6e1ad428a416182de01fc03e80e5000a0cf41a1834102c22bbc0bdc561287105d6071807d019a58e4b58844282c305bc1a1834100fe01f407180e5063e02dc43b82a30b020cf400280cd021205845c085130e5e0e2c43d87e90fc21f7c0ba802906b6125434c86810dfe1a4c5c393f50d721e2c30b8b77255a0fd495883fd11b905d6151858100fe01f407180e5019a042443d87e90fbe1f841ba81dd02c605bc1a18341063e02dc43b833d000a05845c085130e5e0d4c1c58175170e221c09581b705760a3cb5980a313ea2c5c06182ec82eb1f54289838b10ee1ae49809401054e096c0ba817b07ea0ff49ed88dd2d162e520bac877016e0c7c02a831901421a0421f878b0c2e0bb20b0c69525a6050424a82a700aa221c0b08561170e093c577416f80fe01f407180e50212001419e82a30b0221dc05b831f02de2bec0ba8b030d2a4b4c0a08495054e015444381610ac22c1456e824f8d720dd443d93f706bd05d614f816f16161a0c28982a30b021c9c57d807f00fa033419e8877063e4fd42cc84950cf6098a0b7c07f00fa038c07280cd0212086c002833d0546160443b831f02de316c393829f027a285c9fa93210a8e0f3c6288fa318a61a0c49386b10cf631720b7c07f00fa038c0728109000a0a8c2c08877063e0d140f1817502c2158c2b08c9517561ae41ba887b0fc21f541af82a725a63234099816e82eb078c1a280e301ca02dc02a812b02df0a8c2c0872f00fe01f407180e5019a) (q (ReplayFast.packedGroup 6 0xb3416d90d88207137435787e310a24d5a07fc287080254ea077d249292e458205bc18d2bd61c7a03ec07d026e02dc32f80ef0476117c06e80ff1e3902de081813700fa03bc11d80b7028602a431a81611d0a398c72d8585048219020b0c0ef00fa04dc05b801502870aa40e8413784fa040e03e80ef02c2040c7dd900f1d0a04dc13b94b71d6e3d9c3e78f84826f03bc807823b0cbe04dc78e410382c201f4077823b04360e441ca81030cbe09fca6e950f2052004c0cc8143054a1e0c06b80ff1cc639cc73e85f30909050e2b5814321a6525c3fc8f051d7a3c3c3b280930a4d050e7318e731cbe065473e4103a96e050c13b824704ee08ec0df8e6f0206035c07f41bf847609847348e73037e39aa0ccc23b1d1209847d3416180fa03bc0b0932b296e3e940cc41bf86aa0a0a0ccc27703323d9c75b8fbb201e3bac7c28039187106660df81c7033209dc2b582470072090c16784271f7d0b3e11d8391059e3b247c48f6b0312091417186cf13010b3e1aa82831f4e30e4767428384760e441c9824513d9091e11d839107263a8c74d8e971d3e0bf41aa8245186d090e11d83931e9a3d0c7628f4905fa06241228b9882c30054077807d2a02197c1ca839104fe53740b082a904863c747dd8ff3032a3baa121c07d055203bc32f8039047616143e2869d03a3525c77f419583120baa0b0c0390476005415481611f4e403c2c2869d0f89058600a83910f0605847c68f05059e3dba0b0c3910f0600542f9803907224b0478780930b96227408f86d119f5040e01c823b04361c5c0e8839f0c6a0e7207fc247048501f607f827704fa543c077810300720e5403e82a50c6a02dc7d386ab1e9103fe07f94fc82870e4c0a1410381fe0e4c7478ea31d163a6c081814385e60d22081c2771d2e0d5411d839107263a7c17e8c371a520d0c69640ff840e197c1c9834f028603bc07f8e731cde0b6496040ff840e03bc1c8871703a20e4c1ca81030c9609fca6e84230f3e53341948fa701fe0a0c7ca414381de5a8411d4137847e15cc01f820f0f2a1fdc1dc4103872a007c15240f1807e51ca03ec01f262d019e779806680ab007c06b8921050a00e407883d30ff21d94081827900aa090403e41038ad600e400f80d71192058422989130856147c01440f1803e248414282a90002239ca85965d01ca035c8aa810304f204dc214814301e20654b518128828745541ee89208207455449080390206475209bc01f22aa2484142803900020a8c06b88c907a62d446e2814325821fe431c863f011a024414f87651af632d405781e3026d0f76960830122aa0b7c49b43d399960ef42b5915486030c0487243d18e5e259a1e0d32113fd0ece02f8e5100024df214cc531053105261518b08828b05240a292fc873f091c5bd439d920a0a921c5c3eb0b810dde1ae83e886e70774697435d80860184b5a835b8002020203ac0dd005a1d643b28075000e4b7a1abc7f30e92042c197c27721e10c960008084862f14d42bc83f2862b4c849f983ec855702443b641af800a06ba008c01108d5006e00d82aa861b0004b55405b8c22016a16bc0630f590b26407851f0e310b0e000896283670f9c0d942bb8c0a02a20eac82503a90aae00683d085130c9450e40e38916038c014929f0e124b0a143c401050d09461fa93da841300dc034415199ee33d4231844902a1076e31282a3003a5a5a0c6c1d903b6077451c418b8842317461a837f175905ee0c6818b21660624882405b891a00860bd8021003a23cc14f827d00b600042978209189e2e846398bc51eba486c0c790b0841340a4344813f020900860bd801d04fa09e400080d70c121b74371867b123600844a58a5082f728840bd8c5f1af6182413c827d04a2371c2e0834323aa250c8aa90b5245602441bf8209023d094630489d482f735ec20d8be703ba18242f68251053e2a544ea817a84a32abc54a90ab01ba021c828417b9af637144fb8cb482eb372426c8dc081f3126c24c859707c100a600082bb002a00a4024c3dd1f4500a616b829f294200041518b530586005415d847f003e035c037961506820aac3f287a313ca0124103827d04ee0964128842909ae05d485b90af01f215a431e802882eb05ec91691cd02ea488c2b48029821600a405f417b9082050c9c6809102f61fba024c34105561f843d987e903c60e240bb828512420b2401c88c90286012499c808d011e02443f781b70ff604c497a828919510b5e14f94a100020a8cb0a8b5305860d04a85801513ca007c06b806107c25aa42a8828513320b2649089e50c220c3c49b8381070617444a142c380020a8cb1342bb857600041518b532c2a0d04b1342bb80020a8cb0a806f16a6078c1868ddd27e21ddc3f282ab860a4c0c6f4429989ae109441a428d96b228ec2268b5a84c7360c2268d8484ab25ec8b5424f861227aa121c56b088908a61268cd701f71e3c39f80fa840b15bc4af420390360e6207dc56d0c7a03ec27341d3897e17e20e6c6af09b21c8a0e0d3f3002505c626f832e82df4e041cc886281db26545d5402781da009c9958087020f007413f402784f24cac13f841b08f610a402080ed01020184249937f252e4a44083942125ee0a842fc847902de09d40138987093204120b7c5490ab257cc33f410788f610a407682a500820204030945d27c6) (ReplayFast.packedGroup 6 0x2ce2cf88f301662cbc34286a081671cdc15180050b6a16dc068801d036a2454340870f0d2a1c440758271016617acb4584e307ea2db49ed8b6482bb0a8c51e818103ce23cc69787e10f662bfc00e87370ca2245c967861516c221fc31d821b165e06d448a831b05ca084400a963482a7138ca2740eb8b3e23cc35340b3a89e0412040cc0101022fe40598ba101d60a8c52b8ae7094a01c40f093f10eee1f946978bda81d702045fc8c0101d6129457340eb97fe02cc600808117f21a0c5d089cb1096220c3f58bdb01660c1457340b395ce0c0c600408197ce30040eb8a5701022ff45ed8ae7068a129cb42844d0fca11245ff887d17ee03ac5e380b30b3e054a075c3cd25ee072c075415383ae295c0408bfd17b63004573844917ee0f34b4287e50eee057403783f081d71a54964408183ae30044868bdb107a1cac573834507461f943f487cd0fbe080c39b8533289e06e40dd84d701023e8c0a989af178e115caa682a70b622fec1f4958d0b6e073c4d98bce8103095c0ac94cd07aa075c52b8bf701762f6c6008ae7068a1cac14280e1040620f41d187e50f9a1f841c4890b121e2e8400a808106ba28640158331178e4a84098946f2a9a08840508301055203ac1db808f27650cc6150820c84af075c5ed8c0115ce0d143958285040614cc0dd883d07461f943d18ba107e6167c12c8257040e086c0098351069e0b2c34a891504222582142c1d715ce295c0388ba08407075c0ac820283af0a8c5ff8ae703ae1c044dc828513a5075e5d082a3277a30045738bfd094e075c5ff963117b50a162978c03050a2f6a197d5d706350a165f38ba103c630041a2961b0fca21f43f083890e4218d44e5968d17f205645fb86170896295c9ee84e317f61abc142868502be2f1a181c34717410bf66e0865d17cd0bae6168c6d07023132171c13f205105c6434817115aa136c56c42db85d20d4204cd02901310b3e1a8841a82ef586450a84a3094e36a20a2c17702890b360bb8a58858f05dc79f42bd82ee527a159c1770e9d0ab60bb8780836f05dc0db42a982ee1d2a14dc1770eb50a460bb884e850b05dc3c5423984720ffc02e42838aee04a41ac40cd819a27bcb17426180621ea2056c5b10dfe1bf4056425596be0d046c442478e5653c41b940cd800a0332122c16306bd090e31287f48483090414240a19242028412a423d848608f412591c68483090411e824b2141090e8c08245226909068488245210d08ee9038241231d080e52b8bf708962ffa03ec07d0405033603e80cc840b01f4148411b80fa046a04ec07d0139065e03e8196820301f408041cf80fa073a0f7c07d0bc1072603e87b080a701f4029402f80fa00ba0e0c07d058d05a603e82b2825301f40e440f380fa05a206fc07d01bd01e603e807881a704a49ce800111cd033e03e87330d7e05a2056d45b08ce594a04fd323001a0702032c07d00ca09d2036c07d0c120a8c00e85fd0c16001413c86470c9a09f411d80cf0342527405681c90a1e034c036819d2d7a110c1ed83d725260af4261843706d20ba4009406da93a26b40f7804701e6027c2cb806c81a701f41518005019e191c32681c90a1e5274304801d0c1616cc2cc8443013e07bc0ce40ad819e527411d827d0c8e0a8432586090546007430580ad08860812056d3210159033e11d827d0c8e0a8432586090546007430580cf040a110c99081250159033e151801d0c1600140d1819d01a6033c34740ad98be02b4b1a423b85460582102c1a3033907e614d8c4c81a31c1c068419d833a27920ebc1e503b22ff20e8c3452b9d071e27d81a08367229458f419982661cc42518a5e832b1894a2e8938831b21b46394143a216000e0a19117031a445484094ab0fe61d2408590f104ee050c88b818d222a4204a5587f30e92042c87887f90f2e18f40ca90230006017c86e93a10bea0b2c14786cf13124c520c6c143222e0654811800307520a0402f8f8321e2420404ac56f0661000e0ca90230286445c2b783a721ce02540c681b3210209dc886803921e2015c2e683bd28e61fbc3fc87fb06061d945bc844b0005063688a90810286445c04a8357295502568738199221a162402b90dd007e07e40a191170ade0e9c0c68ed31dae332c3f787f30ff61d241e58b7908563ff42188433221e444c0e388ab090e12242fc911121e2173496888fd0f12025431a863f0d5a4bf443881d708ea14b20e3d0dd033244348738ccb0fde1fec88988ab2222050c0dfc4750851066686e90e70286445c0cc9115034f18f44884199832a408c0c6845a832b065486e8143222e15bc840886f0ff21d9499b832e832b0654103806f055a525a0cac20700de525c4ab8591262216cc2bb83eb0b7d06360a1911701ae0a8c885856f031a43740ca90230332443443a92ef222a059c4ab4199832a408c14f818d21ba442c06b93211206439a0cac18d21ba442c00f8015222a1c3487c418d832a063488a4195803e408c8408143222e442c2b780d705c209dc04890f0831b442c06b8143222e09dc87890810c7a00e410241438286445413e90dd031a408c66b87950fee434c885418da216050c88a827d21ba15b4840827921e202445e080d702c300740434143a102442c3258575015209e413e90f921e243740488573034e408c00f801d11762834873413785b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2da413881b316c2056412385a915fd091e5a18b6b16c61a0c1234271a7aa02040608b6d16860e0c96393dd0206138c5b241b3885602ac4bc41858d5e0a42075d3d5010103065a180ab16d22bfc5b588f30b5219ec1a8968b08362d9c4bb8081088e58c41238b610d0a03ac59740ab91e62d440558b6704e20a8c51e844916c21894060801d06e103060558b6716864c0c39881851eba1f9443e8b5116d60304a318b62830b02ac5b38b5104e20a8c08294471351030646c84d70182337c2338691290e061433e81b284e302ac5b382a3147a2d44138844916c10616060818528bd09c65a182a3147a2dac479859f2bf22dac5b38aff0b3e2d0c08280eb2d0e0d3c597935f1622004c03783c481572d0c0558b5084c325041b842578c7a4162122c19d2d7625fa110c187289d087601082df2441086616e82d90285000e16e82d90005080e13f8107270d07962da896a83af09a413f41b584e20daa0d8c649050500d648e89d1211a00d486f41ad9bba001a0c2c5c31e81060e39296eb0f0d059e9909647088505865968856821b4f7c04340f1a156007c47590b901e2422c0838a0d2d4e4262078d3ad01e20bdc0a140f1a17242ac85f84a929de429a058c1432bd20b741689140810b0d6c042409580864dc402f832480f7081c18f895d00f6081c4ae831f12b6059c103831f12b6192432786350492419c4ae905d0b22001414185c501e101ee4ad864b25e101360869399199500b60c1828f1041001e0269151000e4154858803700f609e490d923f005a48f40b081850c7a0254058808482c300b490d804d22a2001c82a80b11a6e230c4b740b1809a454400390550082251416f802080f742c48e98091009a454401b800720aa00b491e856d00f606d490d80b1010a017c4618fbd0f2a1fdca5592268163001c82a8041244e00840c4811e812b01348a8802d247a15b4003905500c2017c25688c31ffd01ee0269151005a48f42b691d3216200dc91f85cd1dd2489a026c00720aa1cf4021802d247a09f413b923f216208648e9921b0ad218f404892d110b6218495487632976149c1e1402da44e00b403d8635216248fc2b7921b012a09dc8a8938d128a1ff43f991f90e9201342fa4095a16200e491f86ab23a501ee00390550e7a59cc00f82a528ba0a04016923f2162261c04a91d3012e01ea016c00702c24152003c06f216200b40588007003902c601680b1247a192c39e88bb03624672016d23f035a4544858802d016248f4037922703ae180499c89450ff20b2c3b2805700ea51f48e98181021e3e0c36d802083af06b44b741b1a16206b48a8845f244d06b60d690b1005a09dc8e9921b0362489a058c1d7247e02c48a8803119ae1e543fb9339244d02c691381d7247e15a401990d30fe609dc85891d30162486a0ebd0b104fa09e48a891d300ae489a0e9c02d0ad20df20dac1850039001e91380070ae615bc8a881ad84fa48fa003d0550e7a0a8c06b82e1000e024473b91d3035a06d445d82770d1106d613b8600835b0004858829f07d6415499092270c0209dc13e91d3055648fa0c2d23d030a454491e81ad04fa15a491f41ad80024154858802d247a035c1f8829f04fa4c8491f85df23390616000905501ae15b443a8897245e5ac48ce417b94160cb201dc03d007640ba0b1c67d27fa0d62056c4e3015903ce9a080f282272b4426841098dfa14c207dc0fb0dd902ce39a86e90a5502ae0598b6a812f09b4152404b88460202011c7f71995008687d802322120084810827904fa43bc83f805721b5008e01186350c7a15bc883804b204221bc3fc87650f2e058c86d826102ce4392025c11321b6008c31e91070bda18d466592c10fde1fec0b390e5009643bc2bb967321fa3ff45bc90ff085617a403dc0a3133217e2025d0db19961fcc3a482cb004618f4883863511fa1b3c9c84023a0fe00e40259021004643bc0eb8057812206b2011c04b2042037401191070212436c4818ccb21ca1fe487c85910eca1ff429c90f50dae43fa025c021221215bc01191070072012c872938d28e61fbc29e85cb0b9a1fec87f90ef11d60f9c88190fd00ae0f24455842b03a64402026c2cb0aee1b3c75c404b8042442402f83a91f060a0404a90ee804700e4a5587f30e92012c0109109021605ec877947326a217d42e290ff0d9e028c13b828f29424fd413a80231311012e01c8ecd2042012c12681d6809715ac06e891329561fc439f87f90eb2164cb4d807b000e012c02684a7012e07940558185059905ee87d90e5034e436c089d07f021300e40da4021821243ec83f827921de024413e90db006e0584883856d21f2008408f83d3258205ec3f78379083a4aa49a490fe804343ec010827d21b6044c87c4161803e05820ebd0db036b09f413b910921f241fc87781b18ade06c20b1c27720fe4cdc877415d843a21fc37b83068257001433a867d06f501e636f86e500f103ae41d9657111d02ce05980d183460202059c2a11622057415182a1162228f40f388f31a5e1f843d987e90fbe1f9443e872b01a202cc59b8163030208442cf82a3147a079c4798d2f0fc21f543d987e510fa2bfc395838901720aa409580eb043a2cbc0da86810de20c741538244836b167c1518a3d03ce065669787e510fa102a075c87f0dee1a82068cb1104364c840ca884716c1) (ReplayFast.packedGroup 6 0x5ac92841678c16027439b8231064e182400a852b25624e7c13e8279030e06e43e58167031626041748368831742fc45c906082cf08c40c5847b2c6a548c0a140f192620d3a04ec327003a0cec62f832712fe192c04e8327010d0276193897f0c12076c03682a10c9a09f413c85fd033a0aec00281f301e210fc03185b30612168c04e86cb09860a4c0b3866c81e358d4108954901e10606b0a89df07060c3a0b3c02f1b85052632781b0824309a406a40f5844250d2053c0a7064503c6285899a80c708cc031816681d74c8495093e70cde4b2a066cae30f4e2b7205ec01f092602f400f88eb01ea081c1f382a528ba01bc2cf88f3131609643d287e70c6603ac56380cd1bf503ae1e880ea819b112c0f38d2f1c2d02f606680bd00be3e0c13f40bd81ea03c405e80ea81e323ac1f3801f054a51741cc8416817b060400a88eb003e0a941f380cd024223cc0789215242e488405e91948243075c10840cd803e007406640f5803e25fc43883e728ba0a92060cc590292030464f80f50242239421c801d2afe04745d48c930337090c445414982420522060c0c11611052607a89d68183030433d81f68183048464b80d9094e0302090c12109ae51440cd81491915066e64f812109ae02b464993e309ba2ea20a4cb0918ea160406c8c59193e12943418c6927ca2ea40038383002a07fc2cf83f2824331d409093e51751048627b8121029231a418b88a2829313dc00a85812439048662c81812c5a0e0c27e8c9e81eb316409093dd03362ea464b814904e2327c1c180f484e3325c2c08149018319ec060412189ae09c464b81490b020482138c4f718e9066e63a80050a0a066c1618c68833707b40e280c5018e1a3c0cd41498292129c06c426183c622d46974253803a094600082a31299091e151880080a74ef437f8ad12c6e575c029849c847b1f0c1258249203907361998156836f1294060c351000d006e00e80c12882006a060c01d1aa2113400e957f0c6a030421c8c57174e047464881912882326a0c8d2c710664f6a08ec4eb2ddd030600e84ce80370074abf8a4d14ca29dc34b80c107ea047427b92d9278e28bc0dc86fd01b2006c3f287e910521f7c9ed8a6f015a1344acd8a6c823b0fd45328a4d03ba18d421c840114de29945268a770d2e4f6c52d883881830074211407f89ae0a8c08e8ba9029231641c48503193e4b1c1c187e926ee128c2758c691916324c060807e823b111c281872d15da035c26b84eb032201fc11e81cd023a2e7456e81b71749073662e8b0d191e06de25980d8823b032c0008ad109d62bb426b81cd070626040c580050d7a31543ab811d0a5217dc0db883e839b13ac26b82470d7a315429481cd107e17b40dbc831036d091e26b8bcb26ed08f66428ba318f6314458084a3076101fe03f800107e60c34ace882d190a2e8c4998c7d047a17dc3f4824388461f7c128419198da2e7c6328985189a0594a22941d27721fa43be87df03220cac9ed423d990a16e45d1420590ee0d3c00341d9873220320e9d195243e41440e9922083a31b242d041b58ae24b4208ec547023906ce36481b4804b15e49c0401b83c60742008c0250021006600c801a82df0e1c0b741af8ad63ba20c9c4090b8105d611e88c882d315dc102411b823652a20adc0051135048eadb8de8823b154c1e7411984a6260207fd15910aa4592073d2571561033e33d802f09ae033c200828701fe33bc384862d08ce134ca638ad0819f0a8c26b851f00520c3c26f89df024a2492017c0cf09ae039c08c802f17ce35ec5a886bf0a46148433d8cf3056a056c087850d00de36fc089c46702250466017898317cd00be06789c50a3e067406580e709ae05cc08e840f005e5aec384846f023100be26b851f033a039c06780cb023a2714017411d8f3e1c249f4402f83da05cc017819d081e1a3c23e411983da05a432940cf81ce147c0ce84d712fe046435f86251a4610340028517019e182413041198a3e06744bf800501ce148c292852109ae372426f8081023236fc08e831f1af60e8c3f28777063e02ac9d593f0823b06744bf800502320684312811d024619e443596bd02ea0f6c207868e82eb531c9f38012823318942338f410e0e1bf423683d70232170a073c1751b82147c29084db0102039c4bf819d0e66045c30492ce81cf067406581ed0826001c00a80e681b306bc06c8c9903665a2c0c941b381b24f5464c41af98ee06bc06cc1d90a3e090c4428ca1175631dc62d819301b206cc64a4243a7a631da0ecc1d918d631dc00e957e83b30a8c64e844718d6320c0008652835f4fac64c40d9854629d427c838326ee112406c8c6b190622bc0d78c8c836732641518a75036632841c19377089231ac6418625080210f41e68bca83670a8c53a84f10d7e090c2248c82832731ac0d98c9d1942064c5d541b79aa24f6a0c9cc5b258e1fa43be8b0b070607740db8a75089631dc64181590d66323464a813309ba064c1d741b7a7be31da0d9cc9d1942316c5d58383193222142268a7526ee50d45e58447061a320a060c8450df21f7c3be81d92c4205949ed8147085e06da055c1b316ce0304123945f16862db4040838326ee02ac5b4844d147a1e445a8830d0209091e0d98b6701561e440d980ab13e607b406580e700022d420d9c8f316d64f540408b510156)) (q (ReplayFast.packedGroup 6 0x430c211933723be09dc147916512b627a4b51956083170ecc49b417fa92e459209cc06d2afe017c19e88e300be062c15082a3137605bc0138007027208340bf88da83174eb41bb417fab8e02c202fc17f0546017c5c9806d07660a8424982f927ea528413f8551056e09d20bfc125001a05fc0c289ad06350616036891682ff00340368917040a05bc03681a12afe11d4112810482df238c006816e82e30844507416f87d21cdc03686510c46245c0b7806107ca14cca2781bb08ea126a0b7c73700da4b3c1f38533037a4bda07ad43501e903f615087af270503b6036827e819b033447f80ec815316cca99406d84a6027403680a901eb273c003406d8c9a191c04e80050bfa182c302806d033a110c0e581d501f901b612985fd0c0a027407582a30c16192c13e8087205203d4003820503160cf422e806c803b00744bf4169908e4c641d04137951e2a2426c8a86816302c409b802105be0b5489f415f94aa2a7455e81911569018ea2e806281fb273c0d6400b95262aec53f8a9900162af2022c0452aba03f40cb415baa6603e6179827e809335ec0248dc3111e053a024cd7b0156078c1518dc5277e1f9443e80491b7e35ec1518dc50e5e02ac6e38a9513aa5a32024c7931af6012406381cb152a4f7429780f91b92115c9ea84e305f901261518dc50f2636f430b8d7b0156078c9df87eb0e5e0e2449d801502b636fc6e393dd0a5e01246e48d3909c61a140c28dc082b724ec0378d7b0156270c6e3414f805e4dda049d0b52456416442082e10126024491b85f923a905263e890b882530a8c5ac8d83196e37a46e7956d060904061608e410f09030e65a8dbd1af636fc6e48dc1018622ba036c06d0c12260206fc52b0a5a1bfcad640bd801a48aa012c23d128d003600280df004a00342bb88eb017a094c2c5839902d210a2079c2532afd00960068025017a15dc29a85c0804b00949a38577001a17042c585bb04a6045c2c6827f132e1ce40804025804a003401d857702de21da012c03b000e03cc094957f004903ce002800d0aee007c9ef95d70e7214d400685770cd6565c0e78ddc804b04a4006803b0aee10a426b847b01e6052417c8277004a20441524149801a4e42094c00d003a1702079c03b01e613dc90e8293022f094c26740f38076001c00687390dc2487427580f32621037e06f800d0715003e00b800f0109037e006858f262102de23d8020801b193c15180050c9204a407381e50c9616d401d8657001a4f1c21184070bd226ec249814f036655fc0f9817f0382010c083400d81ce00ec32b83e7054601bc002864f0c9204a40f2864b0aee167c08b841901560a840e887af11e6001c00681a3289e056c05b804b042226f418585d9073611ec1c48155028e0082006c0070546124c0378005020a0b240a4868101be125c354849d28c219fc23a800d008606ec165893505320b120add44f08ea26ba08bc8f3022d053ea778202822f039c01d82a10f5e193c15180050c9204a40f281ef0d02195c1f3849300de167c0038117016e052429981bd0886054c20a4149820a0abc5e29533032a384c6a083c5197d045e01d80070546001432786490252039c0f285e50cae124c2bb81a3022e041433f81251e82071420a4139820a001a073c03b0aee064a03ec4eb01cd0136003921923ea484c90a804d228d00ee09581f7027201f400a83eb06a20b2c29981b90b6a0a8c01d800503b605242d993fd0cf625a44c0883704be24f209cc12b000a15dc09c82a3003e0b6c1a795d703b104e62cf8577063e02740ed81f700760d44174814f0b6a00140a4815f02b6171431a82cb0366005409c926322c2418401880688273135c33d823702722f420adc2cb03ce107c20384030906056c314896902e212d4afc87c717a1057e0ed803b029e07dc2da800502920d4417482cb046225a209cc6a515ee04e20a7c35105ea0ba40028577270216ec2c5858d002a0d3c15281d903960a74135804711f504ae1798350807700ec03ec39902bd00ee1a882e9007607dc2da80050366052201dc351025607dc002809d0aee00ec9c0834f062219d40f2807d084500ee0af803b06a204ac0ed85510cf6053c37093eb2621053e00a835105ea0bcc1658143029e258201dc35102be005417a82f30596076c04e867b0db2050c459803b0b8a0e6431a895300d245620afc35103ee00142bb80150cea079429a412b83ee07fc2c783e7015600140ed815f04ba0884082931113820d44151873702560b2c17989bd050601c44b0823183660842110c15f04ba0d3c2bb81ff0b1e21942dd415f83fe163c002857706c219ecb4581050b7602744b6815f069907fe0fb801507d507de2bb938303ee170439b952d0a8107de2e081f706a20ba4179809d054209fc4f48423033907de2bb85bf0b1e154c9c1800513b2072c2a041db86a215dc17a81db270626b42a041db83ee0bd40d081ff069e068c15184d7293a0ba4179809d0b3e09fc15089eb0eba5af408281da83ff15dc05e853483ef0bd46a541c587ce527497b4109838a06f408484d083b70bbc0a681db0fd9079ea1b80de83b757e44d341b186a2061e19e81ac82d70a8c1d54167832212e4258941c8153182c1298220813b02a4325860902ce182c04e87370c6a08c400a82a10a564e7c13e9321030e05e4830916124c2) (q (ReplayFast.packedGroup 6 0x1b41298974804b005c04e902904a609e403682a501aa25d200bc0012bae2b4408d82a305960a7c0218025013a09fc01996b10092151c2a482d7046a4c5449d8309002e09d41b68709088601641f582448093000414f82132d62027418f800513fa0fac13f82a30bc65ac445d804900aa0914108817900f250ba02ac21f0846173c214818101463432024c0010546000c4b0940f029256fc31e8229085201248ac4033804a0154032809d04fe000414f95d715a2046c15182cb069e271ca6e807700ea030406c8033188a084403f84248067027400080d7006618f42d2906722ce225c8d8407780020a7c13f94dd0546035c2dd83990ace09d4211808b042228149608bc1211501d60008ad12bae0d3c4e3809d023658d4211821080cb0004aeb93bd069e1bfc8224055804a027413f804300020a7caeb80050a8e154402a807503e203c403240758002575c568811b00ea00043e59635054601cc33d818101965b9c4e482270706209a03ac09d04fe000414f95d7054601d4039962680eb15442a380050ce603c4a6e405580760096006805500ea00941518001205203042a38551000a575c1ef8ad1023601cc596928b0cf62612012c07504fe01542a8854700020a7caeb8ad10546035cb58859500ee07c401283ef0759009600095d715a20a7c02a85470aa201d413f807703e21654b5896bb0b32046c4ad83f1054600940c0407780ca22340e440258002009412d829f2bae14bc4e782a32c2a277c09495d9031e3d7203ac05500020a7caeb8ad10236094413c807704365ac42ca96bb00f6256c02d96bb00020a8c06b8075052607c41b482b7039101ee128829f0546030462f8c4d173e308c63086110a960774397816880ef094402a85510a8e0004aeb8ad1023600141ef902918be1844596898510ad01d61d6818112b501560218001053e575c568811b01ae001402a825104f217542fb938700ea317c149895a80eb4e1c1b482b7046a21dc04c405580860004568800502c6015202bc00d20510156000829f04fe5374aeb8ad102360b2c21188f302e1010e0008ad10eae15642a9829f2bae010c04e827f04ea005c98a86668087000456887570aa60a7caeb811b054604f411a804304fe094402d962f205226040b0404380020a7c09e8ad10eae575c08d82cb04f2537421182110652283a014c1d32155007e00b899880030054000801f0546010c014829f00aa015c106813f021a23c44ea91a080af00a402a8007053e4f549ee852f00020d94271810d0185015600089ce8087005414f83c100f6015c03a80430002317c54a805480af005414f807700ae0834331807b000259741e080cb012a27642be8082812b005414f820d06ba020e0008c5f0652015202bc001298e015a03bc66300f60004b2e800f053e0f040658015003e151c2a8859d13b219cc7f3835d27ba01da03dc0012cba239c14f83c10196007c03d8663037e183c2fb84d50b3a4a7c239407b853e0f0400a8075008601ec1068083000221dc10280552869020e000810c80f7010c14f83c10002043400a80778002007c6ee88b701e9015e00080e500ad01d600080e5010a0184b668057ad76273c38092b10359014602880390436000c8168057054619dc824828f0b66417c1f68d7b0d1a51cc5578cb500f6171c5aa405784fe3714b5983ec80a3000c2b490d303f61fbc3fc87f30ff61e5c3a48cd722725acc8ad9529085617e40284031800600c486981fb0fde1fe43fd879719ae44e4b59828f22b652bca94847f08560124151842307da22f410f89e900ee0c24102404989ae0122028d2d722b9012601c800321a61fe43cb8cd722b6160c07f87ef0ff654a421594af0d0611fc02881fb22723c0c3b2856907da22f410f81af25be0454218843328fa1c2c09189130b92023c0a2877a80631d144b0400380924594018924d292e4b040198003243d00ce00a80308007062c001403180924594832924d0062477c02b90c280630124926817f2c6a00c4019804f851e0a92018c04922ca4194018863500da499c2b8924d10de05fc3f787f90fe21fcc03d96350ff61d943cb88190e925464a3985f525a214f48ef96b32186494c06e8075015e52b40fa84548093012413e9266809349342b790c3009218d49c687f30e924b440ca4049a49a0124861856f0bda00cc0278083012a494c8d7938d0fde1fec5bc842b1452133c558404f86ee012692681950ade419443787f90eca0682019c04f006641940008015009100ce0278033013a0944024ca95243d00ce926803300de013c06b926726721fe43b2819322ca23d48d7817f12b65a8c0d996b3051e0fb41a4824f0091064e92690c300664ce43fc8765032d013e92680d7032646bc0de90650066240c8b2804f24ce4ce43fc8765033906f60008015139e487a027d1af009e00cc03780d7013a487c4ac890083274934861819324ce09e48ef81bd20ca015c13e9164837b027490f827d076606f48b24193a49a064c83283b3012a00548b2921f037b000c9604193a49a15bc43787f90eca01bc0c996b30367477c0d0d3372185064e926906500664ce43f888190ff21d943f787fb01ae494c028899f05fe06840c9842b08a20f1c251926083434194b1a819da186065e99b819584ee477a0c9c0d720ca4934028899f00664ce43fc87650bda) (ReplayFast.packedGroup 6 0x4f34086400b80b6094c2bd867f0cc2037c059804d04f20dac036802f0e761134005404d80da094c2bd867f0cc626244fc80df09ee4f942968b1903765674ad986db07c6013206fc06d13f202cc04e92d302ea13dc06f404d84a602cc04e827d04f208e4026417584a602740c340b382ea1994059945482eb00742bd86111d7104f6116810a806700cc012401d80da007208cc263018d018e950806282034cf4009409fa75a027a077c243112100ae1c780b905350066036800d0542072c31286510e3a1334b528371003218d40e483e9027202141ae85b3005603bc0bb813d02022f2c42980a1048205d405c86ab0d8e171c14587b30fc2068496380cc81df01b449f89170c4a0dc4003966b023203ba0e5c00d045d046643b833d2b6a04620e4c6250032004c1508314838b2d7c636807101890006000826e809f00040274137800204da0afc00102bd002e000800a803b000400e41c180020a320dfc0010bcd006e000801a800b001421d40978002025a0c6c0010319041e0008106837b000424f414d800205320d9c00510bd069e00288fa834300040fe419f8002169a0cec00104bd06660008554832f00043064195800214420c9c00111dd063e000882e831700143e94183800227c20bdc00102f50606002875282ff00143614173800210b20b8c0010de505a600082ee82cf00049d5416380024de20b0c00106cd053e000898a829300044664145800226a209fc00113ad04f600086f4827700145d74129800a17da091c0050ac1046e00095e4822b00048604113800228d2087c00115610436002813a8217000415241098002291a07fc001151d03de0008a7c81eb000453d40f180022a12075c001151103960008a3281c7000453440d7800228da067c00114f1032e0008a3e8193000452540c780022a72062c0011579030e0008a66817f000451d40b580022aa2057c001157d028e0008ac481330004564409580022a2a049c0011461022e0008a8081130004527408780022912041c001148101fe0008a4880fb0004548407b8002294a03cc001145901de0008a3880e70004551406780022a9a032c001155501760008a9e80b30004556405180022a1a022c0011485005e552800180020d44000809d01f209dc00b400180020034039400180b2011414f8051035a0a8c2e0805100020b8c07a4059808a005c4624045939e000413b827d15a20a8c028802f035a1704945804508364d6c33d8620808b000413b8ad12bae01640f68a030236067c022823880b3000413b800515a20a8c0c0829300ba032cb7393fd057e085c1ac405180a2019c0328001054624ec56880c504fa09dc2e089cf005e4a2c03b93af00b222fc1b7829280ef000415180d713aa024a033c0012c6d0196028800105460c5a028c1f100a214b202bc2ed12110146028800103e20a7c56880672d620fc400b84f70a5e138c27d877e80a726c424d405180a621dc9de86ff00a1014e02b93df03e214b4000893b2c6e13ec04084e3018a031caeb80c90a5e07c400393bd0dfe0194416849b00a611dc03ac047000a1042032c0010112030a02bc00100ae4f7c1f98c5e80af000402b405180020cba01fc001010d00c6006803f20ce000c82e8031205a406401c93390fe61d240858277209100fe018827d205900c6006820720ba00c403a90668063417401f800326721fe43cb81a7207618f42f6856d040e525c032895b20320144018842880eb02744ad949680cb092c107405580da003448b4049866a0ce406c4043867e001a017c043009225fc0178055276900be01780651b8900be6f88075009237a40178de309b236140f5941d1b8a17b4abf40759b0a01541c095f319f101960248de9005e378c6f884d91b0a07ac02a8bf104f60644a0e83f50f81010e6c28b5b005e378c03280431be20124b368bf11bd21cc433d8cf9118a043c1bf89dd2b4d01960008049000a122c03a4055809201546f8806500022d6c6c280430a0a01d60f688f680cb01244bf80491bd22ae40f480551be2135c0178de30a0a361413d818280ab140c6e2404980ca36149ea8054805f00bc0248065ad1637c2024c0491b0a01560218b5a80934f54017c02f009237a2017cab91b0a01546f8852f005d015655c8b5b008605cc277948c805f37a400282471b0a01544e780bf005e033c0718cf906fe2fc202acd85048e37a40029377029e033c0718cf917e22d6c35f84ed000206640898dda8093035c03e8e4e8087078c39286cf04f60e843f4884517e2010c02486cf140202b46ed82671bdd01260f187250d9e09ec1d087e90fbe2fc402a80491bc64f6c0b383f50bda577c6e2404980aa078c39286cf04f60e846e280491ba2019455c80dd1bde1b3c13d89c3015a376a032c4e5095e147c3f087b30fd220543f2882901ae000449d80c908aa02d40848cb91bde205c22b861f2ae6211c3fd92ab091e531497a843480ab078c39286cf04f60e843f4884517e2010e0218de8809301240f187250d9e09ec1d087e90efa2fc450086b31bd2137c43c84eb27923582024c42b03c61c94367827b07421fa43ef8bf1009237a422786b3102e378c95593db2a56059a024c1e30e4a1b3c13d83a10fd221145f8804381ee37ba019c017006601b41524033802e0a5414b825318be094c04e860f0c0600cc07584428067)))) (q (q (ReplayFast.packedGroup 6 0x3ee136862a818b03145af40d58502029a062c0fb018a00bc6c488c10fc21f543f287a3021631b40e2844b1baa37cc1a78dd70dde377c10d8cdf014e048406a89cd1bce358c12d82a706c5042e01f81c5004503ee12a8c6c801f003c07d4109801e0462082c00f0279016e007805a8003003c000404f801e013a017c00f005d040e00781c08183003c0604097801e025a080c00f262103f6007892e81db003c0fc40e1801e066206ec00f032903460078192819f003c0c740bb801e05ea05cc00f07f102de007814e816b003c2af40b3801e0522057c00f0b0102a6007813e814f003c08540a3801e1ce204fc00f021102660078bbe812b003c6694091801e328a03ac00f016901b6007809480d7003c5f04069801e2c92031c00f1a2d017e0078db680af003c68f4055801e36c2025c00f1b55011e0078d248073003c5a54037801e369a014c00f1a0d007e0078db88033003c68d40138a5a288c29540118306003e036804b2882012c9f5804b00da004400c800d00ae0fcc1f4806f002a003c1ae89990b8a15242ac8039059619fa008c01f00220a84009816a803f273c008805f035a050434a849d01520046008834e8027012c03682350466018c2a8801e8023004c1798011056e012c0368a1108450046014831f00be012c03680111f4610a42119441132e14141fa876b02be01c406e88a08023004c0678011002a0bcc025806d0846101417a804700aa069a008c013002a0bcc02583110c5e4f9c0358405002205fc02382008053004c00a82f300520bec165806d0c6a027c80d903120ee01a401b871b056e1874826406980da18d404f901b206241dc82793a1006e01a438d878d0a8641343de82b106a61872014c013002a0bcc02f804b00da51b46ee86950022108c01488d10c4a10141ec818b02fe011a014c2e9002700a42d9803f06a2004a014c02900be3e8c0d84029869601d401f8091001a0d2c02f804b0052018c31383bb0356256c0df8381037900a6006834b00be012c0369029077618940d5832105d600a2048c00d0696017c0a88063007e40a46164075807e0a84080405fa7d6012e025809105e6017c0368099111e0414150867d002a0d3c34a8fa30eba16cc09d82e702b609cc03a40998146026439b939f007e003404884f502f200c2051c099001a012c29981a3002a06ec0c283f10b661efc05c4099801a01bc1f9816681230d44025405f80be0244068405f81220204055800d00960c7c02f802d0132059c0c680191eba045426b807101664fa40cb84f506a10266025835100be012c00a82cb05e6027a048c04b01220d44165802d0256005405180ab063e017c04f82a10132096c08340998856029c04c80af26320dca053c07101b230941b993191009028e0b3803f0096017c09583510596027a048c2a10096005409583510596024204fc06d0c6a41dc80d906f2062172c104409180be01b4048816720ee406c83784c720610246006801907e22594637404b813e006402f806d005a0e24048806f02de04e40258aed001a02ac47980b7108205a43958d2f01da37e405189e701760554070812f025a029a076c145000d024632b809e80bf024402f8019013f00fc4e78167004502461a8806d05e609fc30e953502fa0d3a01cc06d0c6a02f401c9473129d017e2fc80ed0256017c20a800f00be0a844c9801280bf017c048809f002616cc1f789ce813f17e4aa4809f0422106c0b68288813f027c90940918bf25524048409f80da18d4495409182de17e40a6813900da18d4048405f8bf201b415095490c6a027c07e805f02de0534048c2111256024207ec57901fa004a067c8d311ad015e0b088dd0892015a041c0ad010502be0679573015d03ee7a8810a807300e449140bd801a02de0118091007e094c05e80b704fd02f69158253245a452405080fb215902deb5983e8812309f491690ad016e024431e80bc816f15a405e409184ee484c8e685cd01224b4442d886125521d8c13294bb0a4e0d4c8fb86c50041008e829802320b609f4011905b009a4b0481540238046003412b4023a02e414c081902b0062008c28c905725820b7c05b4023a0a6008c4304103a0a600e413b86ab208d017612691b8805b02ac0168d8d00ba313c081810d1b2a375c0d18d92821b23cc040805d021a362c05d802d1b1a04cc0f081030896364c1508caf071e043c3ba82a902ca054c6c7410f805a363402e8c4f00e20784a6c8d94821b01740168d8d189e35ec00c8d931bae365205cc211006100b66bd802d02064b2c0ac8d8b00ba112c6c98475289d00b60558c4f065201746998131020602b40f08d8f017232bc02e802d1b16112c1508d9281730e3405c93d50102059415682b30f6e1f340ae41039af601746c8874d0032065207bc10d01ee040c2258cec821b040c676815701ee11346758ce719c60564674810d1635040e08787370205043e6758ce301ee11242268ce7003233b2086cdd71855040e9e38ce481bf0d1413040b380da24fa026c2cb001500961c18102803b002c06f801d04f209f412986030c1e00fc0c080b3004a04a4234959d009a564a012c253007e09f4005800d004a007405980df04f201b42cd9691009a043a06fc00b04fa094c01f809d11c2377434480328167049c023405b94e6044c22681cc806709f4019404d8386) (ReplayFast.packedGroup 6 0x29c009820706920c24b1a82df0042004c103801680330ba4005c0a7040e006400d800b0043075c3c1401f803e08fc02e401f8026254200bc017049a082a00ec00d0031006e00980090432008416f8207096d0066002800fad46004c103800e8027001400c82cb2582081c00983b30032003417a80a08027006c103803500320b2c01f8253001a0074050851b21d2004c174823b001a081c86593a10f2a1dc497d401d807e081c027810680375a8c00cc00900de006c16c80188037081c00d83b3002a003449b401b801201bc0a182dd003300540204013844649da002c0050186001408680e2800b001400e84fb003a4f8c002c01318be004c05b800101b20074002815918e2029cb4780de8027004c0868b9e8027030400c801300360312009c01d09ee0004060810d08963184359801318c9007606080a9003a006c633401d81821134060801b0185006633d800501b20d4400e84a700310076002800900020cdc1a880412d160b3c00e86cf174e0dfc0138856800b0304002801f2d162c340008afd04a602ac9f28add004a066c582402581820014359844b1601007e2268b06802706441fa80128033010c0044017a1c643b411f9026802316a40b1400f93c60e92003c9cf000201240048125063e104c43b89ad038e028c05380070a9e03ec33e8702800f029c09289ad04a60a541478105002e0c4c0088007001d005e115958f06320ae4255821511d2048c052821703de2352007c03d07e5000600080e1002e015402f80dd005201ac00c800100aa007408e804b09b6003ca20801e8033005c000805f00aa037403a81e901c2009400e8019001200ac01c84a700e201441a79657023a19ec01b80b501d100ae00b80ae8053000400b805501ba03cc0124017804a00a422680650056037400080e1003a0474079801700f6136c007944100b100ae01580190052113403285a901ba0004070802500120014943867b02e6201c34086830d0a01cc03e8141259100ae014844d02c100a600080671b66006407080251692375c6d29687014d009608480018002009400c80c700e22d02000c02501ce00a4076968b005a4f94053802b20f200049e580c50fb22f62015c4f7005900a601f8025822e00b200ccc4f021a3132008c2f901620022002c0ab013e01dc397801100f20014022807f0032002408d95a7004a4f4c0644019803219ec064401980fe01dc0088005008a01e401292c6801f1abc1c280ef26ad001600c801100f20014064800f012601dc01492c701ae1f8405595490f661acc12d95730195006600e8019017500a600280c9002201e40078077258e027c0498619005601fa002c0ab017e5a2c00280ba801f02ac00780c9013e5a2c04393cb088e032a007c0ab002201e403b92c70052021c03f809f2796032c30b802b001e035a015c7e1013e1c8415e8683010500a628f80ab279602ea00cc11d0155004605580f327aa040a004c0f70012004400c802880230044b458047005602641c187252cf2014a00cc01100560264b45804700ae1f94414805b003213940ab93c725b202b437e81b900c6566c268405b8fc621443f487df07061c9426e944d27b617b46a84057801201a2029c00900d900ae9ea8011801200ac04a838d00a6055c39480b3019e004403681e9003a01a402d84a70262047407980190132237c44f884301b630fa015c05302ae1ca405980cf002201b40f4801d023a03ccb2b80190132018c07e816511be210c424882900d201b4099849100560efca2e809080a7002402b40518006008a020c023000600fa004c1570012010407880e5023606da020c00901160024020968b01fe02b427b80f702364f94028852b0a5a022437f81bb00a5010600480cf016603ac02083cd2cae0fa41f580f50b3e01bc178810a8083002400e8011019e02cc08e805101d6010426d80f301a1010600880410a0600240788683033e03ac030863d0102210c43e809a810330ec07b4061803a4a0a020c009033e010400e80110166047409b805100c21414941406181fe1abc07580d103be05c439140418012007400880b3023a014407f86af026e03c4341819f01d61c9c31e863901360b1c44081a9108a0e5a004c0410166033c03083cd2cae0fac1a6800880c301042268d15021601042268dd718610106030804101ed018627b800b085101062258cf319fe05644c78cf302ae5a2c68593d5010204d42258cff02b2340496387e510fa1a0c00592630c7a1a7a01ec10f007d009e13b92132442156c8e540099632000a003c5910201000e003802704a6000c10e80d3000d000e004806f017a001c66587f90f2e009c0108a09001a000a004c06f017a001c66587f90f2e009c0108a090fe61d2431e8911036a3bb48ca96b32395001e0879089021e01bc05e80270042094c8ab8007001a455477e8041007a15bc1de87f110321cfc3fc87650ee6530c08f8009011e0234088814b028e0ab4409863d035e0fa429e85c7077e16ac21a84a7089d01060108189228d009e003806f017a043c02081130ade0ecc0428061004e449c8a583b50fde1fec4558479229d009e01380d380de4b0405e40278596009c0694113800e01bc05e810f04a6455c66587ef0ff601041d9808508f2468c030923b115648ca087c00d06ed043600d80c082172c8c072844d00d1)) (q (ReplayFast.packedGroup 3 0x27400680088003003412980008007002c8aa400180120004053800507e600f40018007019a003c1478269126e0dd40d2400f807a041a004c745000a005400482f50026013c053809704d2002433d800905e60ba4b1a800f0cfa26b40d9834e802703e4004400f8016067405c90348017002c006800e80170134005400f8012002c04e8013001e00ca005c01f003a007c0058013040e002400c801b001a525c4ad80210492005a010c01304960934011401f840e09fc1a882cb009e4b04002803b003d006e00d82d30ecd006e00591fd05b247da00cc01300620b64011401785a647ea005c00d0032002c0028009013a) (q (ReplayFast.packedGroup 1 0x9dc13e8001007a008c017800501ce058c2d49243216a475406a803d2c82008a004c001139d000e0028001000e175c01780e7000a01040088002800f) (ReplayFast.packedGroup 0 0x180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33189 : (runProg 6 (evenMask 217) (s33189,get4 s33189 0) p33189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h108 h122 h124
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z6668,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4644 u124 124),(R Z7586 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,(R (R Z5163 u38 38) u124 124),Z1899,Z1899⟩,⟨(R u86 Z2788 86),(R Z5802 u38 38),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z6890 u70 70) u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z4817 u38 38),(R Z7835 u108 108),Z1129⟩,⟨Z2191,(R Z5289 u84 84),Z2191,Z2191⟩,⟨Z3018,(R Z6012 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4142,Z7112,(R u65 Z447 65)⟩,⟨Z1356,(R (R Z4929 u76 76) u84 84),Z1356,Z1356⟩,⟨Z2390,(R Z5553 u38 38),Z2390,Z2390⟩,⟨(R u127 Z3250 127),Z6188,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,Z4456,Z7290,Z671⟩,⟨Z1513,(R (R Z5045 u76 76) u124 124),Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R (R Z5712 u36 36) u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R Z6432 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,Z6736,(R u65 Z29 65)⟩,⟨Z925,(R Z4716 u124 124),(R Z7641 u94 94),Z925⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z5211 u84 84) u96 96),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2834 127),(R Z5826 u124 124),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3903,(R Z6929 u70 70),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4851 u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2248,(R (R Z5312 u84 84) u124 124),Z2248,Z2248⟩,⟨(R Z3093 u58 58),(R Z6056 u70 70),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z502,Z4186,(R Z7158 u108 108),Z502⟩,⟨Z1395,(R Z4973 u76 76),Z1395,Z1395⟩,⟨(R u40 Z2465 40),(R Z5582 u124 124),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3266 63),Z6228,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4518 u38 38) u96 96),Z7340,(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5064 u38 38) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2654,(R (R Z5730 u96 96) u124 124),Z2654,Z2654⟩,⟨Z3508,(R Z6476 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z6775,(R u65 Z63 65)⟩,⟨Z974,(R Z4745 u76 76),Z7682,Z974⟩,⟨(R Z2027 u104 104),(R (R Z5247 u84 84) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2876 40),(R Z5862 u124 124),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4064 u76 76),(R (R Z6988 u70 70) u94 94),(R u15 Z318 15)⟩,⟨Z1282,(R Z4870 u38 38),Z1282,Z1282⟩,⟨Z2327,(R Z5480 u38 38),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6106,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R Z7216 u94 94),(R u79 Z557 79)⟩,⟨Z1411,(R (R (R Z5002 u36 36) u76 76) u96 96),Z1411,Z1411⟩,⟨(R u49 Z2516 49),(R (R Z5623 u38 38) u124 124),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3321,Z6288,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4550 u96 96),(R Z7389 u108 108),(R u79 Z746 79)⟩,⟨Z1782,(R Z5113 u124 124),Z1782,Z1782⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z5756 u36 36) u38 38),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3559,(R Z6528 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R (R Z6834 u94 94) u108 108),(R u65 Z118 65)⟩,⟨(R Z1044 u22 22),Z4767,(R (R Z7724 u94 94) u108 108),(R Z1044 u22 22)⟩,⟨(R Z2105 u42 42),(R (R Z5269 u36 36) u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z5960,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4100 u76 76),(R Z7048 u108 108),(R Z374 u24 24)⟩,⟨(R Z1310 u58 58),(R Z4909 u76 76),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5531,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3211,Z6140,Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4378 u96 96),(R (R Z7243 u94 94) u108 108),Z618⟩,⟨Z1471,(R (R Z5021 u38 38) u76 76),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z5669 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R Z6330 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z763 15),(R Z4598 u38 38),(R Z7442 u94 94),(R u15 Z763 15)⟩,⟨Z1814,(R Z5145 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z5779 u36 36),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6584 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z6684 u108 108),(R u1 Z12 1)⟩,⟨Z879,Z4680,(R Z7607 u108 108),Z879⟩,⟨Z1906,Z5168,Z1906,Z1906⟩,⟨(R u86 Z2794 86),(R Z5806 u38 38),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3873,(R Z6905 u70 70),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),Z4822,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2198,(R Z5299 u84 84),Z2198,Z2198⟩,⟨(R u63 Z3036 63),Z6022,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z455,(R Z4152 u36 36),Z7116,Z455⟩,⟨Z1369,(R (R Z4934 u76 76) u84 84),Z1369,Z1369⟩,⟨Z2394,(R (R Z5557 u38 38) u124 124),Z2394,Z2394⟩,⟨(R u127 Z3254 127),(R Z6194 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,(R Z4470 u96 96),Z7299,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z5716 u36 36) u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z6442,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z6748,(R u65 Z34 65)⟩,⟨Z941,Z4726,(R Z7648 u98 98),Z941⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z5222 u84 84),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2846 127),(R Z5830 u124 124),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3939 u38 38),(R (R Z6966 u70 70) u108 108),(R Z268 u22 22)⟩,⟨Z1236,(R Z4856 u96 96),Z1236,Z1236⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5433 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3097 u58 58),(R (R Z6064 u70 70) u98 98),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4209 u84 84) u96 96),(R Z7177 u94 94),(R Z506 u76 76)⟩,⟨Z1399,(R Z4979 u76 76),Z1399,Z1399⟩,⟨Z2477,(R Z5587 u96 96),Z2477,Z2477⟩,⟨(R u63 Z3270 63),Z6246,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4530 u96 96),(R Z7347 u94 94),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R (R Z5741 u96 96) u124 124),Z2665,Z2665⟩,⟨Z3517,Z6488,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z6782 u94 94),Z88⟩,⟨Z984,(R (R Z4749 u76 76) u124 124),(R (R (R Z7692 u94 94) u98 98) u108 108),Z984⟩,⟨(R u40 Z2039 40),(R (R Z5256 u84 84) u124 124),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2892 88),(R Z5871 u124 124),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4076 u76 76),(R (R (R Z6996 u70 70) u98 98) u108 108),(R u79 Z334 79)⟩,⟨Z1287,(R (R Z4874 u38 38) u124 124),Z1287,Z1287⟩,⟨Z2338,Z5509,Z2338,Z2338⟩,⟨(R u127 Z3165 127),Z6118,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,(R Z4334 u38 38),(R Z7228 u98 98),Z576⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5008 u76 76) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R Z5648 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,Z6302,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R Z4565 u36 36),(R Z7412 u94 94),(R u79 Z750 79)⟩,⟨(R Z1788 u36 36),Z5121,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,(R Z6540 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R (R Z6843 u98 98) u108 108),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R (R Z4775 u38 38) u84 84),(R (R Z7736 u98 98) u108 108),(R u86 Z1051 86)⟩,⟨(R u106 Z2112 106),(R (R Z5274 u36 36) u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),Z5970,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z4107 u76 76),(R Z7058 u98 98),Z406⟩,⟨(R u122 Z1318 122),(R Z4915 u76 76),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2378,(R Z5536 u96 96),Z2378,Z2378⟩,⟨(R u122 Z3220 122),Z6156,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4414 u124 124),(R (R Z7252 u98 98) u108 108),(R u15 Z632 15)⟩,⟨(R Z1494 u94 94),(R (R Z5026 u38 38) u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z5678 u38 38) u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z6340,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z767 15),(R Z4606 u38 38),Z7453,(R u15 Z767 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5149 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z5783 u36 36),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,Z6596,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,Z6703,(R u65 Z21 65)⟩,⟨Z888,Z4694,(R Z7625 u108 108),Z888⟩,⟨Z1917,Z5183,Z1917,Z1917⟩,⟨(R u86 Z2799 86),(R Z5811 u38 38),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R Z6914 u70 70),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z4827 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R Z5303 u84 84),Z2214,Z2214⟩,⟨(R u127 Z3061 127),(R Z6036 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4156 u38 38),(R Z7122 u94 94),(R Z481 u42 42)⟩,⟨Z1376,(R (R Z4957 u38 38) u76 76),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5564 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z6204,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4494,Z7324,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5054 u76 76) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z5721 u38 38) u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,(R Z6454 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z6759 u108 108),(R u1 Z38 1)⟩,⟨Z963,(R Z4736 u76 76),Z7657,Z963⟩,⟨(R u40 Z1983 40),(R Z5231 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2852 127),(R Z5835 u124 124),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4012 u36 36),(R (R Z6977 u70 70) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1257,(R Z4860 u36 36),Z1257,Z1257⟩,⟨Z2300,(R Z5460 u96 96),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R (R Z6082 u70 70) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4218 u38 38) u84 84),Z7184,(R u15 Z518 15)⟩,⟨Z1403,(R Z4988 u76 76),Z1403,Z1403⟩,⟨(R Z2504 u104 104),(R (R Z5598 u36 36) u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R Z6254 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4538 u96 96),(R Z7351 u94 94),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5093 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),(R Z5747 u96 96),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3525,(R Z6504 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z6818 u94 94),(R u1 Z92 1)⟩,⟨(R Z991 u24 24),Z4756,(R (R Z7700 u94 94) u108 108),(R Z991 u24 24)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5260 u84 84) u96 96),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z2906 u104 104),(R Z5910 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4080 u76 76) u96 96),(R (R Z7022 u70 70) u108 108),(R u79 Z343 79)⟩,⟨Z1291,(R Z4892 u124 124),Z1291,Z1291⟩,⟨Z2344,Z5517,Z2344,Z2344⟩,⟨Z3197,Z6124,Z3197,Z3197⟩⟩,⟨⟨Z581,Z4350,(R Z7233 u108 108),Z581⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5012 u36 36) u38 38) u76 76),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2530 113),(R Z5655 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R Z6308 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R Z4574 u36 36),Z7426,(R u79 Z754 79)⟩,⟨Z1798,Z5134,Z1798,Z1798⟩,⟨(R u49 Z2713 49),(R Z5765 u36 36),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3578,(R (R Z6552 u98 98) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3831,(R Z6869 u108 108),Z158⟩,⟨(R u86 Z1058 86),(R Z4780 u84 84),(R (R Z7759 u98 98) u108 108),(R u86 Z1058 86)⟩,⟨Z2121,(R (R Z5279 u38 38) u84 84),Z2121,Z2121⟩,⟨(R u122 (R u106 Z2997 106) 122),Z5984,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4113 u76 76) u124 124),(R Z7071 u94 94),(R u1 Z421 1)⟩,⟨Z1328,(R Z4920 u76 76),Z1328,Z1328⟩,⟨Z2382,(R Z5541 u96 96),Z2382,Z2382⟩,⟨(R u63 Z3237 63),Z6164,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4422,(R Z7267 u108 108),(R u79 Z647 79)⟩,⟨Z1499,(R Z5031 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z5700 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3418,(R Z6408 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4614 u38 38) u124 124),Z7466,(R u79 Z793 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5154 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2764,(R Z5787 u36 36),Z2764,Z2764⟩,⟨Z3633,Z6616,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R (R Z6720 u70 70) u94 94),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),Z4708,(R Z7637 u94 94),(R Z914 u84 84)⟩,⟨Z1922,Z5189,Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R (R Z5816 u38 38) u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z218,Z3883,(R (R Z6921 u70 70) u94 94),Z218⟩,⟨(R u88 Z1165 88),(R Z4839 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2237 u108 108),(R (R Z5308 u84 84) u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3079,(R Z6044 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R Z485 u42 42),Z4174,(R (R Z7132 u98 98) u108 108),(R Z485 u42 42)⟩,⟨Z1390,(R Z4966 u76 76),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5575 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z6218,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4506 u124 124),Z7334,(R (R Z718 u70 70) u94 94)⟩,⟨Z1619,(R Z5060 u84 84),Z1619,Z1619⟩,⟨(R u113 Z2635 113),(R Z5726 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z6462,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z6767,(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R (R Z4740 u76 76) u96 96),(R Z7673 u108 108),(R Z967 u84 84)⟩,⟨Z2016,(R (R Z5236 u84 84) u96 96),Z2016,Z2016⟩,⟨(R u40 Z2862 40),Z5856,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4034,(R (R (R Z6982 u70 70) u94 94) u98 98),(R u15 Z308 15)⟩,⟨Z1264,(R Z4865 u36 36),Z1264,Z1264⟩,⟨Z2318,(R Z5470 u36 36),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z6092 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4236 u84 84),(R Z7191 u94 94),(R u79 Z550 79)⟩,⟨Z1407,(R Z4996 u76 76),Z1407,Z1407⟩,⟨(R u49 Z2511 49),(R (R Z5608 u36 36) u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6272,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4543 u96 96),(R Z7359 u98 98),(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5105 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2694 u124 124),(R Z5751 u96 96),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3542,(R Z6520 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z113,Z3800,Z6826,Z113⟩,⟨(R Z996 u24 24),Z4760,(R Z7709 u94 94),(R Z996 u24 24)⟩,⟨Z2095,(R (R Z5265 u84 84) u96 96),Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z5942,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4086 u38 38) u76 76),Z7040,(R u40 Z357 40)⟩,⟨Z1299,Z4900,Z1299,Z1299⟩,⟨Z2351,(R Z5521 u96 96),Z2351,Z2351⟩,⟨Z3201,(R Z6128 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z588,(R Z4362 u124 124),(R (R Z7238 u94 94) u98 98),Z588⟩,⟨Z1465,(R (R Z5017 u36 36) u76 76),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z5660 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z6317,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4584 u36 36) u124 124),(R (R Z7434 u94 94) u98 98),(R u15 Z759 15)⟩,⟨Z1809,(R (R Z5138 u36 36) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2727 113),(R Z5775 u36 36),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z6562 u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3858,Z6878,(R Z165 u36 36)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4804 u38 38),(R Z7788 u108 108),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R (R Z5284 u38 38) u84 84),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u122 Z3009 122),(R Z5992 u98 98),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R Z7107 u94 94),(R u65 Z434 65)⟩,⟨(R Z1335 u94 94),(R (R Z4925 u76 76) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u106 Z2386 106),(R Z5548 u36 36),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3242 63),Z6182,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4434 u38 38),(R Z7283 u108 108),(R u79 Z658 79)⟩,⟨Z1506,(R Z5035 u76 76),Z1506,Z1506⟩,⟨(R u113 Z2571 113),(R Z5707 u124 124),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3437,Z6416,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4626,(R Z7573 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,(R Z5159 u38 38),Z1886,Z1886⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z5792 u38 38),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3641,(R Z6654 u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z6676 u108 108),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4674,(R Z7591 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,(R Z5164 u38 38),Z1900,Z1900⟩,⟨(R u86 Z2789 86),(R Z5803 u38 38),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z190 u84 84),Z3864,(R (R Z6891 u70 70) u98 98),(R Z190 u84 84)⟩,⟨Z1141,Z4818,(R Z7844 u108 108),Z1141⟩,⟨Z2192,(R (R Z5290 u84 84) u124 124),Z2192,Z2192⟩,⟨(R u63 Z3024 63),Z6016,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4146 u96 96),(R Z7113 u108 108),(R u65 Z449 65)⟩,⟨Z1363,(R (R Z4931 u76 76) u84 84),Z1363,Z1363⟩,⟨(R u106 Z2391 106),(R Z5554 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3251 127),(R Z6189 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z676,Z4458,Z7295,Z676⟩,⟨Z1516,(R Z5046 u76 76),Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R (R Z5713 u36 36) u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,Z6436,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R Z6737 u94 94),(R u65 Z30 65)⟩,⟨Z934,Z4718,(R Z7643 u98 98),Z934⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R Z5212 u36 36) u84 84),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2837 127),Z5827,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3907 u84 84),(R Z6934 u70 70),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4853 u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2249,Z5428,Z2249,Z2249⟩,⟨(R Z3094 u58 58),(R (R Z6058 u70 70) u94 94),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u106 Z503 106),Z4188,(R Z7163 u108 108),(R u106 Z503 106)⟩,⟨Z1396,(R Z4975 u76 76),Z1396,Z1396⟩,⟨(R u40 Z2468 40),(R Z5584 u124 124),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3267 63),Z6234,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4520 u38 38) u96 96),Z7341,(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1631 u24 24),(R Z5065 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2656,(R Z5738 u96 96),Z2656,Z2656⟩,⟨Z3510,Z6482,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z6776,(R u65 Z64 65)⟩,⟨Z978,(R Z4746 u76 76),Z7685,Z978⟩,⟨(R Z2028 u104 104),(R (R Z5249 u38 38) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2881 u24 24),(R Z5864 u124 124),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u76 76),(R (R Z6989 u70 70) u94 94),(R u15 Z320 15)⟩,⟨Z1283,(R Z4871 u38 38),Z1283,Z1283⟩,⟨Z2329,Z5495,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z6108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z7222 u108 108),(R Z562 u76 76)⟩,⟨Z1412,(R (R (R Z5003 u38 38) u76 76) u96 96),Z1412,Z1412⟩,⟨(R u49 Z2518 49),Z5628,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,Z6298,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),(R Z4552 u96 96),(R Z7390 u108 108),(R u79 Z747 79)⟩,⟨Z1783,Z5114,Z1783,Z1783⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z5757 u36 36) u38 38),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3560,(R Z6534 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R Z6835 u94 94),(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R Z4772 u84 84),(R (R Z7725 u94 94) u108 108),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),(R (R Z5271 u36 36) u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z5962,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4104 u76 76),Z7050,(R u88 Z385 88)⟩,⟨(R Z1311 u58 58),(R (R Z4910 u76 76) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u106 Z2375 106),(R (R Z5532 u36 36) u96 96),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u122 Z3214 122),Z6148,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4384 u36 36),(R Z7244 u94 94),(R u15 Z621 15)⟩,⟨Z1473,(R (R Z5023 u38 38) u76 76),Z1473,Z1473⟩,⟨(R u113 Z2539 113),(R Z5671 u36 36),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3378,(R Z6332 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z764 15),(R Z4600 u38 38),(R Z7445 u98 98),(R u15 Z764 15)⟩,⟨Z1815,(R (R Z5146 u96 96) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R Z5780 u36 36),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z6588,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z6692,(R u1 Z18 1)⟩,⟨(R Z885 u22 22),(R Z4686 u124 124),(R Z7618 u108 108),(R Z885 u22 22)⟩,⟨Z1907,Z5178,Z1907,Z1907⟩,⟨(R u86 Z2795 86),(R Z5807 u38 38),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z194,Z3874,(R (R Z6906 u70 70) u94 94),Z194⟩,⟨(R Z1153 u24 24),Z4823,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2204,(R Z5300 u84 84),Z2204,Z2204⟩,⟨(R u63 Z3037 63),(R Z6030 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,(R Z4153 u38 38),(R (R Z7118 u94 94) u98 98),Z459⟩,⟨Z1370,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1370,Z1370⟩,⟨Z2398,(R Z5558 u38 38),Z2398,Z2398⟩,⟨(R u127 Z3255 127),(R Z6196 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R Z4472 u96 96),Z7303,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z5717 u38 38) u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z6444,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z6752,Z35⟩,⟨Z960,(R Z4730 u124 124),(R Z7649 u98 98),Z960⟩,⟨Z1977,(R (R Z5224 u84 84) u96 96),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z5831,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3976 u76 76),(R (R Z6971 u70 70) u94 94),(R Z269 u38 38)⟩,⟨Z1247,(R (R Z4857 u96 96) u124 124),Z1247,Z1247⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5443 u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3124,(R Z6068 u70 70),Z3124,Z3124⟩⟩,⟨⟨Z512,(R (R Z4210 u84 84) u96 96),(R Z7178 u98 98),Z512⟩,⟨Z1400,(R (R Z4980 u76 76) u96 96),Z1400,Z1400⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5589 u38 38),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),Z6248,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4532 u96 96),(R (R Z7348 u94 94) u108 108),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5071 u84 84) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),(R Z5744 u96 96),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R (R Z6494 u94 94) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,Z6785,(R u1 Z89 1)⟩,⟨Z985,(R Z4750 u76 76),(R (R Z7693 u94 94) u98 98),Z985⟩,⟨(R u40 Z2040 40),(R Z5257 u84 84),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2898 88),Z5886,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4077 u76 76) u96 96),(R (R Z6998 u70 70) u98 98),(R u79 Z335 79)⟩,⟨Z1288,(R Z4875 u38 38),Z1288,Z1288⟩,⟨Z2340,(R Z5510 u96 96),Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z6120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z578,(R Z4336 u38 38),Z7229,Z578⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5009 u76 76) u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R Z5650 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,Z6304,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4568 u36 36),(R Z7423 u94 94),(R u79 Z751 79)⟩,⟨(R Z1789 u36 36),(R Z5127 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),(R Z5762 u36 36),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3574,(R Z6546 u98 98),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R Z6845 u98 98),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R Z4776 u84 84),(R (R Z7743 u98 98) u108 108),(R u86 Z1052 86)⟩,⟨(R u106 Z2113 106),(R (R (R Z5275 u36 36) u84 84) u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),Z5978,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4108 u76 76),(R Z7063 u108 108),(R u1 Z414 1)⟩,⟨Z1322,(R Z4916 u76 76),Z1322,Z1322⟩,⟨(R u106 Z2379 106),(R Z5538 u96 96),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3227 u94 94),Z6158,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4416 u124 124),(R Z7254 u98 98),(R u15 Z634 15)⟩,⟨(R Z1495 u94 94),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),(R Z5679 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,Z6402,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z768 15),(R Z4608 u38 38),Z7462,(R u15 Z768 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5151 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2750,(R (R Z5784 u36 36) u124 124),Z2750,Z2750⟩,⟨Z3619,Z6608,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z6704,(R u65 Z22 65)⟩,⟨(R Z889 u22 22),Z4696,(R (R Z7633 u94 94) u98 98),(R Z889 u22 22)⟩,⟨Z1918,(R Z5185 u124 124),Z1918,Z1918⟩,⟨Z2800,(R (R Z5812 u38 38) u124 124),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z201 1),Z3879,(R Z6917 u70 70),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),(R Z4828 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2229,(R Z5304 u84 84),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6038 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4168,(R (R Z7123 u94 94) u108 108),(R Z482 u42 42)⟩,⟨Z1382,(R Z4960 u76 76),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5572,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6212,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,Z4498,(R Z7327 u108 108),Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5055 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z5722 u38 38) u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z6456 u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z6760,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4737 u76 76),Z7658,(R Z964 u84 84)⟩,⟨(R u40 Z1984 40),(R Z5232 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2855,Z5853,Z2855,Z2855⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4014 u38 38),(R Z6978 u70 70),(R (R Z273 u22 22) u38 38)⟩,⟨Z1259,(R Z4862 u36 36),Z1259,Z1259⟩,⟨Z2301,(R (R Z5462 u96 96) u124 124),Z2301,Z2301⟩,⟨(R u63 Z3136 63),(R (R Z6084 u70 70) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4222 u84 84),Z7185,(R u15 Z519 15)⟩,⟨Z1404,(R (R Z4989 u76 76) u124 124),Z1404,Z1404⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z5599 u38 38) u96 96),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R Z6256 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4539 u96 96),(R Z7354 u98 98),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),(R (R Z5748 u96 96) u124 124),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3536,(R Z6512 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R Z6819 u98 98),(R u1 Z100 1)⟩,⟨(R Z992 u24 24),(R Z4757 u96 96),(R Z7702 u94 94),(R Z992 u24 24)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5262 u84 84) u96 96),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u49 Z2926 49),(R Z5915 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4081 u36 36) u76 76),(R (R Z7027 u70 70) u108 108),(R u79 Z344 79)⟩,⟨Z1293,Z4894,Z1293,Z1293⟩,⟨Z2345,Z5518,Z2345,Z2345⟩,⟨(R Z3198 u58 58),(R Z6125 u94 94),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z585,Z4354,Z7234,Z585⟩,⟨Z1447,(R (R Z5013 u36 36) u76 76),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z5657 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R Z6310 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),(R Z4576 u36 36),(R Z7429 u108 108),(R u79 Z755 79)⟩,⟨Z1799,Z5135,Z1799,Z1799⟩,⟨(R u49 Z2717 49),(R (R Z5766 u36 36) u124 124),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3579,(R Z6556 u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z162,Z3832,(R Z6874 u108 108),Z162⟩,⟨(R u86 Z1059 86),(R Z4781 u84 84),(R (R Z7760 u98 98) u108 108),(R u86 Z1059 86)⟩,⟨Z2135,(R (R Z5281 u38 38) u84 84),Z2135,Z2135⟩,⟨(R u122 Z2998 122),(R Z5986 u94 94),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4114 u76 76) u124 124),Z7074,(R u1 Z423 1)⟩,⟨(R u122 Z1329 122),(R (R Z4922 u76 76) u84 84),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2383,(R (R Z5542 u36 36) u38 38),Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z6170,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4426 u96 96),Z7269,(R u79 Z648 79)⟩,⟨Z1501,(R Z5032 u76 76),Z1501,Z1501⟩,⟨(R u49 Z2551 49),Z5701,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,(R Z6410 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4616 u38 38) u124 124),(R Z7480 u108 108),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5155 u36 36) u124 124),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z5788 u36 36) u124 124),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3635,Z6618,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R (R Z6726 u70 70) u108 108),(R u65 Z26 65)⟩,⟨Z917,Z4710,(R (R Z7638 u94 94) u108 108),Z917⟩,⟨Z1923,Z5191,Z1923,Z1923⟩,⟨(R u63 Z2821 63),Z5823,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R (R Z6922 u70 70) u98 98),(R u65 Z232 65)⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨(R Z2238 u108 108),(R Z5309 u84 84),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3088,(R Z6050 u70 70),Z3088,Z3088⟩⟩,⟨⟨Z491,Z4176,(R Z7134 u98 98),Z491⟩,⟨Z1392,(R (R Z4968 u76 76) u96 96),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5578,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z6220,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4508 u124 124),Z7335,(R Z719 u70 70)⟩,⟨(R Z1627 u24 24),(R Z5061 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),(R Z5727 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z6464,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R Z6768 u94 94),(R u1 Z43 1)⟩,⟨Z969,(R (R Z4741 u36 36) u76 76),Z7676,Z969⟩,⟨Z2019,(R (R Z5237 u36 36) u84 84),Z2019,Z2019⟩,⟨(R u40 Z2865 40),Z5857,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u15 Z309 15),Z4038,(R (R Z6983 u70 70) u94 94),(R u15 Z309 15)⟩,⟨Z1265,(R (R Z4866 u36 36) u124 124),Z1265,Z1265⟩,⟨Z2319,(R Z5473 u38 38),Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R Z6096 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4238 u84 84),Z7194,(R u79 Z551 79)⟩,⟨Z1408,(R Z4998 u76 76),Z1408,Z1408⟩,⟨(R u49 Z2513 49),(R Z5613 u36 36),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3317,(R Z6276 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4544 u96 96),(R Z7360 u98 98),(R u79 Z743 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5106 u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z5752 u96 96) u124 124),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3543,(R Z6522 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,Z6827,(R u65 Z115 65)⟩,⟨Z1023,Z4763,(R (R Z7718 u94 94) u108 108),Z1023⟩,⟨Z2096,(R (R (R Z5266 u84 84) u96 96) u124 124),Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z5954 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4088 u38 38) u76 76),Z7041,(R u40 Z360 40)⟩,⟨Z1300,(R Z4901 u124 124),Z1300,Z1300⟩,⟨Z2352,(R Z5522 u36 36),Z2352,Z2352⟩,⟨(R Z3203 u58 58),(R Z6130 u98 98),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z589,(R Z4364 u124 124),(R Z7239 u94 94),Z589⟩,⟨Z1467,(R (R Z5018 u36 36) u76 76),Z1467,Z1467⟩,⟨(R u113 Z2535 113),(R (R Z5661 u96 96) u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3370,Z6319,Z3370,Z3370⟩⟩,⟨⟨(R u15 Z760 15),(R Z4588 u36 36),(R Z7436 u94 94),(R u15 Z760 15)⟩,⟨Z1810,(R (R Z5139 u38 38) u96 96),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R Z5776 u36 36),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R Z6564 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3859,(R Z6884 u70 70),(R Z167 u36 36)⟩,⟨(R u86 Z1109 86),Z4813,(R Z7789 u108 108),(R u86 Z1109 86)⟩,⟨(R u122 (R u106 Z2181 106) 122),(R Z5286 u84 84),(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨(R u122 (R u106 Z3010 106) 122),Z5996,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4134,(R Z7108 u98 98),(R u65 Z437 65)⟩,⟨Z1341,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u106 Z2387 106),(R (R Z5549 u36 36) u124 124),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3247 63),Z6184,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4436 u38 38),(R Z7284 u108 108),(R u79 Z659 79)⟩,⟨Z1507,(R Z5042 u76 76),Z1507,Z1507⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R (R Z5708 u36 36) u38 38) u96 96),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3452,Z6420,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4634,Z7575,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5160 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z5793 u38 38),Z2781,Z2781⟩,⟨Z3642,(R Z6656 u108 108),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z6680 u108 108),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R (R Z7592 u98 98) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,Z5166,Z1901,Z1901⟩,⟨(R u86 Z2792 86),(R Z5804 u38 38),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3866,(R (R Z6896 u70 70) u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1142,Z4820,(R Z7846 u108 108),Z1142⟩,⟨Z2193,(R Z5291 u84 84),Z2193,Z2193⟩,⟨(R u63 Z3025 63),Z6018,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4147 u96 96),Z7114,(R u65 Z450 65)⟩,⟨Z1364,(R (R Z4932 u76 76) u84 84),Z1364,Z1364⟩,⟨(R u106 Z2392 106),(R Z5555 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3252 127),(R Z6190 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z680,(R Z4464 u124 124),(R Z7296 u94 94),Z680⟩,⟨Z1519,(R Z5047 u76 76),Z1519,Z1519⟩,⟨(R u49 Z2598 49),(R (R Z5714 u36 36) u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,Z6438,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,(R Z6743 u108 108),(R u65 Z31 65)⟩,⟨Z935,Z4720,(R Z7646 u98 98),Z935⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5213 u38 38) u84 84),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2840 127),Z5828,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z244 u70 70),(R Z3931 u96 96),(R Z6938 u70 70),(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4854 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2252,(R Z5429 u124 124),Z2252,Z2252⟩,⟨(R Z3095 u58 58),(R (R Z6060 u70 70) u94 94),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4194 u84 84),Z7173,(R u106 Z504 106)⟩,⟨Z1397,(R Z4976 u76 76),Z1397,Z1397⟩,⟨(R u40 Z2469 40),Z5585,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3268 63),Z6242,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4522 u96 96),(R (R Z7343 u94 94) u98 98),(R u15 Z726 15)⟩,⟨Z1659,(R Z5067 u84 84),Z1659,Z1659⟩,⟨Z2658,(R Z5739 u96 96),Z2658,Z2658⟩,⟨Z3512,Z6484,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z6777,(R u65 Z69 65)⟩,⟨Z979,(R Z4747 u76 76),(R (R Z7688 u94 94) u98 98),Z979⟩,⟨Z2029,(R Z5254 u84 84),Z2029,Z2029⟩,⟨Z2886,(R Z5868 u124 124),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),(R Z4070 u76 76),(R (R Z6992 u70 70) u98 98),(R u79 Z328 79)⟩,⟨Z1285,(R Z4872 u38 38),Z1285,Z1285⟩,⟨Z2330,(R Z5497 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z6110,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,(R Z4326 u96 96),Z7224,Z567⟩,⟨Z1413,(R (R Z5004 u76 76) u96 96),Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z5640,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z6300,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4554 u36 36) u38 38),Z7392,(R u79 Z748 79)⟩,⟨(R Z1786 u36 36),Z5115,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R (R Z5758 u36 36) u38 38),Z2700,Z2700⟩,⟨Z3563,(R Z6536 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z6836 u94 94),(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4773 u84 84) u96 96),(R Z7727 u94 94),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),(R (R Z5272 u36 36) u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z5964,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4105 u76 76),Z7056,(R u88 Z396 88)⟩,⟨Z1316,(R (R Z4911 u36 36) u76 76),Z1316,Z1316⟩,⟨Z2376,(R (R Z5533 u38 38) u96 96),Z2376,Z2376⟩,⟨(R u122 Z3215 122),(R Z6150 u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4386 u38 38),(R Z7245 u94 94),(R u15 Z622 15)⟩,⟨Z1491,(R (R Z5024 u38 38) u76 76),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5676 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,Z6336,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z765 15),(R Z4604 u38 38),(R (R Z7448 u98 98) u108 108),(R u15 Z765 15)⟩,⟨Z1817,(R Z5147 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z5781 u36 36) u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z6590,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z6696,(R u65 Z19 65)⟩,⟨(R Z886 u22 22),(R Z4688 u124 124),(R Z7623 u108 108),(R Z886 u22 22)⟩,⟨Z1911,Z5179,Z1911,Z1911⟩,⟨(R u86 Z2797 86),(R Z5808 u38 38),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R (R Z6907 u70 70) u98 98),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R Z4824 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2209,(R (R Z5301 u84 84) u124 124),Z2209,Z2209⟩,⟨(R u127 Z3056 127),(R Z6032 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,(R Z4154 u38 38),(R Z7119 u94 94),Z465⟩,⟨Z1371,(R (R Z4936 u76 76) u84 84),Z1371,Z1371⟩,⟨Z2401,Z5562,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6200,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z690,(R Z4476 u36 36),(R Z7321 u94 94),Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5052 u76 76) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z5719 u38 38) u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,(R Z6450 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z6753 u94 94),(R u1 Z36 1)⟩,⟨Z961,(R Z4733 u76 76),(R Z7650 u98 98),Z961⟩,⟨(R u40 Z1978 40),(R (R Z5225 u36 36) u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2849 127),(R Z5833 u124 124),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3990,(R (R Z6972 u70 70) u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1248,(R Z4858 u96 96),Z1248,Z1248⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5445 u38 38),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3125 63),(R Z6078 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4211 u84 84) u96 96),Z7180,(R u15 Z513 15)⟩,⟨Z1401,(R (R Z4981 u36 36) u76 76),Z1401,Z1401⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5596 u124 124),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),(R Z6250 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4534 u96 96),(R Z7349 u94 94),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),(R (R Z5745 u96 96) u124 124),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3522,(R (R Z6496 u94 94) u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z6788 u108 108),(R u1 Z90 1)⟩,⟨Z986,(R Z4751 u84 84),(R (R Z7694 u94 94) u98 98),Z986⟩,⟨(R u40 Z2050 40),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u88 Z2900 88),Z5890,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4078 u76 76) u96 96),(R (R Z7004 u70 70) u108 108),(R u79 Z340 79)⟩,⟨Z1289,(R Z4881 u124 124),Z1289,Z1289⟩,⟨Z2342,(R Z5511 u36 36),Z2342,Z2342⟩,⟨Z3175,Z6121,Z3175,Z3175⟩⟩,⟨⟨Z579,Z4338,Z7230,Z579⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2528 113),(R (R Z5653 u36 36) u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z6306 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4570 u36 36),(R Z7424 u98 98),(R u79 Z752 79)⟩,⟨Z1796,(R Z5128 u36 36),Z1796,Z1796⟩,⟨(R u49 Z2707 49),(R Z5763 u36 36),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R Z6548 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3829,(R Z6851 u108 108),Z139⟩,⟨(R u86 Z1053 86),(R Z4778 u84 84),(R Z7745 u98 98),(R u86 Z1053 86)⟩,⟨(R u106 Z2115 106),(R (R Z5276 u36 36) u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z5980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u76 76),Z7065,(R u1 Z415 1)⟩,⟨(R u122 Z1323 122),(R Z4917 u76 76),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u106 Z2380 106),(R Z5539 u96 96),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),Z6160,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4418,(R Z7255 u98 98),(R u79 Z645 79)⟩,⟨(R Z1496 u94 94),(R (R Z5028 u38 38) u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),Z5683,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3415,Z6404,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z786 79),(R Z4610 u38 38),Z7464,(R u79 Z786 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5152 u36 36),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2753,(R Z5785 u36 36),Z2753,Z2753⟩,⟨Z3620,(R Z6610 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z6714 u70 70),(R u65 Z23 65)⟩,⟨(R u86 Z907 86),(R Z4704 u124 124),(R Z7634 u94 94),(R u86 Z907 86)⟩,⟨Z1919,Z5187,Z1919,Z1919⟩,⟨Z2806,(R Z5813 u38 38),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3880,(R Z6919 u70 70),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R Z4836 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2235,(R (R Z5305 u84 84) u124 124),Z2235,Z2235⟩,⟨(R u127 Z3063 127),(R Z6040 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4170,(R Z7125 u94 94),(R Z483 u42 42)⟩,⟨Z1388,(R Z4962 u76 76),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5573,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6214 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,Z4500,(R Z7332 u94 94),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5056 u76 76) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z6458,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z6761,(R u1 Z40 1)⟩,⟨(R Z965 u84 84),(R Z4738 u76 76),(R Z7662 u108 108),(R Z965 u84 84)⟩,⟨Z2003,(R Z5234 u84 84),Z2003,Z2003⟩,⟨Z2859,Z5854,Z2859,Z2859⟩⟩,⟨⟨Z300,(R Z4016 u38 38),(R Z6979 u70 70),Z300⟩,⟨Z1260,(R Z4863 u36 36),Z1260,Z1260⟩,⟨Z2316,(R (R Z5464 u36 36) u38 38),Z2316,Z2316⟩,⟨(R u63 Z3137 63),(R Z6088 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4224 u84 84),Z7186,(R u15 Z524 15)⟩,⟨Z1405,(R (R Z4991 u76 76) u96 96),Z1405,Z1405⟩,⟨(R u49 Z2509 49),(R Z5604 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z6260,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4540 u96 96),(R (R Z7357 u98 98) u108 108),(R u15 Z737 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5103,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2679,(R Z5749 u96 96),Z2679,Z2679⟩,⟨Z3539,(R (R Z6514 u94 94) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R Z6824 u108 108),(R u1 Z103 1)⟩,⟨(R Z993 u24 24),(R Z4758 u36 36),(R (R Z7707 u94 94) u108 108),(R Z993 u24 24)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5263 u84 84) u96 96),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u49 Z2927 49),Z5930,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4082 u36 36) u76 76),(R (R Z7028 u70 70) u108 108),(R u79 Z346 79)⟩,⟨Z1294,Z4897,Z1294,Z1294⟩,⟨Z2347,(R Z5519 u124 124),Z2347,Z2347⟩,⟨(R Z3199 u58 58),(R Z6126 u94 94),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z586,Z4356,Z7235,Z586⟩,⟨Z1452,(R (R Z5015 u36 36) u76 76),Z1452,Z1452⟩,⟨(R u113 Z2532 113),(R Z5658 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,(R Z6312 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),(R Z4580 u36 36),Z7431,(R u79 Z757 79)⟩,⟨Z1800,(R Z5136 u124 124),Z1800,Z1800⟩,⟨(R u49 Z2718 49),(R Z5767 u36 36),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3589,(R Z6558 u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3841,(R Z6875 u108 108),(R Z163 u36 36)⟩,⟨Z1075,(R (R Z4782 u84 84) u124 124),(R (R Z7761 u98 98) u108 108),Z1075⟩,⟨(R u122 (R u106 Z2168 106) 122),(R (R Z5282 u38 38) u84 84),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z5988 u94 94),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4116 u76 76) u124 124),Z7095,(R u1 Z424 1)⟩,⟨(R u122 Z1330 122),(R (R Z4923 u76 76) u84 84),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2384,(R Z5543 u36 36),Z2384,Z2384⟩,⟨(R u63 Z3239 63),Z6172,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4428 u96 96),(R Z7278 u108 108),(R u79 Z656 79)⟩,⟨Z1503,(R Z5033 u76 76),Z1503,Z1503⟩,⟨(R u113 Z2568 113),Z5704,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3432,(R Z6412 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z811,(R Z4618 u38 38),(R Z7567 u94 94),Z811⟩,⟨Z1871,(R Z5156 u36 36),Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5790 u38 38),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3637,Z6620,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3694,(R Z6728 u70 70),(R u65 Z27 65)⟩,⟨Z922,Z4712,(R Z7639 u94 94),Z922⟩,⟨Z1958,(R Z5192 u124 124),Z1958,Z1958⟩,⟨(R u63 Z2824 63),Z5824,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z6924 u70 70),(R u65 Z233 65)⟩,⟨Z1181,(R (R Z4849 u36 36) u96 96),Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R (R Z5310 u84 84) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R Z6052 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z492 106),Z4178,(R Z7140 u108 108),(R u106 Z492 106)⟩,⟨Z1393,(R (R Z4969 u36 36) u76 76),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5579 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z6222,Z3264,Z3264⟩⟩,⟨⟨(R Z720 u94 94),Z4510,(R Z7338 u108 108),(R Z720 u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5062 u84 84) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,(R Z5728 u96 96),Z2645,Z2645⟩,⟨Z3505,Z6472,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z6769 u98 98),(R u1 Z44 1)⟩,⟨Z972,(R (R Z4742 u38 38) u76 76),(R Z7679 u108 108),Z972⟩,⟨(R Z2024 u104 104),(R (R Z5238 u38 38) u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2871 40),Z5859,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4052 u76 76),(R (R Z6984 u70 70) u94 94),(R u15 Z315 15)⟩,⟨Z1267,(R Z4867 u36 36),Z1267,Z1267⟩,⟨Z2321,(R Z5477 u38 38),Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z6102,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u84 84),(R Z7197 u108 108),(R u79 Z555 79)⟩,⟨Z1409,(R (R Z5000 u76 76) u124 124),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R (R Z5615 u36 36) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z6280,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4546 u96 96) u124 124),(R Z7365 u108 108),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5111,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2696 u84 84),(R (R Z5753 u36 36) u38 38),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3553,(R Z6524 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R (R Z6829 u94 94) u98 98),(R u65 Z116 65)⟩,⟨Z1037,Z4764,(R Z7720 u94 94),Z1037⟩,⟨Z2099,(R (R Z5267 u84 84) u96 96),Z2099,Z2099⟩,⟨(R Z2935 u58 58),(R Z5956 u70 70),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4092 u76 76),(R Z7042 u94 94),(R u40 Z366 40)⟩,⟨Z1302,(R (R Z4904 u76 76) u84 84),Z1302,Z1302⟩,⟨Z2358,(R Z5523 u38 38),Z2358,Z2358⟩,⟨(R u122 Z3208 122),(R Z6132 u98 98),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z590,Z4366,(R Z7240 u94 94),Z590⟩,⟨Z1469,(R (R (R Z5019 u36 36) u76 76) u124 124),Z1469,Z1469⟩,⟨(R u113 Z2536 113),(R Z5662 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,Z6320,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z761 15),(R Z4590 u38 38),(R Z7440 u94 94),(R u15 Z761 15)⟩,⟨Z1812,(R Z5143 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R (R Z5777 u36 36) u124 124),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,Z6572,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z174,Z3860,(R Z6885 u70 70),Z174⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4815 u96 96),(R Z7803 u108 108),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5287 u84 84),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u122 (R u106 Z3011 106) 122),Z5998,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,Z7109,(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1343,Z1343⟩,⟨Z2388,(R Z5550 u36 36),Z2388,Z2388⟩,⟨(R u127 Z3248 127),Z6185,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R Z7285 u108 108),(R u79 Z660 79)⟩,⟨Z1510,(R Z5043 u76 76),Z1510,Z1510⟩,⟨(R u122 (R u113 Z2576 113) 122),(R (R Z5709 u36 36) u96 96),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3456,Z6428,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4636,(R (R Z7578 u94 94) u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5161 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2783 86),(R (R Z5794 u38 38) u124 124),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3644,Z6660,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R Z6682 u108 108),(R u1 Z8 1)⟩,⟨Z864,Z4678,(R Z7594 u98 98),Z864⟩,⟨Z1905,Z5167,Z1905,Z1905⟩,⟨Z2793,(R (R Z5805 u38 38) u124 124),Z2793,Z2793⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3868,(R Z6901 u70 70),(R (R Z192 u76 76) u84 84)⟩,⟨Z1145,Z4821,Z1145,Z1145⟩,⟨Z2197,(R Z5298 u84 84),Z2197,Z2197⟩,⟨(R u63 Z3031 63),Z6020,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4148 u96 96),Z7115,(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4933 u76 76) u84 84),Z1366,Z1366⟩,⟨(R u106 Z2393 106),(R Z5556 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3253 127),(R Z6192 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z685,Z4466,(R Z7297 u98 98),Z685⟩,⟨Z1553,(R (R Z5049 u76 76) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R (R (R Z5715 u36 36) u96 96) u124 124),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,Z6440,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z6745,(R u65 Z32 65)⟩,⟨Z939,(R Z4724 u124 124),(R (R Z7647 u98 98) u108 108),Z939⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z5220 u84 84) u124 124),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z2841 127),Z5829,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,(R Z3934 u36 36),(R (R Z6960 u70 70) u94 94),Z249⟩,⟨Z1235,(R Z4855 u96 96),Z1235,Z1235⟩,⟨Z2261,Z5431,Z2261,Z2261⟩,⟨Z3096,(R (R Z6062 u70 70) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z505 106),(R Z4206 u84 84),Z7176,(R u106 Z505 106)⟩,⟨Z1398,(R (R Z4977 u76 76) u124 124),Z1398,Z1398⟩,⟨(R u40 Z2471 40),(R Z5586 u124 124),(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u63 Z3269 63),Z6244,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4524 u96 96),(R Z7345 u94 94),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2662,(R Z5740 u96 96),Z2662,Z2662⟩,⟨Z3515,Z6486,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3763,Z6781,(R (R Z87 u70 70) u98 98)⟩,⟨Z980,(R Z4748 u76 76),(R (R Z7689 u94 94) u98 98),Z980⟩,⟨(R u40 Z2038 40),(R Z5255 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2889 88),(R Z5869 u124 124),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),(R (R Z6993 u70 70) u98 98),(R u79 Z331 79)⟩,⟨Z1286,(R Z4873 u38 38),Z1286,Z1286⟩,⟨Z2331,(R Z5504 u124 124),Z2331,Z2331⟩,⟨(R u127 Z3164 127),Z6112,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z569,(R Z4328 u96 96),(R Z7227 u94 94),Z569⟩,⟨Z1414,(R (R Z5006 u76 76) u96 96),Z1414,Z1414⟩,⟨(R u113 Z2525 113),(R Z5641 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z6301,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4560 u36 36),Z7395,(R u79 Z749 79)⟩,⟨(R Z1787 u36 36),(R Z5118 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),(R (R (R Z5759 u36 36) u38 38) u124 124),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3564,(R Z6538 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R Z6837 u94 94),(R u65 Z128 65)⟩,⟨Z1049,(R (R Z4774 u36 36) u84 84),(R Z7730 u94 94),Z1049⟩,⟨(R u106 Z2110 106),(R (R Z5273 u36 36) u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),Z5968,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4106 u76 76),(R Z7057 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1317,(R (R Z4912 u38 38) u76 76),Z1317,Z1317⟩,⟨Z2377,(R Z5534 u96 96),Z2377,Z2377⟩,⟨Z3217,(R Z6152 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z630 15),(R Z4388 u38 38),(R Z7246 u94 94),(R u15 Z630 15)⟩,⟨Z1493,(R (R Z5025 u38 38) u76 76),Z1493,Z1493⟩,⟨Z2541,(R Z5677 u38 38),Z2541,Z2541⟩,⟨Z3397,Z6338,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),(R Z4605 u38 38),(R Z7450 u98 98),(R u15 Z766 15)⟩,⟨Z1854,(R (R Z5148 u36 36) u38 38),Z1854,Z1854⟩,⟨(R u113 Z2744 113),(R Z5782 u36 36),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z6592,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z6702,(R u65 Z20 65)⟩,⟨(R Z887 u22 22),Z4692,(R Z7624 u108 108),(R Z887 u22 22)⟩,⟨Z1912,(R Z5181 u124 124),Z1912,Z1912⟩,⟨(R u86 Z2798 86),(R Z5810 u38 38),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u1 Z199 1),Z3876,(R (R Z6912 u70 70) u108 108),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),Z4825,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,(R Z5302 u84 84),Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z6034 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z471,(R Z4155 u38 38),(R Z7120 u94 94),Z471⟩,⟨Z1375,(R (R Z4955 u76 76) u96 96),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5563,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6202,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z691,(R Z4478 u38 38),(R Z7322 u98 98),Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5053 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z5720 u38 38) u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,(R Z6452 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z6754 u98 98),(R u1 Z37 1)⟩,⟨Z962,(R (R Z4734 u76 76) u84 84),(R Z7655 u108 108),Z962⟩,⟨(R u40 Z1981 40),(R (R Z5226 u38 38) u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z2850 127),Z5834,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4008 u96 96),(R Z6973 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨Z1256,(R (R Z4859 u36 36) u38 38),Z1256,Z1256⟩,⟨Z2295,(R (R Z5455 u38 38) u96 96),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6080 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4216 u36 36) u84 84),(R Z7183 u108 108),(R u15 Z517 15)⟩,⟨Z1402,(R (R Z4982 u38 38) u76 76),Z1402,Z1402⟩,⟨(R Z2503 u108 108),Z5597,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6252 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4536 u96 96),(R Z7350 u94 94),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5090,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z5746 u96 96),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3524,(R Z6500 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z6813 u108 108),(R u1 Z91 1)⟩,⟨Z990,Z4754,(R (R Z7695 u94 94) u98 98),Z990⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u88 Z2903 88),Z5902,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4079 u76 76) u96 96),(R (R Z7011 u70 70) u108 108),(R u79 Z341 79)⟩,⟨Z1290,Z4890,Z1290,Z1290⟩,⟨Z2343,(R Z5512 u38 38),Z2343,Z2343⟩,⟨Z3177,Z6122,Z3177,Z3177⟩⟩,⟨⟨Z580,Z4346,Z7232,Z580⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5011 u76 76) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2529 113),(R (R Z5654 u38 38) u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3345,(R Z6307 u94 94),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z753 79),(R Z4572 u36 36),Z7425,(R u79 Z753 79)⟩,⟨Z1797,(R Z5129 u38 38),Z1797,Z1797⟩,⟨(R u49 Z2712 49),(R Z5764 u36 36),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3577,(R (R Z6550 u98 98) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z6858 u108 108),Z141⟩,⟨(R u86 Z1057 86),(R Z4779 u84 84),(R (R Z7754 u98 98) u108 108),(R u86 Z1057 86)⟩,⟨(R u106 Z2116 106),(R (R Z5277 u38 38) u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),Z5982,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4112 u76 76),Z7070,(R u1 Z420 1)⟩,⟨(R u122 Z1324 122),(R (R Z4919 u76 76) u124 124),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u106 Z2381 106),(R (R Z5540 u96 96) u124 124),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3235 63),Z6162,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4420,(R Z7260 u108 108),(R u79 Z646 79)⟩,⟨(R Z1497 u94 94),(R Z5030 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),Z5693,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z6406 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),(R Z4612 u38 38),Z7465,(R u79 Z788 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5153 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2755,(R (R Z5786 u36 36) u124 124),Z2755,Z2755⟩,⟨Z3632,(R Z6612 u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z6719 u70 70),(R u65 Z24 65)⟩,⟨(R u86 Z908 86),Z4706,(R Z7635 u94 94),(R u86 Z908 86)⟩,⟨Z1920,(R Z5188 u124 124),Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R (R Z5814 u38 38) u124 124),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,(R Z6920 u70 70),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z4838 u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2236 u108 108),(R Z5307 u84 84),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3068 u124 124),(R Z6042 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z484 u42 42),Z4172,(R Z7126 u94 94),(R Z484 u42 42)⟩,⟨Z1389,(R (R Z4964 u76 76) u124 124),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5574,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6216 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4502,(R Z7333 u98 98),Z710⟩,⟨Z1618,(R Z5059 u84 84),Z1618,Z1618⟩,⟨(R u113 Z2634 113),(R (R Z5724 u38 38) u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z6460,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z6762,(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4739 u76 76),Z7664,(R Z966 u84 84)⟩,⟨Z2015,(R Z5235 u84 84),Z2015,Z2015⟩,⟨Z2860,(R Z5855 u124 124),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R Z6980 u70 70),(R u15 Z305 15)⟩,⟨Z1262,(R Z4864 u36 36),Z1262,Z1262⟩,⟨Z2317,(R Z5469 u36 36),Z2317,Z2317⟩,⟨(R u63 Z3139 63),(R Z6090 u70 70),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4234 u84 84),Z7190,(R u15 Z531 15)⟩,⟨Z1406,(R (R Z4993 u38 38) u76 76),Z1406,Z1406⟩,⟨(R u49 Z2510 49),(R (R Z5606 u96 96) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),Z6264,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4542 u96 96),(R Z7358 u98 98),(R u15 Z741 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5104 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2685,(R (R Z5750 u96 96) u124 124),Z2685,Z2685⟩,⟨Z3540,(R (R Z6516 u94 94) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,Z6825,(R u1 Z104 1)⟩,⟨(R Z995 u24 24),(R Z4759 u38 38),(R Z7708 u94 94),(R Z995 u24 24)⟩,⟨Z2083,(R (R Z5264 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u49 Z2929 49),Z5938,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z353,(R (R Z4084 u36 36) u76 76),Z7037,Z353⟩,⟨Z1296,(R Z4899 u124 124),Z1296,Z1296⟩,⟨Z2348,Z5520,Z2348,Z2348⟩,⟨(R Z3200 u58 58),(R Z6127 u94 94),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z587,Z4358,Z7236,Z587⟩,⟨Z1464,(R (R Z5016 u36 36) u76 76),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z5659 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,Z6316,Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z4582 u36 36) u124 124),Z7432,Z758⟩,⟨Z1808,Z5137,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R Z5774 u36 36),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R Z6560 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3854,(R Z6876 u108 108),(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4783 u84 84),(R Z7766 u98 98),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u106 Z2169 106),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z5990 u98 98),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4122 u84 84),(R Z7102 u108 108),(R u1 Z426 1)⟩,⟨(R u122 Z1334 122),(R (R Z4924 u76 76) u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u106 Z2385 106),(R Z5547 u36 36),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3241 63),Z6176,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4432 u36 36),Z7280,(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5034 u76 76) u124 124),Z1504,Z1504⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5706,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3434,Z6414,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4620 u38 38),(R Z7568 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R Z5157 u38 38),Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5791 u38 38),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3639,Z6624,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3697,Z6732,(R u65 Z28 65)⟩,⟨Z923,(R Z4714 u124 124),(R Z7640 u94 94),Z923⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5210 u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u63 Z2826 63),Z5825,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z6928 u70 70),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4850 u38 38) u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2241,(R Z5311 u84 84),Z2241,Z2241⟩,⟨(R Z3092 u58 58),(R Z6054 u70 70),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4184 u124 124),(R Z7147 u108 108),(R u106 Z495 106)⟩,⟨Z1394,(R (R Z4970 u38 38) u76 76),Z1394,Z1394⟩,⟨Z2454,Z5581,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z6224,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4516 u36 36) u96 96),Z7339,(R (R Z721 u70 70) u94 94)⟩,⟨Z1629,(R (R Z5063 u36 36) u84 84),Z1629,Z1629⟩,⟨Z2647,(R Z5729 u96 96),Z2647,Z2647⟩,⟨Z3506,(R Z6474 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z6774 u108 108),(R u1 Z45 1)⟩,⟨Z973,(R Z4743 u76 76),(R Z7680 u108 108),Z973⟩,⟨(R Z2025 u104 104),(R (R Z5245 u84 84) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2873 40),(R Z5860 u124 124),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4062 u76 76),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u15 Z317 15)⟩,⟨Z1268,(R Z4868 u38 38),Z1268,Z1268⟩,⟨Z2326,(R (R Z5479 u38 38) u124 124),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4250 u84 84),Z7215,(R u79 Z556 79)⟩,⟨Z1410,(R Z5001 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2515 49),(R Z5621 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z6284,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4548 u96 96) u124 124),(R Z7372 u108 108),(R u79 Z745 79)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z5755 u36 36) u38 38),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3557,(R Z6526 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z6830 u94 94),(R u65 Z117 65)⟩,⟨Z1038,Z4765,(R (R Z7723 u94 94) u108 108),Z1038⟩,⟨Z2102,(R (R (R Z5268 u36 36) u38 38) u84 84),Z2102,Z2102⟩,⟨(R u122 (R u113 Z2940 113) 122),Z5958,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4098 u76 76),(R Z7043 u98 98),(R u40 Z368 40)⟩,⟨Z1305,(R Z4907 u76 76),Z1305,Z1305⟩,⟨Z2364,(R Z5530 u124 124),Z2364,Z2364⟩,⟨(R u122 Z3209 122),Z6136,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z591,Z4374,(R Z7242 u94 94),Z591⟩,⟨Z1470,(R (R Z5020 u36 36) u76 76),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z5668 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,Z6328,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z762 15),(R Z4592 u38 38),(R Z7441 u94 94),(R u15 Z762 15)⟩,⟨Z1813,(R Z5144 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2733 113),(R Z5778 u36 36),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,Z6580,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3861,(R Z6889 u70 70),Z180⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R Z4816 u36 36),(R Z7809 u108 108),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨Z2189,(R Z5288 u84 84),Z2189,Z2189⟩,⟨(R (R u122 Z3013 122) u124 124),Z6008,(R (R u122 Z3013 122) u124 124),(R (R u122 Z3013 122) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,Z7110,(R u65 Z446 65)⟩,⟨Z1355,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1355,Z1355⟩,⟨Z2389,(R Z5551 u38 38),Z2389,Z2389⟩,⟨(R u127 Z3249 127),Z6186,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,Z4454,Z7287,Z669⟩,⟨Z1512,(R Z5044 u76 76),Z1512,Z1512⟩,⟨Z2594,(R (R Z5711 u36 36) u96 96),Z2594,Z2594⟩,⟨Z3458,(R Z6430 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4638,(R Z7585 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5162 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2787,(R Z5795 u38 38),Z2787,Z2787⟩,⟨Z3645,Z6664,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33189 ok33189)
