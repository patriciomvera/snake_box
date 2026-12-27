import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 118754235842620) (lf 57349)) (node (lf 8633913991695749628042) (lf 810733700471226396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 138552156323916) (lf 5302214727) (lf 5302214727)) (node (lf 16443662515) (lf 801715504489578504) (lf 16443662515) (lf 16443662515))) (node (node (lf 13691388042) (lf 89620666974236) (lf 13691388042) (lf 13691388042)) (node (lf 64325524299813) (lf 1080969471201902632) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002144061571222) (lf 81370236289044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 8117396136133673811988) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48932092846101) (lf 16107462768) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897460) (lf 1117002666804314156) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 990885382885965866) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 972867685371576356) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 98961684070424) (lf 4362346521) (lf 4362346521)) (node (lf 1867980) (lf 112162400469046) (lf 1867980) (lf 1867980)) (node (lf 16040960235) (lf 972892981051457618) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 972870983906459690) (lf 3162419) (lf 3162419)))) (node (node (node (lf 89070240874630) (lf 3342697) (lf 8707854105766852788298) (lf 89070240874630)) (node (lf 16040452263) (lf 109961632350236) (lf 16040452263) (lf 16040452263)) (node (lf 5167980561) (lf 16643981396) (lf 5167980561) (lf 5167980561)) (node (lf 112434676543674628493180980) (lf 972852292208787464) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187857) (lf 119857706909736) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 136347495596072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043081) (lf 860278799299035172) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846315707) (lf 7969939277134040809492) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 963849490866208784) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 1135039055815114796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 8117513238520078680100) (lf 17248952513) (lf 17248952513))) (node (node (lf 88253503491431971867082756) (lf 900825483422728216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789254) (lf 109963645616186) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68726792233005) (lf 120953259155548) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 990889780730888242) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 1098999263142936668) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 102258474057768) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 105013293342740) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 9003001974662858768392) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161207443) (lf 837768497676632116) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 837768490630152236) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 1062939679261450276) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 8117315080136474017828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 136349106503696) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 122610311200828) (lf 2007269) (lf 2007269)) (node (lf 3293461) (lf 801731997163995174) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120685952352403462) (lf 136347495596056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 113262583201856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1135037413930598604) (lf 7748299118475156291592) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195211) (lf 7453376419664914595896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 12080021544) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076821) (lf 1004411577682149384) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122665) (lf 747678906030800916) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12080816274) (lf 1135009371618508858) (lf 12080816274) (lf 12080816274)) (node (lf 66524279136297) (lf 918836583665713196) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 972882534013272102) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007711) (lf 8117369123332002562084) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 327704) (lf 1319055) (lf 1319055)) (node (lf 11806208975238779568160) (lf 113261777895476) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500754985) (lf 108858631249990) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 8117540261217354580006) (lf 3326245) (lf 3326245))) (node (node (lf 57728185999397) (lf 1080949679992406044) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 13422461000) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 9002749773083725561864) (lf 1974385) (lf 1974385)) (node (lf 3293523) (lf 9003002001051137835064) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 1062970465587003452) (lf 548869)) (node (lf 59927477723173) (lf 7084369465202851627036) (lf 59927477723173) (lf 59927477723173)) (node (lf 1071978770998051014) (lf 117661569302606) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 963880277192015912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106603593) (lf 1004413777510744084) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121531563521802424) (lf 891794094777925652) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84628054252196339615170568) (lf 79167790186512) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 13825065004) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1099000916034355242) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 1098968476816998436) (lf 2105473) (lf 2105473))) (node (node (lf 12953329809) (lf 864791188308672536) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 117659958689846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 122609640210514) (lf 16040943819) (lf 16040943819)) (node (lf 3522869) (lf 891806191687614506) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3260781) (lf 8117540285406610391122) (lf 1105927)) (node (lf 16174817455) (lf 9298086840443081441308) (lf 16174817455) (lf 16174817455)) (node (lf 1513252360850833424) (lf 1135043453861691476) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 139104664576181) (lf 1098953083654209544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 98966985670700) (lf 9731956873) (lf 9731956873)) (node (lf 1098979476296204436) (lf 14630469672) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354006221000) (lf 90166329311268) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 9002983966861419020308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 7379517363785671557136) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 9297969756748374245422) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 105015709335608) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 8707836070477622345764) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414894044026257412) (lf 1116998268757737496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528713) (lf 12482936890) (lf 4899528713) (lf 4899528713)) (node (lf 110016824868412175078228012) (lf 1098999263142838335) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3440961) (lf 9002902918560800620594) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619602099) (lf 5637505064) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 105015709261880) (lf 133055538446547) (lf 133055538446547)) (node (lf 7986667575) (lf 6272631656766815633428) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1080962877555081268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 963869282075574316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 860285396503117862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 6789167521225479897124) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 864776894657298456) (lf 270359) (lf 270359)) (node (lf 68723570745373) (lf 7379562419573154644020) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 129749620613180) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 7453313359374526644262) (lf 3473689) (lf 3473689))) (node (node (lf 819750800901554310) (lf 16107044888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1135012667535818816) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 9002677715489687502856) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 8707755016679445807160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1400971) (lf 89619861667856) (lf 1400971) (lf 1400971)) (node (lf 33538661834773) (lf 900819985864507432) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 990866691188293640) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 8117333085738890510356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691192343) (lf 1135012670153392192) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023605) (lf 900825483422728236) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103053766861) (lf 105014501376038) (lf 139103053766861) (lf 139103053766861)) (node (lf 115457138689183988937637950) (lf 828752495416639524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 98959536521240) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705568800) (lf 1135006070466052148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129453998121) (lf 1098987168514957382) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424553) (lf 9003001991155533185062) (lf 3424553) (lf 3424553))) (node (node (lf 10920940896786378440712) (lf 837755296490553372) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315628109) (lf 131954818023496) (lf 7315628109) (lf 7315628109)) (node (lf 8657969257) (lf 747672308961034248) (lf 8657969257) (lf 8657969257)) (node (lf 3490135) (lf 945864778902454332) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3260771) (lf 8117540278809540624454) (lf 286739)) (node (lf 1433647) (lf 102265050841116) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 136353267253326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159669) (lf 7969822176946659196936) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745239183) (lf 1080953531236483100) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 927853678659469352) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106505241) (lf 990873288258060308) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615707) (lf 990873288056471572) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 79167790317584) (lf 1946378251) (lf 1946378251)) (node (lf 102816351084699) (lf 136347495596076) (lf 102816351084699) (lf 102816351084699)) (node (lf 843811) (lf 1004423675128807474) (lf 843811) (lf 843811)) (node (lf 8658034801) (lf 8707755005684329529380) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1080963973643681816) (lf 352291) (lf 352291)) (node (lf 113812943986823) (lf 9298276005921082507318) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 990910678095855704) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 8707836073776157229098) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 1062964968028962898) (lf 9597689991)) (node (lf 16107700398) (lf 117658213859356) (lf 16107700398) (lf 16107700398)) (node (lf 1513271052548505616) (lf 138552827412566) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 139104664461493) (lf 8117513223126915891208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 117658683621420) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 16912449576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961290) (lf 945846088077295652) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366077) (lf 1098959680724336660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478020867438799962132) (lf 9298023783451228373008) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064438813) (lf 138550143057966) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 1099000916973879352) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9003001990056021557284) (lf 3178761) (lf 3178761))) (node (node (lf 125356406513826) (lf 1080973869248479256) (lf 125356406513826) (lf 125356406513826)) (node (lf 7047028745) (lf 138550948364346) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091621) (lf 129757338239080) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 9003001997752602951730) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 133603213615283) (lf 138546786959400) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113170) (lf 129755190755423) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130743) (lf 7453223277486374420500) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801155093) (lf 981884785264377910) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 1135006070465789996) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 105014501015590) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 7969759141945038684196) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778267) (lf 1134992876326060056) (lf 778267) (lf 778267)) (node (lf 516155) (lf 9298023803242437673012) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 909835982755938374) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 8707691956389057855526) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 1135043453861691416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221707) (lf 131954281152576) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 6789140484234552836104) (lf 16175194319) (lf 16175194319)) (node (lf 3244369) (lf 8707773031077955321912) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13624369291) (lf 864780748316999696) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412501) (lf 864793387331960872) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 1098953083654496264) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643491687329514818043960) (lf 7969795161945964691476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 1135019264605519939) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 963875879145439276) (lf 35737953443865) (lf 35737953443865)) (node (lf 138553297944780) (lf 1062972118746890278) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105567) (lf 7969822192339821985828) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 109955994976280) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 136351522422836) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 990902975072010314) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244331) (lf 828755793951522858) (lf 3244331) (lf 3244331))) (node (node (lf 90068884478223274941366282) (lf 10469343260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679563) (lf 113263388508236) (lf 1679563) (lf 1679563)) (node (lf 140753663541484) (lf 8707610875103090622472) (lf 140753663541484) (lf 140753663541484)) (node (lf 3277145) (lf 1098987168514752572) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1062958370959196230) (lf 1335431)) (node (lf 11745452199) (lf 864776895999770652) (lf 11745452199) (lf 11745452199)) (node (lf 7583948873) (lf 14630469716) (lf 7583948873) (lf 7583948873)) (node (lf 68727329169461) (lf 9002839845076273135624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 100066497314856) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 1117004865827602472) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1062930883168428052) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599019) (lf 9002902902068126203924) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 837748699420786704) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 16107044908) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 122607895019576) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 909817291662245924) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 900822184887795736) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 864793388674187322) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722662957) (lf 1062968272133914712) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440955) (lf 828760191998033970) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 1062968266563846232) (lf 11208351879)) (node (lf 16107700368) (lf 138548935098396) (lf 16107700368) (lf 16107700368)) (node (lf 102158438020456222141603906) (lf 9298276025712291807322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498612) (lf 972852293282758664) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10403094675) (lf 136350381572140) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 837765192095219756) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1004423674189283364) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 6789149506826970382372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361557) (lf 9664364560) (lf 10537361557) (lf 10537361557)) (node (lf 35738221977629) (lf 7379517383576880857140) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 122609640030268) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 6789167522324991524902) (lf 3375377) (lf 3375377))) (node (node (lf 56628540203047) (lf 1117004865827602456) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270217) (lf 9298059838636526469184) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368016167116) (lf 1099008066416705644) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260743) (lf 990893079265771576) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960827576454) (lf 3441021) (lf 109960827576454) (lf 109960827576454)) (node (lf 8929061900174174208146) (lf 837768490630152232) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672045651) (lf 1004393985495842824) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 738671709728833556) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 864793393975787578) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953558569) (lf 1116992771199516716) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 909832139229970470) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204256988) (lf 6789203550022498926628) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 778255) (lf 105557411561496) (lf 778255) (lf 778255)) (node (lf 1564859) (lf 918833285667848244) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 972886377539240006) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1062940778772791334) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982156300426) (lf 9298276011418640646208) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911055) (lf 7969732104954111623176) (lf 16040911055) (lf 16040911055)) (node (lf 3162451) (lf 8707836081472738623544) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13758603403) (lf 10939105304) (lf 13758603403) (lf 13758603403)) (node (lf 31339638464533) (lf 900825483422728232) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 1004393986301149204) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 7305739396888977145876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 1335380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 927851479636181036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 1004411579963850794) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 9002839860469435924516) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 138546786959384) (lf 2214830105) (lf 2214830105)) (node (lf 15302492360) (lf 9150449851752004452406) (lf 15302492360) (lf 15302492360)) (node (lf 1925227) (lf 1062960569982378058) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 8117396148228301717546) (lf 3359023) (lf 3359023))) (node (node (lf 837765199679471754) (lf 95667980976156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1810637) (lf 117661435084876) (lf 1810637) (lf 1810637)) (node (lf 7718199347) (lf 7305676339897124077576) (lf 7718199347) (lf 7718199347)) (node (lf 3473755) (lf 990907372917112892) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 1062968266563715132) (lf 90117)) (node (lf 33538124898341) (lf 98966515908636) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532717255) (lf 9150666036628746534988) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 7969795155348894924808) (lf 16577880275) (lf 16577880275))) (node (node (lf 13691486346) (lf 89620667007004) (lf 13691486346) (lf 13691486346)) (node (lf 64325524299797) (lf 1116998268757737512) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002144061472918) (lf 891794096455729172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 828743702276407316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 48930482233353) (lf 16644333688) (lf 48930482233353) (lf 48930482233353)) (node (lf 136351858475188) (lf 1135017065582231596) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827031) (lf 1004423674591936554) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 990882084149493796) (lf 1958111) (lf 1958111))) (node (node (lf 4362346513) (lf 963869282075574296) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 972892974609006674) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 990885382684377130) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3178861) (lf 9003002010946742485066) (lf 1409359877)) (node (lf 131403384971431) (lf 9298059818845317169180) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583932433) (lf 16912449620) (lf 7583932433) (lf 7583932433)) (node (lf 112434676557187076642734132) (lf 990866690986704904) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2214731785) (lf 1335336) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296319140) (lf 138546787287080) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136354006221000) (lf 1004393987374891044) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846250203) (lf 8117513229723985657876) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 9664036880) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 1135043453861691436) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 972882535221231672) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 9002956954059747770404) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044227608610) (lf 918839882200645656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575865442438) (lf 9298059835337991585850) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110016824881924623630630988) (lf 122610311299164) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 97863514685490) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 9003074078436385194076) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 105557411594280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 122606687084582) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 1062924286098735112) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 963869287243235380) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 864790088797028396) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 1098968476817285156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 747687705076613156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832378013) (lf 138548129792016) (lf 14832378013) (lf 14832378013)) (node (lf 33538661785629) (lf 837768492375031860) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547813) (lf 12818645052) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 9002812839971183280166) (lf 3375385) (lf 3375385))) (node (node (lf 100617059360903) (lf 138546787287064) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 9298086860234290741312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399366860) (lf 8117233999950018412552) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3244363) (lf 7969885253729721565240) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 1080962874132037672) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 909801897895477256) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077785) (lf 9002758786880050085908) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966516703378) (lf 927847087293972544) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279136281) (lf 927843783054671916) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043788) (lf 1004421475300212774) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 974959) (lf 801730900605157412) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 131948911853592) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705601592) (lf 981883680853753908) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273269289) (lf 122608834904134) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162407) (lf 972868785957175334) (lf 3162407) (lf 3162407))) (node (node (lf 57727112224777) (lf 1116978477548240924) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241755211) (lf 1135017065582329928) (lf 6241755211) (lf 6241755211)) (node (lf 7584211053) (lf 6272640657369000624136) (lf 7584211053) (lf 7584211053)) (node (lf 3342675) (lf 1062950674377801784) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 1098999263142838332) (lf 90119)) (node (lf 11068532865973856059428) (lf 819740899725983772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 999912930287337614) (lf 119860592590926) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 828737102253850632) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 864780749122306076) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593222676) (lf 13422362664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526426882133) (lf 1004418175557320724) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 909808493555843092) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107210760) (lf 9663873040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 1135020364117164076) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004411580500721714) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7748524313849688014884) (lf 8658067577) (lf 8658067577))) (node (node (lf 105563922071696) (lf 900819985864507416) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217821732469624815622) (lf 119858981978166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 8707755008982864412714) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 8707836095766389784658) (lf 2617319431)) (node (lf 16174669969) (lf 10469670940) (lf 16174669969) (lf 16174669969)) (node (lf 12396716463577138528272) (lf 119861129461846) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 139104933028069) (lf 7969885227341442498568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187977) (lf 100066497314860) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 1135026961187029032) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 891802892548751396) (lf 16644776136) (lf 16644776136)) (node (lf 2072701) (lf 990873288862040084) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 7084387473004291375120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 109962840309806) (lf 33539064504365) (lf 33539064504365)) (node (lf 1089999768121016482) (lf 101162049855544) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3285391) (lf 9002983975657512042532) (lf 3285391) (lf 3285391))) (node (node (lf 12080947362) (lf 1135012667535654936) (lf 12080947362) (lf 12080947362)) (node (lf 57729259986953) (lf 117660227125306) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 1098999263142862940) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 9002920932959310135346) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617462112403) (lf 360488) (lf 100617462112403) (lf 100617462112403)) (node (lf 119861130453138) (lf 12818571324) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712130803) (lf 6567779561946705330196) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 981883680853491756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1004400584578973734) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 765702100633337892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 10469212184) (lf 778273) (lf 778273)) (node (lf 95509714816837451367415836) (lf 864790090139303988) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986815079) (lf 129757338239036) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 7969822193439333613606) (lf 3490073) (lf 3490073))) (node (node (lf 1035927981531652258) (lf 16643981336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509478091) (lf 117660629778496) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449731119) (lf 6125057697579801018376) (lf 7449731119) (lf 7449731119)) (node (lf 3490125) (lf 7969903268128231079992) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1663115) (lf 89619861700624) (lf 1663115) (lf 1663115)) (node (lf 64325524299827) (lf 12214255656) (lf 64325524299827) (lf 64325524299827)) (node (lf 103366625961301253300994070) (lf 1004423672310235144) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943320) (lf 8707628896098669903892) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838675991) (lf 13423108168) (lf 5838675991) (lf 5838675991)) (node (lf 31339638497305) (lf 918839882200645676) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733389981) (lf 91266445205542) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105595) (lf 7305739405685070168100) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 100059182366744) (lf 1564827) (lf 1564827)) (node (lf 12953526433) (lf 117659824472116) (lf 12953526433) (lf 12953526433)) (node (lf 66527500509225) (lf 1099000917913403462) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 1062940778773151782) (lf 3457321) (lf 3457321))) (node (node (lf 10920940896786378424328) (lf 864776894657429532) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1495254456089550922) (lf 136352864600136) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 13577380161132323242088) (lf 7969741112153366380552) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539287) (lf 990900775847247932) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 972886378143219782) (lf 77978150488493595035746308)) (node (lf 11142328850567594852390) (lf 9150422815860589019164) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5302231113) (lf 138552290541646) (lf 5302231113) (lf 5302231113)) (node (lf 68727597867093) (lf 8117396129536604045320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 1116982328255512604) (lf 13892722831) (lf 13892722831)) (node (lf 99517816152213) (lf 963882476215304232) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 1004423673115541524) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 81370840268820) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 918813493921382416) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 138546787287084) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 97863514972210) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 9002902910864219226148) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 1116992771199516696) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 7379562422871689527354) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 990910671653404760) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 990885383489945642) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 990910672257384536) (lf 10134560903)) (node (lf 16107552912) (lf 119857237147676) (lf 16107552912) (lf 16107552912)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 8707809033486695284744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 119857706909740) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1117024657037197352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 972882533879054372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 9003074038853966594068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280084) (lf 109960827043856) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 9298239972726016966702) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 122608834625596) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 1062939679261524004) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 1117002666804314136) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 9298276008120105762874) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823949) (lf 134148204068959) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 1098976173398753330) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014209028) (lf 3375485) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 6863008549520194945170) (lf 900815587817930792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133264076883) (lf 860277697908342792) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 7748371182666264117268) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 12215148598) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 837769590141796396) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 122606687060006) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975708) (lf 8117333094534983532580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 2953117720) (lf 188431) (lf 188431)) (node (lf 516151) (lf 109963242962996) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004413780866187334) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 972868784883204134) (lf 3522845) (lf 3522845))) (node (node (lf 31338833174565) (lf 85764860084252) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206375243915) (lf 136352327729216) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194287) (lf 738665109706276872) (lf 16175194287) (lf 16175194287)) (node (lf 3260753) (lf 7969939296925250109496) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13624500363) (lf 10939924496) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286629) (lf 900822184887795752) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415315) (lf 738671709124853780) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 801722104512135188) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 13825761358) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 12885426220) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510666272924) (lf 1098983323579875366) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105535) (lf 8117396144929766834212) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 5637505048) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 1004423676739420234) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 7305739408983605051434) (lf 3309867) (lf 3309867))) (node (node (lf 90068884532266470469812234) (lf 1116978477548273692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832738507) (lf 9298086866831360507980) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 9002758780282980319240) (lf 1990771) (lf 1990771)) (node (lf 3342681) (lf 972888576092618812) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 8117540281008563880010) (lf 1204363)) (node (lf 11745452175) (lf 105563585773596) (lf 11745452175) (lf 11745452175)) (node (lf 5302198289) (lf 1080983764853276756) (lf 5302198289) (lf 5302198289)) (node (lf 112434676557187077582389300) (lf 891787497708158984) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 102265520603176) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025317) (lf 1135019264605519912) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426767385) (lf 1062972117538930708) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 8117477200926966628372) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 864770297587662864) (lf 10537361547) (lf 10537361547)) (node (lf 1126004372998078634) (lf 16643981356) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 891813887665029176) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 8707773020082839044132) (lf 17249050817) (lf 17249050817))) (node (node (lf 1466531) (lf 12482723864) (lf 1466531) (lf 1466531)) (node (lf 1035945575865450695) (lf 105565599039546) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727060930637) (lf 1062968266563772504) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473723) (lf 7969822200036403380274) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 1098997064119681112) (lf 13355835527)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 136355548954736) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980596) (lf 8707836055084459556872) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 138549404860460) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 900815587817930796) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 105014367158308) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 747687702123823140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 117657408552976) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311925) (lf 7896026217641687826484) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 118760074313788) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 765703200144965670) (lf 3490065) (lf 3490065))) (node (node (lf 88858040197222780681601030) (lf 13825064984) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303624) (lf 112163071557696) (lf 118760746303624) (lf 118760746303624)) (node (lf 1135039063399416036) (lf 6051198663690790535176) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 101162049568824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 109960827576454) (lf 3506557) (lf 109960827576454) (lf 109960827576454)) (node (lf 8929061901273685835922) (lf 864790088797028392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 860288693024784392) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 8707601874500905631764) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 927843788759089210) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 1135007169977434156) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556749) (lf 1004413778718703654) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 801730897652367396) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 109955994943512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 112162266251316) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1004421477447696454) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1098969576328626214) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999399) (lf 900805692213231644) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576194228362) (lf 112163608428616) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040911023) (lf 8117306057544056471560) (lf 16040911023) (lf 16040911023)) (node (lf 3195219) (lf 9002983986652628320312) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13758603409) (lf 98966985670680) (lf 13758603409) (lf 13758603409)) (node (lf 64325255864357) (lf 918839882200645672) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1004396185324437524) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 7453313349478921994260) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48929945346057) (lf 688195) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297269) (lf 109956800512044) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 909820589593149482) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 891802890870947876) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 819754091852234776) (lf 2214830097) (lf 2214830097)) (node (lf 1671368) (lf 9298023804341949300790) (lf 1671368) (lf 1671368)) (node (lf 7315742795) (lf 1062972121162809418) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 828755796904312874) (lf 3408175) (lf 3408175))) (node (node (lf 1053944579064422562) (lf 6715425576528734748700) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1941709) (lf 119860458373196) (lf 1941709) (lf 1941709)) (node (lf 16577896691) (lf 7969759126551875895304) (lf 16577896691) (lf 16577896691)) (node (lf 3490139) (lf 115455700910140) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 1098997064119550012) (lf 155653)) (node (lf 59926403964965) (lf 8855247889082935050268) (lf 59926403964965) (lf 59926403964965)) (node (lf 113813078204559) (lf 9298239989218691383372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 801715507442368520) (lf 16577880243) (lf 16577880243))) (node (node (lf 13691486352) (lf 810737553593761820) (lf 13691486352) (lf 13691486352)) (node (lf 64324987297813) (lf 1135012667535654952) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 8707691946493453205524) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48932092846089) (lf 16912769148) (lf 48932092846089) (lf 48932092846089)) (node (lf 136352328261814) (lf 13690830892) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827023) (lf 93465468461098) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 90166933291044) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 12080021528) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 113261912113206) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 990907373118521426) (lf 15906726091) (lf 15906726091)) (node (lf 3326259) (lf 93465468174378) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 1062960569982451786) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 112160655638556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583899665) (lf 1117024657037197396) (lf 7583899665) (lf 7583899665)) (node (lf 139104933028083) (lf 74773770502152) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 131952334995496) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1098979476296319124) (lf 14362001448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564376776) (lf 860288694903832612) (lf 14564376776) (lf 14564376776)) (node (lf 16846250171) (lf 8117540251321749930004) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 1134986279256424464) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 6715425586424339398702) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 1004421476508172344) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 8117540260117842952228) (lf 3187075) (lf 3187075))) (node (node (lf 88255274378863047984037892) (lf 12885426200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9298077849736501100602) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630956) (lf 1062970465587028060) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 1062947375842558002) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1099008059235991656) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 109955994976296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 105014769737770) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 1098953083654569992) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 981883685752750132) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 918833285130780716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860280998456541222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 8707610890496253411364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832345237) (lf 85764591550488) (lf 14832345237) (lf 14832345237)) (node (lf 68723570810925) (lf 102266661453876) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876133) (lf 6980100156) (lf 1876133) (lf 1876133)) (node (lf 3408153) (lf 828753594928267302) (lf 3408153) (lf 3408153))) (node (node (lf 127005875364007) (lf 14362001432) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 12885590080) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 666607518621007880) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 8117459206319666413624) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1171595) (lf 3441023) (lf 1171595) (lf 1171595)) (node (lf 64325255864371) (lf 1135006070465789992) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 945830694914506760) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 6789167512429386874900) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12080873621) (lf 12886237248) (lf 12080873621) (lf 12080873621)) (node (lf 35737953542185) (lf 102260219002924) (lf 35737953542185) (lf 35737953542185)) (node (lf 12839352759550854397980) (lf 990896932522786854) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 974943) (lf 8707664933691781955620) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 136347495235608) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 12080283700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642313) (lf 1062958370959122502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 8707836071577133973542) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999369) (lf 1134992876326158364) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497035) (lf 117661166649416) (lf 7315497035) (lf 7315497035)) (node (lf 7584211049) (lf 6567788562548890320904) (lf 7584211049) (lf 7584211049)) (node (lf 3359063) (lf 1098979471933636664) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 129749620686908) (lf 155655)) (node (lf 1351139265865949226) (lf 7084387479601361141788) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1071978770998050958) (lf 9298140911126400680014) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 7305739390291907379208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 1080973869248479272) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 972882532805312532) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410180837560) (lf 945837291111677972) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84628054252200188107194376) (lf 1116971880478343184) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665754) (lf 117653516222508) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 972882534818578482) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 8117459195324550135844) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 918834384642424856) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 136351656640566) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1098993765584724050) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 909820590197129258) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 9002984000946279481426) (lf 4764803079)) (node (lf 16174817425) (lf 1080949679992766492) (lf 16174817425) (lf 16174817425)) (node (lf 1513271052682756112) (lf 131955757547606) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 139104933028021) (lf 8707754990291166740488) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 102265520603180) (lf 1319057) (lf 1319057)) (node (lf 31339772796967) (lf 16107044904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1004411579561197604) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 8707854076080038838292) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 9297996761853464100880) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 11677630510) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 990882084955062308) (lf 3318163) (lf 3318163))) (node (node (lf 15302172834) (lf 963880277192015896) (lf 15302172834) (lf 15302172834)) (node (lf 7047159881) (lf 119859250413626) (lf 7047159881) (lf 7047159881)) (node (lf 132507057873101) (lf 1099000919389798492) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 8117540267814424346674) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 40134926082057) (lf 40134926082057)) (node (lf 133602945179827) (lf 131948911886376) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055269986450) (lf 122608834625599) (lf 133055269986450) (lf 133055269986450)) (node (lf 16712130791) (lf 6789140490831622602772) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 1135006070465912884) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 12080021548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 860288695038050342) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 7305676355290286866468) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 1080949679992307736) (lf 221207) (lf 221207)) (node (lf 95509714830349899516968988) (lf 7896071253637961613364) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047274567) (lf 134148203995196) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 8117396146029278461990) (lf 3522841) (lf 3522841))) (node (node (lf 1035923583015338118) (lf 16912449560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455051) (lf 119859653066816) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 6272631650169745866760) (lf 16175194347) (lf 16175194347)) (node (lf 3178833) (lf 8117477220718175928376) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11476787339) (lf 810737552788455440) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 1116992771199516712) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 105012488110088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 9002776801278559600660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 13691543628) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 927847081589604396) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 7453313358275015016484) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 102258474057752) (lf 1826971) (lf 1826971)) (node (lf 17248559289) (lf 119858847760436) (lf 17248559289) (lf 17248559289)) (node (lf 108807751488355205487820872) (lf 945866978798223434) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522857) (lf 1098969576328986662) (lf 3522857) (lf 3522857))) (node (node (lf 1400875) (lf 900805692213264412) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 138551887888456) (lf 14832738507) (lf 14832738507)) (node (lf 16175194349) (lf 8117315064743311228936) (lf 16175194349) (lf 16175194349)) (node (lf 3178841) (lf 108858631045180) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 8707854103567829532742) (lf 1138823)) (node (lf 11142328850567594852366) (lf 9297996768450533867548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948877) (lf 14362001492) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867061) (lf 828737105206640648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 13690830888) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526426865737) (lf 81370840555540) (lf 66526426865737) (lf 66526426865737)) (node (lf 8255135803) (lf 1062930883168141332) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 9664004112) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 14362001452) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1062947375842844722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 7748542328248197529636) (lf 8657969217) (lf 8657969217))) (node (node (lf 1351843) (lf 1135007169977434136) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 7527136375461634375738) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 118754235899992) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 8707854088174666743850) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 8707854113463434182744) (lf 11208302727)) (node (lf 131954281660560) (lf 131951865233436) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618231379) (lf 136354072559706) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 9002956938666584981512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 1335340) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 1135039055815114792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 972867685841567780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 6272640672762163413028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10478164998020239958042) (lf 112159850332176) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570860061) (lf 6863008549512073887796) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 111057050353724) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 1098968476817358884) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1135017065582231576) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 109964048269376) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091597) (lf 134155384815720) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 9003074055346641010738) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499207) (lf 3391869) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273753084066) (lf 11677319208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610195) (lf 738665112055087112) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 7969732111551181389844) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 1080963977066709046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 864791188308672556) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718605901) (lf 891817740720455718) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910172) (lf 765702103586127908) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778263) (lf 98959536488472) (lf 778263) (lf 778263)) (node (lf 516143) (lf 8855337974269622157364) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 990883183661121574) (lf 3440927) (lf 3440927))) (node (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 138551351017536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 7305649318299359805448) (lf 16040943823) (lf 16040943823)) (node (lf 3293521) (lf 8117540271112959230008) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10537279627) (lf 1134996725959720976) (lf 10537279627) (lf 10537279627)) (node (lf 33538930286613) (lf 12482723880) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 1004392886789505044) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955257345633878072) (lf 9002812830075578630164) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 117653516222499) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023577) (lf 1116998268757737516) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 1099000915765919782) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 828752498369429540) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 360472) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 9298239976024551850036) (lf 680003) (lf 680003)) (node (lf 108807751488355205487591464) (lf 111057654505546) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391789) (lf 7453313361573549899818) (lf 3391789) (lf 3391789))) (node (node (lf 129205167055019) (lf 1134992876326191132) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906480331) (lf 981896874993287244) (lf 15906480331) (lf 15906480331)) (node (lf 7852679251) (lf 6789167505832317108232) (lf 7852679251) (lf 7852679251)) (node (lf 3391835) (lf 111057654333500) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 972888577166475338) (lf 1335435)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 1135026961187029076) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582258228) (lf 909801896486076424) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13892968591) (lf 109955995164712) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025301) (lf 13825065000) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601495457864) (lf 1098959680724262932) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980598971) (lf 909808495569223700) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 900799095143497744) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078618) (lf 16912449580) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1004411580903374904) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 9002920925262728740900) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 963883583378350214) (lf 9150449853951027707962) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68727060930605) (lf 1098997069152944216) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 9002839868166017318962) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3342709) (lf 9003074076237361938520) (lf 11208417415)) (node (lf 32439284441139) (lf 98959536521256) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 138554572243056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 9002983960264349253640) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 11677319212) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 90166933577764) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 7305658340891777351716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832345243) (lf 119856431841296) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 100067638165556) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 118753631862844) (lf 1941733) (lf 1941733)) (node (lf 3178773) (lf 765703203097755686) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 688152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 6789068426640514777096) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342663) (lf 1062950674377441336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13422895238) (lf 3539325) (lf 13422895238) (lf 13422895238)) (node (lf 1482805) (lf 900818886352863272) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 74773166522376) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 9002749779680795328532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703378) (lf 12483584058) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524816023607) (lf 864793387331960876) (lf 66524816023607) (lf 66524816023607)) (node (lf 51132995575837) (lf 945860936248999974) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056887) (lf 7453286336677250744356) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 112155286634520) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 8855355988668131672116) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 990900776048754758) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 8117459196424061763622) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241161) (lf 85767544438812) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995018) (lf 113263120072776) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16040714415) (lf 738665112659066888) (lf 16040714415) (lf 16040714415)) (node (lf 3227987) (lf 990893080071340088) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10470162570) (lf 100066497314840) (lf 10470162570) (lf 10470162570)) (node (lf 64325255864341) (lf 105558753935400) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571270) (lf 1004400583371014164) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283577) (lf 7748461254658811691028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 14362632278) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184567) (lf 13422362668) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 972882534281707562) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 909817289648865316) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 864790088797028376) (lf 4362346525) (lf 4362346525)) (node (lf 15302492360) (lf 7896107283534492270646) (lf 15302492360) (lf 15302492360)) (node (lf 7315742763) (lf 1098989367538212938) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 8707691958588081111082) (lf 3440943) (lf 3440943))) (node (node (lf 1053937981793255562) (lf 6862999529118679597084) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15906611405) (lf 131955086458956) (lf 15906611405) (lf 15906611405)) (node (lf 16846332147) (lf 765686710423339016) (lf 16846332147) (lf 16846332147)) (node (lf 3178845) (lf 1098993765584617532) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 120953259130940) (lf 286725)) (node (lf 59927477723179) (lf 9297969746852769595420) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 13825114190) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 8707664918298619166728) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 918844280247222312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 909808494965243924) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 9002839851673342902292) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107210772) (lf 1135039058432458864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136352328261812) (lf 1135019264605519916) (lf 136352328261812) (lf 136352328261812)) (node (lf 843877) (lf 1062942977796333610) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 1062939679261163556) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329821) (lf 1080962874132037656) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 12214501430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 115455701016658) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 1062942977796046890) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 1098989367538286666) (lf 2483200005)) (node (lf 12953444497) (lf 113260167282716) (lf 12953444497) (lf 12953444497)) (node (lf 1513271052682756168) (lf 1135039055815114836) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 136905641320629) (lf 1062924286098374664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187983) (lf 138549404860456) (lf 1187983) (lf 1187983)) (node (lf 1098977826827436180) (lf 1135024762163740712) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16644776150) (lf 105014366797860) (lf 16644776150) (lf 16644776150)) (node (lf 16846119099) (lf 8707836061681529323540) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 98965710602256) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 98967723868206) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1004423675531460664) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 972867686445547556) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 1080969471201902616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 9298086856935755857978) (lf 7047028807) (lf 7047028807)) (node (lf 110016382146554406048989228) (lf 1062972122370768988) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 1098976173398392882) (lf 3408193) (lf 3408193)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 92487031319406406267060242) (lf 112155286667304) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605092909203) (lf 105015306608690) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 98961684070444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1004396186532397094) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 9002758795676143108132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489084564) (lf 85764859985944) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 14966128700) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 7305739406784581795878) (lf 3424537) (lf 3424537))) (node (node (lf 127005338427527) (lf 14630469656) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385788735498) (lf 1116998268757901376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 8707529810309797806088) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 891813888269008952) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 33538661834789) (lf 864791188308672552) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 972852292678778888) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 765693304540315668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 12482723884) (lf 35737953542169) (lf 35737953542169)) (node (lf 12839492372788972978204) (lf 1004423674323501094) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 909407) (lf 9002812838871671652388) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 138546786926616) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601568) (lf 1080962874132299828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 1062972120894373958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 990883184466690086) (lf 3309863) (lf 3309863))) (node (node (lf 10920940896786378440740) (lf 810733698323677212) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59929625469003) (lf 119860189937736) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584194665) (lf 6789149491433807593480) (lf 7584194665) (lf 7584194665)) (node (lf 3424599) (lf 9003074058645175894072) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3228003) (lf 134148204068924) (lf 155659)) (node (lf 1351139265865949220) (lf 7379535384781250838556) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1071978770998018190) (lf 131955220676686) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 7453313342881852227592) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 1117002666804314152) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426882121) (lf 972858889748545556) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 972858889278554132) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 85771570872336) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 688172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843843) (lf 972875382422962226) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 891802893152731172) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 12214255640) (lf 319523) (lf 319523)) (node (lf 127007486189767) (lf 9150666024534118629430) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 8117540263416377835562) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 9003002015344788996178) (lf 4765048839)) (node (lf 12886327440) (lf 1134992876326518812) (lf 12886327440) (lf 12886327440)) (node (lf 1513271052682723344) (lf 136353804124246) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 136905641205941) (lf 9002902895471056437256) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 105564055535660) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 16643981352) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 909817291058266148) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 9003001981259928535060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 119858445107246) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 1062972119954849848) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8707854084876131860516) (lf 3350935) (lf 3350935))) (node (node (lf 125356406513826) (lf 13422362648) (lf 125356406513826) (lf 125356406513826)) (node (lf 5973286921) (lf 136351925076026) (lf 5973286921) (lf 5973286921)) (node (lf 139104127639757) (lf 129749620686943) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 9002983983354093436978) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816485367955) (lf 136347495268392) (lf 102816485367955) (lf 102816485367955)) (node (lf 133055538421906) (lf 120959097626716) (lf 133055538421906) (lf 133055538421906)) (node (lf 16712130775) (lf 738671706776043540) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190542357) (lf 837769597188259894) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 1080962874132037676) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 1004403883113906214) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345131228) (lf 7453250307880231714852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 1116978477548142616) (lf 221199) (lf 221199)) (node (lf 532543) (lf 105565196386356) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 134155384815676) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 828753597881057318) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 1117024657037197336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 9298140903429819285568) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 6567779555349635563528) (lf 16175194343) (lf 16175194343)) (node (lf 3211601) (lf 909828286778523704) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11476885643) (lf 819744752043212816) (lf 11476885643) (lf 11476885643)) (node (lf 64324987412517) (lf 1135007169977434152) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 1062924286098661384) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 801722101559345172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 1080976068271767619) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119897) (lf 105558753935404) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053652125) (lf 1062940778773078054) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 7748461263454904713252) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 105557411594264) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 131953475846196) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205487820840) (lf 972888576562495562) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 9002812842170206535722) (lf 3162411) (lf 3162411))) (node (node (lf 32438747504683) (lf 85767544471580) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480331) (lf 9298276015816687157320) (lf 15906480331) (lf 15906480331)) (node (lf 17248952557) (lf 747672311913824264) (lf 17248952557) (lf 17248952557)) (node (lf 3227993) (lf 1062958370958917692) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 9003002008747719229510) (lf 1204359)) (node (lf 11142328850567594819598) (lf 7379562406379015110684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231057) (lf 1135024762163740756) (lf 5302231057) (lf 5302231057)) (node (lf 66528305913909) (lf 8707691939896383438856) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 10939105320) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 1080976068271767592) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972287513) (lf 122605479460884) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980599027) (lf 1098959680723976212) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 810727101253910544) (lf 6107389979) (lf 6107389979)) (node (lf 138001260044443) (lf 14630469676) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 1098983324385181746) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 8117477209723059650596) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 864793387331960856) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 7600923351756606799930) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712109) (lf 122610042863704) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391803) (lf 1062942977796407338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 9003002018643323879512) (lf 13355786375)) (node (lf 131954281660560) (lf 136349911810076) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227757764691) (lf 138553095848026) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982863540) (lf 8117540244724680163336) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10134659219) (lf 131952334995500) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1135043453861691432) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 990882084351082532) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 6567788577942053109796) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164998020239958036) (lf 113259361976336) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 35738221977645) (lf 7084369478396991160372) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 122609103093820) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 9003074047650059616292) (lf 3326217) (lf 3326217))) (node (node (lf 30239724199943) (lf 13690830872) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512009) (lf 9150485886046581620800) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590605) (lf 1099008059235991647) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 972878680487854136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9664798854) (lf 3416479) (lf 9664798854) (lf 9664798854)) (node (lf 8929043885775664726162) (lf 819754091852234792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 860278797419986952) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 8117306064141126238228) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 1135007172595253302) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 12214255660) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398229021) (lf 1004411579695415334) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 8707628904894762926116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 516111) (lf 100059182333976) (lf 516111) (lf 516111)) (node (lf 1581247) (lf 9298059832039456702516) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 1004418178912763974) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 91266444918822) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 837755296490520604) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 9150666030031676768320) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 7453223270889304653832) (lf 16040943791) (lf 16040943791)) (node (lf 3342673) (lf 972878681561825336) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13758505099) (lf 89620666875928) (lf 13758505099) (lf 13758505099)) (node (lf 64325524332597) (lf 1135009369000722472) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441649815) (lf 860278798225293332) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 828743699323617300) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14429905047) (lf 117653516222531) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 1135012667535654956) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297830044) (lf 1004403883382341674) (lf 138553297830044) (lf 138553297830044)) (node (lf 2056431) (lf 8707691955289546227748) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 136347495268376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369609417) (lf 105565330604086) (lf 15369609417) (lf 15369609417)) (node (lf 108807751488355205353373736) (lf 122609103339594) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457325) (lf 7969822195638356869162) (lf 3457325) (lf 3457325))) (node (node (lf 129204361715851) (lf 6641611578635998052380) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906611405) (lf 13690896460) (lf 15906611405) (lf 15906611405)) (node (lf 7852679219) (lf 765686707470549000) (lf 7852679219) (lf 7852679219)) (node (lf 3440987) (lf 972892974139195452) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 990902975675990090) (lf 1335443)) (node (lf 11745419407) (lf 9298023790048298139676) (lf 11745419407) (lf 11745419407)) (node (lf 7583932489) (lf 16107044948) (lf 7583932489) (lf 7583932489)) (node (lf 112434528969722038816768052) (lf 945830694041911304) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7600842263877932630150) (lf 112161125400616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322458773) (lf 688168) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691760790363645214744) (lf 1099000914557960212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16846315739) (lf 9002920916466635718676) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 79170474704912) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998013082) (lf 1117024657037197356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 1004413779926663224) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 7969939285930133831716) (lf 17249018049) (lf 17249018049))) (node (node (lf 29140078370853) (lf 1135009369000722456) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 9298023806540972556346) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129722466349) (lf 1098997064119607384) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178813) (lf 972875381952970802) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 1062970465587101788) (lf 13355901063)) (node (lf 63225610018867) (lf 100059182366760) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438020455122562727954) (lf 138555109113976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 990866691792273416) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 819754091852234796) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 1062954526426628132) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 7969741127546529169444) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805813397) (lf 131951059927056) (lf 10805813397) (lf 10805813397)) (node (lf 68723839311917) (lf 9297978767246163886132) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676901) (lf 120952655151164) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8707628905994274553894) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120682653817520134) (lf 131948912214040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918146) (lf 9298077853035035983936) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063399416012) (lf 666607515668217864) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162443) (lf 1098979471933276216) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13422952585) (lf 3359103) (lf 13422952585) (lf 13422952585)) (node (lf 33538930286643) (lf 98961684070440) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672078421) (lf 891787499385962504) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 6789149498030877360148) (lf 2039929) (lf 2039929))) (node (node (lf 10470203538) (lf 1080966176089964602) (lf 10470203538) (lf 10470203538)) (node (lf 31339772715033) (lf 900822184887795756) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718556701) (lf 1004418176765280294) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 7969795170742057713700) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 5637472280) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 9298077846437966217268) (lf 1581121) (lf 1581121)) (node (lf 1108016365720617126) (lf 1004423676470984774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309861) (lf 8707755006783841157158) (lf 3309861) (lf 3309861))) (node (node (lf 31338833158153) (lf 10469310492) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212746) (lf 8855365006862502707272) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8855513644349823500462) (lf 8707601867903835865096) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277139) (lf 8707854095871248138296) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112160656195722) (lf 1335320) (lf 112160656195722) (lf 112160656195722)) (node (lf 33538661720085) (lf 12885426216) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 828743701672427540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 7969822183543728963604) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 48929945329673) (lf 14631067738) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184565) (lf 1080973869248479276) (lf 136902151184565) (lf 136902151184565)) (node (lf 778319) (lf 972870984376451114) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 945846087204700196) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 900818886352863256) (lf 2214797329) (lf 2214797329)) (node (lf 1867976) (lf 109963377180726) (lf 1867976) (lf 1867976)) (node (lf 7181262891) (lf 1099000918181838922) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 891806189405831210) (lf 3457327) (lf 3457327))) (node (node (lf 1053944578863022218) (lf 7084360458003596869660) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1695823) (lf 136353133035596) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 8707628889501600137224) (lf 16443662547) (lf 16443662547)) (node (lf 3195229) (lf 990910671452045372) (lf 3195229) (lf 3195229)))))))
set_option maxRecDepth 524288 in
private def p31204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122e24c848b138944fe2e785cd0a5544f608c8020908b211c422513ba27644f44ac82dd12ad44f617a82e314cd44ee17b82e105e6262289bc545035944ce305913696f32de489951398a06195c1c98482a26f031c226431d86b20c7289ac03500ad2de65bc82f105b629b25bcca8305be2de2899c99312ca0b644d45131817a113a897c0df225b005c02b512b8a06129a894c035039d449e2808503089144962ad85570e0d090e0c98242a24302f4226511fa23e4482891c69d063944867fc83b908ae3ffa88fc46108b604bc1dc8ff6a1171c64845511d8e360dba88dc53f0359446640f8735900e1cd288bc089042d0c7e1ac831ea22b0d6434e831ea227164403981fe8383063c01581c0a223176c2eb852aa21f126c5f2510d892612445f5510b9bea399407f8f76a2131bd4375868aa20f1c3435d506986e615fc834819100c607ca71ac0b3004e0a1422e90a72142035a3a0c8070e8138c6718846508b638d2718ce3108ba3902354c51f0a421aa282dc55d20b5441637d86f7038e0892881c71b0da944062e4835501120852417c85510ae20ba87fc70f06c906be0ca829f035d1c9e29a80250e4d43f629a86b10b5143ee87187170e0d43e62828503074543de07f846301ad43d603181f08f03213c3c050f3a1e616742cf8c00a1e72c142cd8b1ca1e3031c22842b386a60aca877c03b013a0e8a876c2b720b543ae03583d8a1d3047c08d83d8a1cf140c2e18021023205da872c7a50ef321843bc474f90ae1d3a871c6990d2e14aa870c5890bbd07360cb81cca1bf01ac1ed505b832e416a86ec69b09da1b52861c5c9036a085a206c505013a103285ec06b07b942e61a981b50b92085c0a982b4a167421c010430d8d2a045c18650af86b21a94845c5cd0e0d3f5628083590d4e1c1a7e9c60b018e095a478c5fb0a56193431c48278a66069a40cc553005e0e2a3f1c1d50ec7413c399c04f0e531d644288732834b06947eb4727831a0a0410481a8834b42e470885451de2078c3f187271f9615047ed852d0a7a3f642bd81a5209e1d6c7db87290d62209c392c3e50b51069629e8fd92172384440c8f4b0056153c2a28ef103c606343f1851d0a3208148578f77034a07f43ab82110e4a1d8c0de4819a17238442a28ef103c61f8c296853d1fb22064827875b0e52209c3938fcb0a823f6c861857b0bce169240cc51d0a320814857908b1eed1a3634e87068d131a3437686888fc7009485e472780d615047ed85190e4e0dd47e9853d1fb20fc41ee84b7097e3f5435783e90bce23c4477872f8e321b3a393d0b91c2214b42a2853d1de23f640f183f110321d8439787e30e4d2066859904e8e4f179c85c8e110762146403583db07fe0f7425685411fb614b428e87590e4e1f3c40c85710a1a15342a78fc31e96010401080af21ba0fa47ea84b71fa610fc22e8e7f028a020a86ec42b21b7028404050d9a1821d6a86bc1dd1e9543560f1904ea1a71454411884f101543461db837aa19f15ec2d350cd81760082865c0ab010143260c68281040606a285cd0b9218f02ac02b50b99f6e00d47a5818f0a823f6c29685451de2075c140853d1fb242e410481a2a18b01f409c813f02ed430e3588fb6a18320fc41350bf8bc208ca0d2c18f0a5a151429e8ef11fb2075c85981a4a17b151477850b9806e3f0c01a8f4b03ae14b41d390b8a1771ac431050b98eb21c9c40c80371f86153485bc5e70ae142d67ec90b384123eda858c65b01ee0b22857c20500d23dda856c51b21570fe41c050a988ba02cc06c50a78a720a140d450a58cb603dc24050a381b242863ae873f905a1cfa84fc0eb0c8a042c339909d8e962024425509b86a603a432382b50ce642663c588611081425e34d84c6a12b01a403e506b87ca41aa849d08701b942462bd83e70b51423e2c8807307b54206352831a800f001c0029080a11b01a4845c21903f9422606e801b210e02b403e5087817202dc0bb50858f02213c41b5077a0ee1d8a206c5dd0819104628285dd08213b3e1038ed28db33b3c1038efc8daf1b5c37586d8a10700fc010505383360a5c829506b8012000c83550818bee090a83fc50508191eee40387baa0fb086411947bf909e1efa3d9c7250f6541ee00380010a9e06f283cc545070141de42788168edf213c3b750758f6a1f023efc007000615f40f8472b8e561f7a839c009000241c62a68388a0df0fdc1c0506d8e4e20623dac7270f6941ae2bd83c28357065414c81aaa0d30f0c3b9c72d0ee5419e3df884f10451d964288764a0cb15041c05063832a06aa3e3c0bb01c51cb639687c6835b06540d64783909e1d8a3b8c783107e1dc20d8c195036141862a785728b8703c407a80208b7f170c28c85bea0bf03cc0778020a0bb1a6c08f84c6a0b701040e741578a020f24206414f82ae053c349830f0d7a1e54430885286cf0d3c1b3463d851e02ec12b46378c7a146c31b5059a0b2416c17782d71311416e82c8b7905aa26a282cc2e905a20b9c4c9505786562e62829c0bb0c02095a828c11b023e0f72827c18d0349097e12f904f20a63c241308fa684bf414413b825f04e63b9a82ac6f30dd6047418e505384ca09ec76d504fa09e4146828826b05023b62828cef904ce3e72827cee91f3209bc7df504d88322fc2825c421082624da824c41f082a2f72823c3f10701) (ReplayFast.packedGroup 6 0x4112887c6630cd23f9a886c49309323052247d10d139626bc24789c4a21b44348878c2ea3d3167436051e781ee12128f2c6450cdd030606280c102ed478e0c0833b0e1e0b9c1b251e19282105c60851df86b204740bb519d813617448ce51dd823a0c7a8edc11f079e13228d4c1fd0baa46a28eccc3b1282107460851d78bba027420751c381da470a8eac2930361474e03491d28eef1ddc10651d38b0e07f28e7d1cf1281474608e9122a39f30ec2118bfea39b180431c51cba38204a48b3831ea39300ac0df51c78d221af2880c6f50caa196c89084c6861b08f418647898f1221723c9c0bb04a51dee07b84828dd31e4c374414f83de053a187c1ef22021dec18751c5823a051a8e1c649056547061e88127099146fe1e491bc8e8b46e408541318e8a04c28dec6eb0dde13248ddc16920fd1e5e3a981348ef71e5c3bd51b98e8e056a8dbc7530d7546d60b484c8a36741b440651b1812617441c6840ea2e345c41b451afa10e03828d6d09b004146ae84d8056a353164483f51a78e3216d48cd51578d36455a8d2c5b50be1468e82d83baa34314642928638a33f150c0d8516783fa07e42c89166a33b0e44207519b8daa1bdc2f85199886a12c28cbc367026a46563a887ac8237046408d8020a32717fc8905191823a44528c7c5410c71463637686f50da9462e32987068c0b181438342158b9608528c4c573230f41b43ac518582260c9c09a515f8682457a8c1c6f7063d46060898693061d45fe2c381faa2fb15041bf517b8e1e0d9c35e917990721e9a8bbc8130fce11ba8bac11f22ad45ce8368824a2e34324085516fa0be0b2a8b6c6a7099545ae32480ed08dd45a628d8256a2cf04a426447538ea621728b2c38f0a55458e01a81cca2c303ac085515f8e1e0d9a8aec53f0361456e08f84c8a2b315741d044b5822a136434884b4a2af0f242645155a1b216a28a9c3c90819053e34986bd029e214c3bc8214a2870f2489dc1290d4e132288bc38d081543fe0678132a1ef0e3420786fd090543d62e985f08eef1ddc3d541578126055a41ac06b01051d3e3d788348e8b1d3c3a250c98e961eb2259c1150d2210d425950a78b96085a84fc6910965426e018803302ed42362e8840ea11701f4838c01500ad41a641685149c6b17442f84b79871a120a433c0c70c1609623f1c0250fc52196249909e90c7008c87b486185c6426a42fc4fb228507d61ae81f490af1a64845485580c641a2428c355222d213e89d8b78908f0d3c87f483f831a38d2419c57f21e9209e1b890709013009c85348078a7243223fdc18d104d1ec60cc908c834306340d04369869e0da210ac355042907ce0c881f283e306440f843c786e60f1a1c2c37107090e2e1b8838a856b0d4c15a41bf831e06fa0dec18f037906ee0c781ba842f0d5410b43c386e60f0a158c3530561084e1aa8212834f06340d341a3831a068a0d4c18d0351091e0c98246848b064c1224241832609021b2c34f06c90d8e1a7836286c30d3c1b0443d86ea10f21c3c371070d0e261b8838888730dd421c444186ea110221dc375087512d627d84b4896313ec25847af8f621eba3c9c7b10f251e263d887888edb1ec43b6474d8f621d323a8c8090ea11f2e40487ca8f4720243fd473b90121cea3a5c8090e951d863d187608e6f1e8c39b47858f461e12402c80710091f5640387d48fc3201c3f04831906620c23bfc8330efd1dde41987768ed720cc3b54787908e1e1a3f3c8470fcd20e642b88548feb215c3fa479790ae1e5a3bac8570ee9204643088108fcb21843f2479590c21e523c5c8610f1520b64168838900720b440147f1905a1fc23d0c82d0f41200641f88008fa320fc3e847c3907e1f0a3e7c8510f9d202e427880a8027213c00947d9909e1f62374c8670dd1205643186e890272194374481190be1ba228ac8110a29203e4078514901b203428a480b901614523aac8150a291c8e409851482b71d540ad40138e46004a187c351061d12ce27d84b288db13f4236446b89fa11aa237c4fd08dd413620f904c87830dcc1e043c586e60f121dfc373077d10fe1ba843ea29f06648a7514186b2450284bc501212d44761ab911ca253065c894512386b2448a876c55d21d9441604c9104a1e3182c878430d86a20c3240cc371103142061ac9080a0bb13b482e422586ba08920fcc19903f107f60cc81fc83f706640fd44c38a02130a31ec19b0c79102e282840a88131414204440f8a0a103a163c35b058d0b2e1ad82ca859b0d6c166432186b20c8218dc35906350c661ac8318839f065c0e741cb832e072a0e8c19703a107fe0cc81fe84a7066c12942578336095a0e4c1970391121628184848907140c24144818a061202162c35b05890b261ad82c884b7066c12d42558336095212cc19b04b108060cc820088fb140c23e447f8a0611fa1b7c35706dd055e2e881568997140426544c78a02131a262c5010989132628084c8a227066488941af8a8606ba852c50321493f4e0cd8fd2a1630d6c8584747908e1d1a3b4c8470ed145460238dd08fd320243f4478d908e1e328a7c21b00da07f28a6c741107541be29e906ea29716ac2d8852aa29301042ae83a2a28f066c34e869704b5025604c80950041451689f85f08ea71ec43a95143822e1a5421a84b2a2831a7418d41f583ea0c6a251c5030945)) (q (ReplayFast.packedGroup 6 0x1d5255ccad3157206d45205279817a037a59bc519166b149431949fb86b20d6c1ab8b35166e0c9c4fd527787c2020a93ac35906b6180414a8254a4e71e0c0de527186b20d6c1498792a4df006c040526d8afa169a935c05924d300540405267803601fa932c35906b61804148825498db09940ea80ab18d942ee22e85f52175498e332861e8b530fd42d45221876215340169220a4ab068c86cd0d90b4d41d6016907484cb09941fd87050de617c492a52618a9a179c1d38570a4bf013c88c8570a4bb1ecc1c4525b87760dfa83ac401071141ce1858770a0d71004835907520e549662a68570a2e714bc2a683a70bce15c48b985a6a4af41d41e1525586ba0d5c11852538bfe14aa928c27b034d46268c481ac82b71e340ad524f816a004a926c53b0c6614942dc524b86b20d6c924c0bb04b5491e84e8106a47f161486f52358a4a18d2917c01701c1489e1ac835b06ba072400b825b0a42072a910c827009e10742b8521b86b20d742c8807304010996132835b06ba0e048c4c51703951f863f0843ca30f009413787fa99db0f942d34ce9a36615ca672d1870ae133762be880a998b33145fc4cd98afe0f0a662cbff092626da431c0b104e233148a68862998b14c41388cc499ab1cac3dc4cd18a6646243fd4cc9892624ea394c729209d33162fb92128fc31f843af4ca1a0962f7420b893298ef0d6c1ae8c578aba01040e848ef804e09e407e921a8b53161485e426591de339413285a907d233b4602c53d070116a6132838104ca419447786fb0e0a1bcc29e8ce90be233b436785e719a23012132d22519420f841fd8ced0a6e488466882650f7e208c66285a884cb4894650826507f633b4910816b11de1bec1f884c919b2009462b800307c233946648c7707860f1420084af19aa33741db9131243b146c1bf426584ca0fec6764cf3876e0dfa132c8ef19ca4894650826504ba0fc466c8cd119c2331691482051989338629b81a921b24242668c8ef19ca1ad46684c25802a01fa477c3f90e0a05d4379870120ca0e048378cf30a320dec6768ce90be2179c47783e519b2437c85e840f096e0ed466e8ce10d0611543318c2491df41bc67683f919d2179c910906519e648bc38286f30be20dec1c0852d244e4894650818d04ca097447785a7104620ac40587610a9a068c66a81e3243933362a68384999333246668cf3246a14f467692210a3211946729227247e33a43ad90c108ba33749128ca10a72179c2d383e107ca336491cc4b7217948d66648ccd19e6119491c4ccd999248d49128ca1004e099412e86fb02d633349218ce50a8248fc3af874101aa134c82384c9138d49162389241806e0e8291dc0630afe0f12666ccc9199a33842309244999b33341ad83570cfe0c12666cccd01fa040462b920b19c1332691a923b19ca48fc3ae882d04ca09749128ca1004e1d7c3a080d9248233249218cf299933324132825d245e18841a08cd0a48348949208ca0a47748d49128ca1004e099412e923f24761d7a91fd2251942009c91f92418a6633a291fd2251942099412e9227035148ee3a0923a99933324668523ba4760362909c66308c6187a664d23f2426332291fd23319ba49046799225194233a4299826504ba489c91f802703521d7c3a09235248e036422d9244a48f4904679923f025e491667292438a8242aa920d225194233a4299826504ba489c91f802703521d74416875f0e82032c1ac83570c1e48bc153923319ba42a422e8621066a2b7291fcc7704ca48fc1478cc92426334291fcccd244a328467481e1244e0d5c5215227a44e334291ec3fb070148ee0978cd0a47342ac67252378bfe18ca917c5f7245e332291ac0b301623374664923386b20d6c918c0c70c16096a917c35906b617cc2fa825b018e3372910c57d24423312909d227242548b61fd837c8ee3000c00281f30ee20912913d225194208241019226a4270d641ab8add2452484a915c543035948a61ac835d2429489e676917f1989489638286f306ba0d5c118911b0be145fe1ac835d22fd488e3008254a4430d641ae85790af608040398cd8a43f0514071521d876e315a90dc0d721421fea1c5c3ab0a9a00b41c55219804e035c85081a6a42f11c4890520d817a0382905c541157f0ee41bf4265957e33249058264964b20b43ae4abfa0c632841ad8357241a09961ad835d04ca2c941ac8b35157e07bc662921580d207e2909c30b198909961ad835706020992907c5f70c3d09961328357241e3332908c5ff2261483e90782d905be25f2907c95505b6296a132d20b19920d6c1ab826519424836130920c84cb482c664835b06ae483c67982652419483e9058cc906b60d5c0d78c7704c648361808ccca4170d641ad82550f26146c3008c77036233cc1428ca0a41300d40e451f1892647c2903c33b108d48165f48bdd083a24ca901c4470909181630486048d7b1a4c35e5201804e06828ffc54106f147f63768482a3f7059c2655165a0fe103c1ea9164a10705dc0609082a3f304a435384c6a3ef02340478020a3eb196416651f38c9203b415a5181869207bc8c051f181d6191423647998f1a1e628f7d05f0042092c16450b380d20664859510f9c2e03fc74250f3a21e43cc58c51ed89b2134c61151eb85c603a432382b4a21f43cc61e85a117f941168878fe30cce) (ReplayFast.packedGroup 6 0xe6a62cc5030a0a31848a48c58999f153c2a68755019633dc68f81e10a0632b489584a50cbe4b7c9608cc7004a0ed49058c60998f0e9428381a70eb241b42f38576995b1bc428186ff0d0a129a651cd33100f140c2828771a292334a3aac5030a0a34748a48cce8a1f14042d480131a4e4b7c37c816d0a1e161c03488068a1f2fcc67a8531179e140c282850f22921dc46568d531a1633e40c683730bee15fc3aa87610a2202ac630450f97e62f3c67a850f0a6231d46518cdb19ae332c663818d06e643e4137857f0a42365c66f87850616334a3b8c5310a0614148a48cad1aa6342c67c818d06e617dc2bf87550ec2144489a8c608a23078c8c3450f8a62140c2828511229200d46568d531a1633e4630818d06e617dc2bf81e30a1d14462988ca319b6335c6658cc7031a0dcc01b85f70afe34bc62c850f8eaa1d848c340139a4e4b7c63a8bcf17e614042a385110a1e153c2a68d1f19ea16a46ad877119ae332c87c8029002a00dc6978c59004a461c3ab8d31198e018c00980b5257a337a698c6f902da161c403c31d03fd1dc65f985030a0a4524681854d1a1609bc28085a91ab614342858cf900c634cc185820303e61dc43b78757100d34be0eb81e318b1349e63a8d21851e4b3a68fc5030a0a36c268cc06903f9340e2c387b0993f19fc8954c9b806e431a649c7370f79322695f898498fb00d48634c7b8a7a48b263acc75247a326a63acc751916322263acbcf18ea06346818bf30a6631ec63c8c9f18fa0dcc40790c107ca179c2d186af25ca324a688c5010a0a453263dc57b0afa322496c8c7a9a130e941bf4d03a5f616545f987030de214049218c931916322425785f10bce30ca645c5010a0a0fc48754bcfa45633dc5e7911b19352f3e2ca92e1179d31f628185010bea17dc64590f118f933de5e781450a0213cc1fc8bce99bb205c2b64bdf88022f7a60ec1910a5e33725e7c6f90de2446c97f92d125fe446c5e781af183a30e66dc8dad0d6a353a60ecc1d18531abc3598d4a983b369c3588d40979f4bfc88d8bf30de21bfc0d781ab0d0a2f3c6d38dad1a4e19945918c1d035a14643d88d03040e350260ecd2702e61bfc1658ce717220ab468880bb052645a48ea4bcf8de21bfc0d781ab0d0a2fcc5e792bd187230746da8c3e983b2fcc2578c1d1a9e199461f4c1d97e61c0c3788c291b7235fc96c8c1d1a1130a63328459185130e668c8d21187212bc68f4c399a5e2fcc38186f125b233dc60ec5f1040e179c5904bcf82ca06ac378836f035e140461c8bcf257a36d49828d3108b23072982c50105e62aaa981c107260343241b252ff9926446c64d922b193e1abc37c86f10d9e326c5f987030de217c42f38c3c8f0b02d42fc8784a5fb006c06f52fba576322a97cc4d91831309e6a086af08b2179c61352c18a0614142a7854d25814bde21a8c068fc700ac3f152f584ba0392979c25d01c14bc620092e8a5df44b407052ed8a9e00ac0ee81bca1ab14cc86a52eb8a66413a960cd67229233c2835c3a720d536d66c786651a4136c62a7854d190b328c8a48cac98f3140c282854f0a9a31e48a48c849b47140c2524d5b8a0614142a7854d19b645246a94ce38a06141467191491ab535ae01a805c99eb140c2828cf5229235aa6cbc5030a024b026c4c5030a0a153c2a68ce72292357a6bbc5870b75358e30080bb052e096264bc84510252fce5f98d97192e4aec6c485011ac6368c2298c191b6a41926b1d243192d351e610850322192fce64b8bf32486368a5f9cc9720ca0f8428184a5076a358c6a385412576362437c86f1099a48f48238db10daa35dc35a840117e54ba601785530711453603583de981b17d48a690a897e714042828c0d17e636d625783f11aed325e9728da3192e36d437c86f1247a36c436792e78d5e308a91ec53d2479325e6da92e7192e11742328d891b4642b489352e79b6a4af46c484591b464b9683792e090cb0bdc43252e3806e43e2970c6f90de214041fc86d109e14b76281850525b94b7e1fd9064a5bb00dc1db839ca5b70844050822ea5b3140428280730b220f7a96bc60104b14b5600a807ca5a7140c28090f0a5a306bc36752cf817603828a6d14d0c414b36300863aa59709748cf421581160852964c5010a0a43aa963c5030a0230aa962c71506c5014e3948052a587107460452c1817a114295fc49316d54af6281850125714aee2ff9126a57302f422552b78556090a95ac285034d4ace32f912aa5631a9c094831ea2b301048ac52af8e3a1a2a346c7190d194ab633481db0ae533266648940a42714c490952ab805e06f2954c52503fd4a9e38e8683254b1bf42f852a38cc61272950c6b3145d4a7e2c385bca53b147c0e6529b8b220f7294cc11f09954a5e255864f094933b62bd85e719d91f860f185f5016a1f848c352958a9a0eac0168388a0eb15341d59074a5270adc0e752918d3a1b42947c54f23914a362a683ab0ae542de1d890b6a5171bd437692898c621b428f3c65b23cd4a0e05a8267048a4a0c0d451cd852e4732943c7650eb14a1629c85f7034e090c941c7810ead465e0be9196837314ec31d41b784ca063c1ac835d037206dc3aa80130af20184100528181fe0142636c26506ba0d5c0d381d718da08ba93fc67f0c7149f633f8636a4f71ebc426523987e648e23c2c2450f0a))) (q (q (ReplayFast.packedGroup 6 0x4172694c3f110691eee22e87ba9a3f14a42e18021072a120a68ec3cd012e102a3bdc65b0ef5344630082910c710ace32382b29a1733c49024cf9823e131a67ac69f023e110c27584c699e333c420d8425181d33c649b8419127d16262c483de99cf15541cf4ce3807605da66fd04b126a106c5f84cdb99b624fc20f893499b710942108bfc99af2f0420d8bb499a72fb461184971399332e6658e7104ce3952665c27f04d23b7a663c185011e05da651c2fb0395327e2a781bc990b09940eb81d31a5131e6282809302ed31d60c0810698c3065c2ae90e298b320043ee4c2f89fa30ba626c9cb091a30ba144c23d0511310e2ea852a984f18043194c1b80d207fa606c7170d052f3e0c3836e91df05f48c248078a360e023ddc027050a30323b8c29104ad18d630086348eab009c85181a68e7b1f9442046ff84f2069a30fd24325c915266458cdb0536141491e8cf1195a179c2008c0e8a1f19fc18144a3882a2a7221ec7bb0ebd10de07f89bc85370a6c89b85030a0a321214dc43d18ea0a6c95e8cd28537332c62c80250a6606340098375086e33d42fa850f19ae0a6c405875709450a6e2bc8d110536354a287c43719ea17d41ba843d0a66063400986f90de2140c28291490a92143c405857920de14f41fd86d30b81128e2518cf68a1f332c62c80250a661d5c67b827b0a1e1d522a4c43719ea17d41ba8533031a004c678861f1016205c2a4461f8af215ec6888cda886f10f421b85030a02141496f8541191642ac656861f2292336c67386cf895e306230fc5011ace187c6a984af0bce306a2a4cccb18b2078c2998013216e33c221bcc75257a334c28285030a6615248a486cf06ea332c62c81e3031a004c96f8c8b0c3e359c6a984af0af64b1c85b843723651b3e67a845925ca357a2a4cc75257a334c66b854919ea115467183b51b45152663a92bd19a6335c2a090ab06fe339c1da845319c510f63678ce3087a1524669845d08b633d430f8661876a45f230fd2431abd152628185012576112c8938cf5002e148423290f9215a357a21ec43d0d9e338c6658c59004a078c29986ff034e1d7441688ef0eaa327c67a85492566187a21ec0b301621984669860b08791bfe3678ce3050a09e467a8c9f0ea91b3e6658c5901fe078c4b046618a06140405780b308a2334a2a4c5030a0217d42fb8cd321e210f214dc57f0f6233e20b9c5170359035e1d2805c8027151c2a7854d01ae004c62c92e305362f3c68f81730a9210f20b9c5470a9e15340098c5925c60a6c33081730ea919869718c788537153c2a6801318b2035c12e854719ae0a6c68f81b1233e146c67a827d04e21d54330843c853709b413c843d0e7a1d52009c0d704ba004c0f1829a8027035c12e854d0a9e004c21e86cf04e209b43b88cf48d9f153c2a686cf19ae004c21e80d7179e347c13388068d9f153c2a68013087a035c12e85030a0a45248318d1f0a93099c69942958a82496a009c013052a121c2a6854f0de21bfc2a487550d16041433489c08a93004c243854d0a9e1bc437f854901fe1b3c67a86830cc62592367c54901ae097430086cf04fe1dc68cf8d1e8d9f153c2a680d704ba151c28185050ee2198666b854b856e095c00b92928a9331d405d92f301ad128e1408ca2887b140c28284a2802715342a78ce301ae09742a6854f0a8e3184009875502e609e414dd0631a3d05ce06b854d179e347c1398d328027004c2a38c6101ae09742a6854f02e633d433f85410c72180468582691a6505ce06b854d050634ca009c0d70a9a153c38186f90de22f3c63a80131a3e4af464f92c125c217c46698cf50d9e0a0461340d78a9a153c2a385030536338c6308cd702e6316406b8bcf1a3e48f40f18025094e368c960865f198d05ce1dc8d6a81af15342a78d1d19ea151c14d8ce318c2335c0b98c430a961524283850d0a0613e42808023226e347c67b87570ebe1d743c087d90e8220b462680d719a6337c22540d78166117421e80d7087e187c31080eb0cc21a448bb4d2785f6129a68ec54d0a9e0a6c6718c9f02e533de0f181a699bf005c0e74c4d85560adc68580b10485310e2818505189a45246214ccf964a069a14dcccf0a9a153c14d8cf50cc6121c37f86f10d060a544e04ccf8dfe121c378829b0d060a546a34c7999ae1cf601a9292853715342a7829b2576334a14dc29516ca0a540b9854d0a9e141c286854705360a741488d1f18f2009c0598ccf01ae1cf439f87810eba069c0f18c5925ba335c68592b72251333e07f8c5919974b7463e8cd6995b1c0c37885f0930343042d142958a9a153c4c0829519e926062a6854f08aa118c4c08cd2852b15342a792bb19a6114c67b41738a9a153c0b98ce3195a334c14a845308aa36249218cf4852b153c2a68755052a2f3c68f81e102e6338c33486ff0de21a2c5504cad852a260695e8c748947342c8a48cca852b05cc2a6854f19c61d5408086ff0de21a2c33489ca82e7153c2a6875502e64b4c2518c5903ca32b466780fd19a602cc68e88ef13020a5468f4cd38a06141466f91491aad333e6678c7489470ee437886ff24161a1425141738a9e15346698cd702e61bfc16485472252153c2a68755199e31e462c80fd03ca334c37886ff22561a144af854d2576355c68ec45b19ef490c6c44cd38a8e31862818505076a) (ReplayFast.packedGroup 6 0x27b64f6833d064e2b7a4f6c9ed064a283a9dec113232d4eee9dd8bfea6cb2f4c9b289a4a77726dc24c8bf6a73b1c4c9ce8368a773007404153b7830226ba824d04917d14ed60c0887ea5f72ed497d8bd0892b4d9c4d789bd092a272a9d9c71506d14ec6241848ea75f02ec06f53ada4721212109c2b50f1e084a9d5d36713494e969d28a11064a27c29d4c7150bd54e9e3168684a74b0cf41938ae68917443424589bca74701dc82f53a18aca17aa0bec18102fa252a9cfd39f06520d04508539f97620c9c51c539da4f619c287fc4df21fd44e689c852aa73718a4153509ba13601623c7c77f0f1d04de0668136a73310d47505397882e303a2dcc5810b713e6673b8f9904da3ba29c8d39100414e56063844ea6d709249b5831c99af0e6402147298e520142497ccd7125d4d9e9b3849b09322f82998c6f70dfa4cc29c9c9af083226ea9c8c7050e0602fc97043658e2a0d929c7c71306c94e3650d8b9b066a2f529c5cc3b1392124c61653898aaa0e8a9c3c60104ad4e16049840aa7071c4c5e85381882a289a809c08f00851d8e01287628343009439981a083a300f40e84e2ba0260ec41d38e2aa02738e41d49012a6ff1dec247537d8aaa0e6a9aec08f01e6010a999d333136d2df607580e916f946564d28179143504de19c935d232a04da9bdcbd1178210545dd537989c213645fd41d18e0a1bdc38186ef03a14dde033806502ed4dd62c581fca6e701bc0bb41d1a24a07429b8c13901054dbe4a580d313094db6124912326d7059c1645369802a020a9b3cc21092e2faa9a5c0f726960b329b2c49917894aee17a849925754d8e2c581faa48f491c3394a0b819a03445054b5f8b3a167c5af4a5f819e297a9b0c19b05994d7e00c839ea6bb05f419c83648bbf148429285dea577033c0c0834109be211c3d487ad0e8e1d4495d535b81d2191c9904ac185ce2dc24f4c9e913ce0c9c56049e986720c8c4f4535985920b1c07981cca1470c6c851831c95a70ca4569413389be04ca99dcb1b26762c3a3c2c1930f094d5e08e824906394d560cb819b058d4d4e2c58d18a5774aec08348158dee1bbc36844b389fa12cc34887f58fea20529a8c5810b794d3e01287331aad310e2ec8c4284a3094418e534d8e16184c337530385ce4c0a57dc34713d525ce4b98b0112ee125c588497392e6126c24c8afa92e725c424a8972a607060498142dd8aca0b72981c0cd06724c0a9a5c19b0c1614aa9a4c8790a554d1e09e8082a68b093416442dd85ba45329a1c2831e554d062b2856b14994cfe07f8e46a2af455c4b4897301a6251a99ec5c309054cee24c89748ceb17fc31c46718cea1b743385339823e113a99bc09f02ed4cd630b861515454c3e241930f08f94cce5ed849b17fd4cc6265816709091d4e06889dc82671aec3a98132a65f18645b8532d8c2a184c52f532b95fa2c242098b04a6530d044f8532789de1b52992c11f09d61322991c4ed22b54c86923866ea63f006c00b809ea63b0924858531b81ee0b32516c0ed08d9281698d8a2d14094c6e06680cf16cd28b60688a2ca2af4c6c8ab89e6a63703340678ac6a6331bbc37e82ff0d094c5e17e8684a62b05fc48a4c93805a0e2c649804ea62700dc2055311886a11b263cc18518f14c3e078844ea61b0924891930b82ce0b32984c0e905654c1e26484c302461132982d0c918e911be322846e826305e40988106a27b019c28e913ca0d341a431053018f1a0ad28bbc02d22ee496297fd08701f14bee20c8bc0a5e71c1438186fd059a4b96188817680a7009402951b9a372041a971c181019a0ce49808108a5c3030c0bb52d988322c22969c6b50d623f82968c3b11f094b1e0948121089d4276085909d0cdd4b0607b82caa57f21143355273a4e61d5a955c82310561dbc3b087df209d154e2a992aa90c3126c43051dba3b62c6a944c1150f2e471a0a4c027209d043637b86ef25110426086814902114aee0a68132934f0bdc4d352b7807a073a959c3f906f54a3e43382cc93b7256c06689daa4ab495461d528582520c82941c0410399498e33f8306a3ab00f48ea4a9b8b3a167c54d52618a9e4bb483bd0770ae149564e48499183d48b638586150cdd482e01a8033059948163d487870515480e1738a42a3d30bbc51e51db89262c528eac2bd039d472e3d4878d23e546ce17182f7147d2b16568859b1589461e3b78832a30b28fc52782e312a545de88c804ea2eb199481e5169958e2c4c30a8b10a2bf006c03e515781a227ba8a6c6470ce544ae1f990de992f325c33942238446177a894ca4314a20ca4520512780d20202575cb0715c20ca457550f98c32185c59150f1857202fc12b4a97949a2a5c2d08ab4a1ab2a141998a70a18700dc1cf50bb950a0d244ec49d394a2274c1a08a42a16f00540fe50a380de07f282ec51b0a2e0adc949801704b51e161ba8784a09714dc92a4e718bf24a0a68fc6531a3d36e629892629b6b14bc85b4db1850642ea6d6c26f2509368e38691e89b2f1a9c8e54c4d8916313267bc53319ed3626055807c8dff009c37f468d86b21a326b3c52f24c133b62978cec8967134c2594d5b86aa430a6abc02521a9354e0ee928e9a9f194c9014d4b89d6476a6a3c17d22bd34ce27491568d4b13ac8ba41f58d4a07d2419c191106520260c688089a63024c8464d2f8a02)) (q (ReplayFast.packedGroup 6 0xfec042547b89fe13ec3df83bf0af62fd691e8db6946f0f3c6be927709fe13ec2a2853d198636dc2bd83bf0f7e208c67682091a990f3ea3d927709fe13ec6d594831b6e0f3c1bd8381074a146c28e8db30bce109c3e687b3290a367c51b8bf52262114c6c6548589fa0ee41da8c71071635a251bcdab09fe367c5fb8bf117fa114c8ce83d71b1a02f401043cfa90636ac27f84fd290a0f441e783c911e6301c60485c3146e367c2298d8d088644e45ee9487875a36ca89cc377227128de6db927709fe13f46d985e7146e0e941dc83b5084e31c46b487cd0f660e2a51bc4ff1b6e36cc2f38c0f09562f7438e9479074e17c46388a371ad15216a418db71b5613fc27d8c0b1b66179c61985d10be21c6461b86b51a99520e29e83ef070149dea4192771af9520e1f283e31b6e52068378daaa4ef0f840359277028a36ac1f48c051b6d51fe3e8881aa8fb13fc27e8029006e0e1c6b4547b828a20d2a3cc3b11b65090e2fc8242a8ef19a41d98576878b15ec1e254758f7a1ecc3b088171aae167c92c54738d6214d42d25471883a2d82650cca117b51db63b6884ca8df18943158c42a8db0d6c328870690cb05fc0238864a53701cc94d54678082519aa35c64f0d0951a600e8080a8cf15741cf54658cae120aa31c60504a94cbe309932e8c07181c3018706a8c317f42fd8706a8bf05ec1a48134a8bb1a4426886b6a8b7060c19f8366a14f036c04a4d258116429a691cd251a4605daa2cc1b510a1515e326864b0a5551562c38c1aa8a71c7c17f8bcea8a31c748a5864b0c4a1a12a27c645092619caa26c64f28970e345bc816f081d512607586450e260da43d487470fce211463a91f108ba19ba237c0eb092611baa23c38d0775432686493b2a88b1a6c34b86f509423034315930f0726438aa21c38d23ad510600e83dca87f1894606543da47a1744a1dc7190be150e63278482a5c70b9c971543787364df499ac5590e0d428699a8b711542186455b4a638aca298a82bc1970449035685080d4966b14ec59a85ba968717fc2244ae5a0ae2d0c563832315c92d0e19b83251685415e577905716954d7e291935e96af50dc5a4833f16ad50de19b8345177150d628b851f0b7550ce76a82071e0950c61cd83a1007641faa17c03700b54e76179939ca85b05ec1a4928890c315ac430542b8dee1bac2f8528f81ee1dec8529283251d4e7e18390b085b30bc416c898ea71b4e7c9c6542995522ac426c89dea84f2fb45da834114411eee29c87ba9b6314d46d842238b16088aa12c14524f14e0e3889382a68b19549a2530985c64c2267bc02519ed4c8e34d9322a583196c96052838aba4a0a6a7c0f11a9d352e3518d4aa83f17742e88230a3b73f5c77881d71e952ef65de81e103b63afa5decf2703a63d8a4e0c2f105e627024d1d1db12e925764ae89a3283e2ef24d1c2f305ee268aa11c5a30f9e2092760c1db03c23b02a10cf4d1fba075c779541f85e226e2a0ec01700b944366268c21221a26f241ac3f31069506e20a88f2a83307a43b487a8a6974d2c8524a37806e339a3b5c331146d1d263b58748a82f0e343bd504da0023d4c0eb8f00882741342098bfca82b107c5564413a09a104c6075413806a4d42a08c6f70dfa12140b384c6a81f135c60c540d8bea3a32a05d00f1eb6075c78444a3955a128c54a53cfa79e2a2aa04c2f313953b0e14682cc9bdb37b476181e303aa3d9a86bd0d71c21501e2ab81ca96ef2ddc16f89a4a80b29e454782f512b5500e2468aa4a803313454f53ffa3ce129a111c55704454ff677a82051ef54fee29983ab005a1cca9fccdfd03b6378a521ca4312a60bd45274df1a7f2390c0ed8df0a7f307940ec8f6aa7ef38e46f581d71bb14fd620a8c1088d703ac23553eda7da3dac79981d51c854fb69f68ddf03ae37c29f6c1e327d9068601581a0a74b38441d88fd6941f4e9450753f394fe277c19e8a4a95672acc54082f512c54fc6026810aa7df0e9c6fe4cd980c63362817c45708c240ba751c46308be11547514ded9bda376c0eb8e3ea7af062488e4ec39e5a07747604a999e42395c22e8f3094f73b0c182410d8dee1bbc08693d7102925764ae8a9905ea29ea9f6cec503ba3cca086c5ed02194ebe15493af05453d3e1548ec3856e0a9a086c6f70dde04349ec4def9d8637bc6ee8dcb03b637426f7cf4f03c2074c6f74f4fa7da3852761cf4f03ca07640ef8ec29e9f3d3c75c81dd1de93d3e0f181d51e9d4d462ab81cc821b04341fd9350a7db075c6f3410d8a7a04329f5c47b09953ce67a882051e714f2e0ea93caa7d317dc31053e7890a129a9f2cdfd03ae378a9f1c5f50c414f869f08e251ba6075c6f453e1a7c23c140ee8ebaa7c307540f18f56a79307549e4539d8ace4e729efc49503494f767088ef103aa3d2a9edcbe5091a26ba9ecc6d127af490c36a53d58dee1bbc368810d0c5244fa9dec32727794f4e47588ed083e24029e8c5d5217a4e129e7c96109362aba824d04917b54f369e681dd03c63ad29e6ced503aa3cf29e5c02b0e654f2601593c78a6e1cca9e2ce5501fa3bc2399c0250e66069a870c40321c14f0e1019002a723066c9c853958c164e529e0c537034d465676182051e79283e5078a1a9beb37d41028dd093db27b450b8ae906622e4a0bec17d23294efe37b86ef0da9283e5cd833115e5) (ReplayFast.packedGroup 6 0x1f543df8803104a207c66684e70b4604b42858db51a52078c65741598bce13fc1f083f907e2109c3e687d70fa61f543df87611006207c6668caf1ae2078c67b8617085902be3fe83cf00b2179c27f80af02b20f841fc83f1084e1f343e987bf0fe233346cf845f1ae105661e787fd015e056433184870a7a1ce421e838717d51ce627f84fd181230bc30dc5d10b4b1c742f84387879e1ff405781590cc6121c02c853d0a3213fc1c383b7087a30442e8908d0be205bc8fe443d8e3a193c341438789fe0eec1c690df17e20f9463141598ffa0f3c24380590bce13fc27e838702b22fa46169447181d0e1e1bb8be882b31ff41e780590bce2ff41e7852d0a3215143fe805902b2198c2f383e5070e34d410486b10502432c0348cfb0afa16944148825105a41b430d850d0ad90e1e03590ca82b3179c27f843d0156109c1f083e907ca32dc657806b217a32a403f86b109da30f2057c0590bce15140ac8cb518aa02bc1c341598a3201642f38159015e319c05587390f720fa41f28d931ade01ac91c8d3d00fe360c358812d028a1eec64747b989fe109c5ed87cd076e1ecc3de8d588e7313fc1f083f1084e35bc3e687bf199902be02c85e70a3a146428b84ff015e0f841bb83f907e2109c3e687b30f7e1ef46668c631aa235c492084e308e235b2057c0af0c7b0ee41bd40af8bce02bc3de8c5f0a230ed41bd40af89fe13ec27e87b90f6e1cac3e8842707d20f946348c6306f601ac8959239233a319401085f5015e11020acc5e70dce13fc0a581590c7a0e0c3de87b70f661f4440b8427085e14446b383e107d20f9405080a5070e075c6348c630e7201ac89590bd0ef2317403f91d709da085c3588b328c7b18f41c38c5f076a2fa231ecc671ab20edc5f4451189fe109c21783e107d20f940508d931ade01ac91c807f1b06051460f845d191d10f63e687b30f7a326c655438787722fa202cc5450a7a330428d852d0a22366c3f08c5100b231bc6db843d1b4a04b43ab8d8d0f66127c3de83b51ac901662888d9b09fe02ac1dc849f084e1f343d9838700b114463318db30fda1fcc3f887b30ec220743de8d651a9a32645fa802503c614446be85731a2a34b42a7863d056e33ba6a6c28519ee2fd664d8c6e8fc3151429e8cc117ea1f8464c837b07f236942328be097eb151429e8cc106ee35346d547e186f60fe46d28bf518de13f493c80df1b1602ec22c87e11a29337600b80de98a3151429e8cc118a2146c27c812d212233746cd843d1b4a363493b8c99027204fc6a4828119ee31bc05583b9213549de1428cf718de494605590fd8772017a21ec3f9028a0dec64c83b9076a0a146378d65087a33da66ec12d1b661fb43f987ef0f661d8440087bd1aca33746d283f9028a32641bd8285076e33dc6374cdd89f63372848c5450a7a3304211849f1b56366c6d987ed0fe61ecc3b087bd1aca0edc6378db799ee144412e82851a2a4b3c64c4db39b3e117c22a84631b4a362ca128c989b5713f41dc83b518de359401281e31925367e27e92a29b1b13ec3ab875f0f6620143de84e51aca119422f84591932366c90b8d8a99bb117c2724c9d8a9a1ef433187b319b91ffe1db942e8ffb151465e853d1b5e14b41e784ff09f61ff41f083f907e236846ba86af199a1f143e087bf10061f3c41184e70852424409680a1040a425468247fd8a8a32f429e8daf0a320f3c27d8d8d025a367c64e8da10d5e1ffc273806100d61ff46ba87bf0789327664e8d450d6230023ffc4ff09f61abc27387ff0f9e436c2144d9f825a0fa41f28da11aea48e40a28d87192a351435887ba9b1b14f46d784ff09f6020c030806b1aea15ec1f283c70f821f3c6a684289afb07849284d69841243f26a6c0a1010910f621e87bc9a130fd466ac06b0101330e00d844e8c2f185c2bb4c9d89f613b45fd4c7189f6306262cc211046510b627d842c870f13fc27e8029006e0e1c6b2443989f613f42fa843889c713ec27e85f508b2138c62c843897eb507406f44e389f61abc22c84e29523005c226442d8d5e138a1e7c3cf074a10b21e7c3cf085b10b424fc3e106f510ee1f08378879f2a446388db3085a0f841e78c9d17ea363421d8d9f076a52146b483810a5a151429e8cc31b6e078ca3a443b89fa03fc22b849f08761f643f64bf5885a2fd428c853d1b6e0fa41f28dab247235f25fac42d15270f841c04a91885a0f841c08db3085a0f841e78c9d0a3214f46db83e907ca36ac6be92391b1a0dec1dc83b71b3e35a422b87bd19aa10ea24ec06500d641fa216c42d093a31c46d98bf50f9a1ecc3df87bd1ad248f46db8ccd1afa0fc454881e3226e330a548c4ff09fa2a1c548838d1525333627f84fb0af60efa5facdb3085a13fc21385e717e928de02787370fad12766d9842d093a1f343d9947d0f7a35a41db805c8f7b13fc27e8ccc893b36cc21684ff084e0f3c64e84fd0bce36dc63d911b07720edc6618d9f1ad215341c287bd0f721d843f88a370ace12742309480946f009c3fd827f1a991bfe0f086fe885b10b4a3c8c70885b0e941e78c9d18f636dca438d9f06fe145c6d983a70bce35a401b924108e2363451b872b085928de21d845b06f60fe46d5442d89fe1f4c21680a100b510ee27d84fd016610ea1e7cdb324ee0f3c6be947b0f9a13fc91e8db70bce28dc6848426a913)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc42087790f1642e4554438b88160e3490e40d7800a17fc300851b0be610ec27d84fd1aea344c6c380b508821f743e18ccd01ae36bc8e98d04870b001427d84fd070a10bc2ea85dd071617cc30085ff12060e342018be7138e125c6b78d831a1e02d422087dd0f86035c68c8cfe87171bf4002838b261d10be002840f07170e348be4385870a41fc20783c9071a0f3c1bc4385800a1504002838b0bfe17542ec83850a550f3e2a0800487171bf455f8902870b2a4c37b838502ce23b41e493eb08150e1637e8b7906fd08de37786ed289502be2908523072e2cca002cc51085e02bc11b800509fa20741c2872309fa305422188f916650e1611b8c51085e0e2c40e83cf070a13f439183ba870b0e9427f84fd076e475c6b08d8708721f6c3da83851032151c8b18cea903b311c1e78005046e02bc6288c5d085e0e2c40e8d9508c6325240ecc5509fa02f41c08bf5103a0e341c888fd00421a7c8e04c47879e0e2c62382370716365262ecc51085e02bc002838f0bb2102462ac3c90701314627f8005071608dc60383cf1b2a117c8558da0988f11546c34c4586922c225fac4eb24f12cce6218409081e0f540b794650a552afe37b840323f61202202c169080a132a481c47f08fa05bc37e840e9007510429540af89f602bc5f382370716271c60c84971b2902be11b8005070213ec27f8c0b015e13f461588ff1a3a170ca328b790dfa194c20487f1879614aa11bc4ff09f613f43f882371856302c206880308e210249c285d10465200e3f884ff09f608dc60584fd1856001439380af06fd1c9e204840b0dfa138e0b78484846f1fc4271842f046e0ed4204840b0dee05a4265423789c61fc439384090fe2138c393881d270a00142e8823709d2200c2218c43120221cc21188ec900713f461684fd270a207449d84e908462fe211bc42f09c6200c3f88005079e13f44818c310c2618646178b6b076a17442069385263208da481c4430942310c4818613120920a6091812700412076204840b0dee46d23e9c4c3098a1bdc8dd44e389fe13f460483cf1006138c60986130fa630423f0c12922d9138e002838b0fe2200c3f084e909c51f8627f9323144e1a6c264815d09fa13fc60484871376033c1bf84a118221f8416782f5223a2f02401c4fb183213fc60380050fe2200440188f90d45200e2e886f70dfa00143f88801100623e45f08c1f1886109422189392662132c3068093073205740939390900713fc27d8c0711f230641c686a32662110c621480189fa3052351c40920fe11c41cb816909961a7e34f86a30a551ff62e8907e8fe7166c6d247f1800a411a3f7c53908b21acc14093e28fdb0bdc54e47e18dca052c0aa86df248d1f5e049840e8fa70014250837e8f931bf420184848f8b0b8c8588b8a8f7731146238ba90616312a3dcc01f01bd1cb627d84fd185510b610c928287170e2c2168727876a10be002837e8853158c213438b8716179c21787b9000a13fc54984270f9a1ecc21490471aa110be2168005074e0ec455f8c5e885b0f3c1c585e7000a10bc393842d21561cb2216c7270bce13fc1f484270f9a1f4c3d98803085210b422f8d588e5b14c46c98c9d1ab91c9e1d383ad1ab110be1e7838b0bce14c400284ff0e4e0eb439684270fa61fc46cf845f19e644dc2178c690f7632da396c3e109c51c9e1e7838b0a6200141c0837f19e60f841d28c670f7644dc65a4429874e1ef21c5c4e307f610a46cd800509fa1c9c3e087b5157e0dfc63783b507163592393c4e307f20fc41f08d7901ae341c27f84fb077e15e427f84fb1836346489d840d181510a627183cf07f610a422f83f91b4910a627183fb075a0f841e784ff09f6367c3f687ef0f7e1f44400842901420fc41fc8d791b4a035c2728d07025a4252391c38d1829158e3e887b689c700141c0442f800a42aa1c3c5ed0e0d035e27f84fb00c615fc1e340af89fe13ec27e8c2b071a302a02cc21118ad0046055805e800b0f3c29e8059000a36bc1d383b11aca31bc01b80d6800b0e941bd8545000a32f41f883e11aea15ec66687bf104635a46a24005874a151429683a707620eb42f3838709c602bc21783e1000a0fe46b840058bea0dd427d84fd0af633343f087c90f8a1cb435887610e5610e42208619002200143918563278232a2271c5e70a8a146429685170fae0dec1f087270fe61f8435783f909c51fce6318d6f248a35423f0c57b199a419c2d144e398d2357427192408e4f0f842f38d6d1aaa15ec66687270f7e10344118ced0b46081435783f91a3234023ebcc55195632d49228cb08e4f0e6c8618c6708e23192271cd8508e2364a217c3a506f50e1e1d2815987e20dea057c3e909c501662a285190a5a0f3c3fe80590bce02bc0ac87b9070e10bc65790bd247232c465486b10e4e05142768c7308ba308a393c7b91a5232ba217c52d0a8a01641c385e70f7205640f1842f19ee1c9c1428d351a520514640442f80b2179c3dc852d09fe1d5c3af87590f661f5483687bd085e15dc050866319aa35442888d6e870f179c3dc838702b213fc65b8d7100d61f5c3af87d521b610ba3ebc7271a7d1eee0f185e709fe109c3eb87cf0faa1d84412881f19ee15dc2b886150a16168a3dcc4ff07ca333430bc42709cf1f3c3e043878bce13fc27d83e90d5e109c3e687d30f9e) (ReplayFast.packedGroup 6 0x1b9427d814b0dbe13f4615844117ce08dc243866f0a82213431987af06d21c6c5e64441880a035c27d84e3088a30dc38d8719179a1104619444589c61014336884d0f5e21043c580d70dd613ec0a581550d762f34222938e8d77035c27d87211866167458b44e3880a19b4424883101ae001430786e70dc213ec0a581550dbe138c9d08c3289c71c643908c3709c62f32336c0050c1e1b9436f866f075a19b2271c6eb1082210c426878b10721ebc35c8445a40e0d041948b6d14662eb482a935704760acc5c54441800a183c372814b0dbe179c222440581ae1cb409186ef000a13ec47f8c350cf61c74a268c3317ce0f3c20f842517f624f4049842f0fe241fa091c405000a17fc28d80d70dde1bb427d84fd1856048c240816f208e41fa091c40509f6035c37686ef000a17fc27e8c2b02460f5a202c0d7000a1bac37785ff080a0f2483244058812101483f44038b861202091c67b02450f5e271840e82470e3425540d7800a048c35d84030bfa17fc1eb840d0e4e0e34638840520fe17445f08c1f01ae15a454f43d7824613ec60c83d7000a100c2ff85290d76048c22085c30f911a8e0668b64888317ec30084f928c23f5490d87ba88071aec0918797088223e41e78c430d460f541e4852b0cae100c2174441800a150435d8797024613e447c8c43015e2ccc34f852b07aa41fc0ba84410e0d1e5e0918c708d77048c400438b85fa2f3a1c2c38d1205048e1c2865f0246001427d84fd18561aec3da879714620e2c3e9c5fd0bfe33e23cbc4fd186213e426f8c4f0f2e1744a3084790c651e5e27e8c3109f630ac3708151029630b43cb8bf9249a1fca3cbcc310c1e450c5d583350f2d1ed600285410f6916e609487e1226616e23cbc797220d1ed61c2865f000a1aec09184fd186213ec615860f0dc205440a586df0c6617fc3da8bf9079213ac3f08a3117560cd421d89c48f6b001435d83850cbe18cc2ff85fd09f613f40918c2b07c213dc82392988d77048c00283850cbe1aec39cd24300091aee27d84fd18561a6c47e84f90d760f241ea8bf90e7228c426e8d3f0f6a425c8fc815d17560cb41938b6b17960dbc4e28c4d094e0a740678c8e8f6b13f48c98c91019e271239cc69b0daa14ec08f8d2f0bfe464c2958c43028e05840b19335081d1aee98385ff0fa5176609485b98d4e0c721c2c12309fa27140918c2f09f613f46158005070a28c435d8b6b01a216e46188d2f232631042ec45b989fa048c0028c2f0d762dac2dc8345162916e635584fd0246001461786bb070a28c427d8c2b0e7218ec2fe87b50d4a17442dc8bf9185a166c6a44739800a13f429d8739185a352427e859d16291ed627c8c4b28c11aee27e8385146223f427d8c2b0c1e1b840a586df0c5e18b431394531862310c5e587b50d7621743d7884705e22a9235dc8fd0d76136c5fc83c90d4a102434f838f06fd1ed627e8c31067e2c521c2c4fd0c1e1b840a8814b0dbe0e145b5862d186210ec1a48b14870b13f41c28bcb06ae033c096860f0dc205440a586df04ba03942ec8c310d6f0d1c21d45d989fa23f427d8c2b09f21a6ca37946d0e0e2e2433c82d518fd0e16067812d09fa23f427d8c2b0dc213e40a8814b0dbe0d7c1c28c310d3651bc3168b6b01ca0b9c6208c7f0cf21c1a09bc2e7026d0e16307843b06820d245784127868210ea091c12302de05d40498127070a001427d84f911fe24f461a864f097e2f9c210842517f630cc2e894610e0e17c429d85830a560e5c1f78408897f193c2508b78870b049c27d83850932271a1c2c4fb0246049c1c28be7071a024c49e80050c1e1b9427d814b02aa1b7c4e385d917160b8c25f45d98c1e479c9ca90b1059e12fe84e804715510e1627d81270246024c49e8005084a30cc2e8838508f314ec2f8438582ea13e400284fb012624f42128c330ba251842108bfb0cbe469431941278246049c1c2840308821c8c204444586d249ec336444397b624cc2118be888831bd423c84048807024c0ba816f09f21c1c2208397071a100c1e7869e8883121425f8408880723b4475842110e50e2e2a08632870b049c1e48409071a10e2093c12302de001437e84070906049c250917c824f1bf4091816f080e121422280050136025c0b481271a6617cc01041278dfa048c0b78407090a00142ff80930baa176400281270ba20f3c6218901084621ca093c8ed0805048e002860f0dca1b840a586df070a121c217838b0886048c250838d0816423420783c907aa23b44db8bff024e17fc201c5410a55049e8f3941117021334171935b0cde033c4218a25107234bc60090f30d6d048e1c5800502461ed483f4123870a12ac1c586f7070a110c3ed84710806132c09181270fc21f4c94c8399000a183c370815102961b7c3ee84e90042241443f888f088223723eec8ed28de13da3edc00508161ed61e491fe8e471c8c0024443800a110c1c6840b0e47150482345f38a3a14a43194547922a108c5564443800a0f848ff443b89be10ea220c4df066a10ee8db90fe87170e2c00284fb08720e3447f840f0a82310a21cd17d000910be2ec8397081d0e2e1c280050c1e1b9427d84f90dbe18042ff838b085e2f9c25586270cfe2db485889c717160b546248d2b28c20e9c2018d1a885f121c250838d138e30d48eb908d23ce2cbc6198b8b05c6)) (q (ReplayFast.packedGroup 6 0x6d44ea46fb82ea05c4646827f04d232cc93a8d0c82eb05c464680d906b20d6c1ae8d9d050644dc65980270a721bec63687570eba1d84416923d1b321ac46d88b47119a2cfc5948d812466343405885f7061605d237dc6fb0de61b4c83786d082e303640b89063196506de2a78ce882e305c40db873fa48636420dbc17106b203641ad87931a1a099c26681b716e61ad496f8d98836f05c437d86f325be1b520b8c35901b20d6c3c98d0d04ce1bec37983571b3a05c46c886d30d662d1c5a8832515a105c60b88d81017a036490f4175836e33f20b8cd9d06b203641ad87931a1a099c13286fb0de60d741ab81711b2241bc6cc86d10d62082456841718a72133435987ef0da62d4459f8b29107a2d1c0da8761064a068a06cc26502e205d40b1816b04ba210c68692331b0221246c88d3b01b23234938828f052e32cc6918d9d03a61fbc29c883d0ec221340d140d99a7621246c888431a1a48cc6c086fb0de6058c0b580cb025e116c0a380d9196649d46ce86d3254103664218d0d246636044248d9108b634ec09780b304ba09940b8817502c605ac01380d90e7e1d043ae883b0fde36749328d2303a6213490048499a76490c6ce88431a1a48cc6c0825d02e205d4379816302d60d6c3808357247a36643588861191a212442e4861a15a492a424c5f508ba212242ec85d1965212629c80270c422c9463648439092210c69d884d04ca0d641ad835d06162ae2426c209040621346cc485d851a348c343884e909b45fc67e4849a44a32ca421d22919f92076281918a9033181412d4801843e07323f9c185028d1c962bd87248fe3086494e87b08fdb27244db841513751f763ee846508c23caa3eecf3108c63c923edc16706391f4e387811509b2465a3e4c65505960b3412683068f8b07640ee867284a31a8412847bd8d3a440a3ddc71f03120dba36fc1f903f6006c36f47b5871a4e123cbc5170a4218ea3c5c1cb0392147c85b47398e3e2f3a1c5c71f07151cb69918d0921b91c9e27786d68e4707e403693728dcf0be496046e585fa194434546e1836a218236fc51f0a4a09649ac46cba65a299235dd39523cd1ade147830683d3159c0f44243816a090a352c533034519be37e9413059519b60c094488be74bfc0bb45498a4e14742e045458be60a8a27fc4ff160e0ca457044ff867e0c945d244f9a72a484415144e3890205dc05e91f6888b0bcc4d34441939e0bc45eb443f8332415a21cd0a520b510163bd928325810f5e1ad80ef25c20f5632882c887a3092c16243c18a8a0df214dc54f0ae105460c081831215004e00991371971004e5f983c107a2357c96e8c6b1aae1d6c860829b0a6605446458d730a0a0ec467680130fc6369c20e842307f62fc21e8cc8b1ae60f0428284011611004e6458d730782004c2b8881710421ecc3b0904f1aae000463592dd1abe100441343cf883a2c221e0d23d1b4e08246a041558a72333c9f1415197e6078c0eb8c6b18fa15220a5c0b308ba04ce2fa843e824f0fc403f4123a4e6413a06bc7210be102be8e8811d259e051a030c64f08f9001621c84fd09fe02bc60481230942193c06b8a27000a183c370815102961b7c6038061287e189c6098b610d6e26ea030c4ff015e301c21c84fd1812048c250864f00c20e4c06b8a27079e23cc002860f0dc213e40a8814b0dbe14ac4dd80cf024e310464a8133182643ec42b8581181e179c64c4133988a10ea093c9bb180e289c30780e50c5a0a74609868b08761c7c1a08bc0824713fc057843901ae289c1e78005024e26ec27f8c07182213f4604860f0dca052c0aa86df019e04cc24c82cf0246323c5c291cd2161018621c80af09fe035c51383cf000a049c27f84fd1812301c3bd8b85144e183c372814b02aa1b7c4dd806102463044099c0cf09324c82030c4ff09fa30244dd83a5144e23cc27d8c0b0c9e50e40788c07019e037c6418381192a0f843de933d0f6e01841e887c30782321a093c4fd09fe302430786e50296055436f84870942301c60889bb019e1fb4990412385be2a7206bc739000a02bc27f84fb181613f460488f3079e035c6a587d307e201e499185c306fe18cc250913881af0f3c1c040af879e101406b8127046e0f5c09186ef015e04cc22093d30a560f5483f80930887336c221444181ae048c22080048267101406b8127046e0f5c09186ef0dd600148df83c90d4a1b2c83f86330c7611040b480930e3e11140998c3d17da10944a1444597c2307c21289388267101406b8127046e19b437580050c1e1b840a8814b0dbe1114065829702660c749c64445880a035c09382370cda138c222466d944228d4212890e89c7101406b8127046e001430786e102a2052c36f843b019e509c64783ad192911164d789c9084a242a093c3d70246035c37580050c1e1b840a8814b0dbe13f41e78445237e1a943658a310c6630c460a871f1796049c4e24445879e13f447e83d70246035c377800517f211046168423083e24ec5f2809322c9110638e87190c65101600280d70cf6048c20286cb079e18ca202c0d707ae1c8c8de43d789f6101422083d7179a0bcc55443d789f6035c202844107ae2f9c32f8123000a1c6c3908c370c6630cc35d853b0aca36ba1ebc4fb09fa30ac16786ef0dda0e341eb89c7272a1f12220c4050cbe048c06b80050c1e) (ReplayFast.packedGroup 6 0x17240ca81970e1a16741578cb90a8b3b141018f3e855f060c1aa819b032e35247ac8fa5036a0abc45088811022136442991c689fb060c45b85c90a3a149c460822d0b76066c0ca8197033213f41908c4d19f62344443889911ae22ac26c83490e1a16747ac8f0703ae20ba27ec8b70a3a149c460822d0b7613f446b88ab119e167444d44fd830622dc2e483550336065c4248545112e22ec43c88ad11621c3434984fd199a22e43228813108a159c17b944e999b066c0cb8ccc920f06540cb81991e7632c476545459182241c4538ca9033606542a249078a3a149c460822d0b7622dc0cd81950b3a226c2a2c43f10fe0be42a2489b830606540cb81991eb23c1c7c380ab03de389c0ea889a916f147429388c1045a16ec0c188a5120e22dc67481b511aa33ec46f8333195133ee0cd819703320c6c18c86f5261533a60cd8195032e066467488df189a22441a48cef9e763aec1028f5899d3060c0cb819903de0ccc79d4cdb8666333e0f78f86905f20bc8e34ccd85fa313a467c8d70666233a660c195032e06646e582031bc532e60c188d3069206d44434cab832a065c0cc8f3b03aa3b2a5dec195032e066410193cc920b14a428e85270a464d22479c18303320ccc0f78df691a7066c0cc889706920ccc44d8c4d1101232e0cd81991955230648288c1116a066c0cc834906662374626888e918322d4451801d11822404390807d0306066c0ca81970332313446e81ef1e763b2c0da819f11a6310446348c18306084485f48bd977a476a43fd45310fd221642484a690ff066c0ca82ff0f720a82439c87310fe22b41a1888890ff0cac196888290e722a44608331110910fe21f88a911820ccc465443f887e0cbc1a288ac887f22ec19588e08307228c45e843f045621cc45e843f0ba608a465988f3116a239420b88ed0306330465e8904830722f421f81970ba606641148225010e23940c187ad0e7632e443f4cc18e1e516a65ec719234932e602380a4887f10fc4768901117a32cca0d443f887e240443988bd19661074479443f917a089c654807b087d22be7a88fe303ae3bda3a7d3a90e9e4b1221fc43f196e22bc445833111b132de65b8883064e22b265bc325067a222265ac8af11d20ccc46c443f8336066418c831b02d21bdc21f4cb3813a177421f4cb183ae3e12084c047021132be8058f0304de3e82655cdfd06163812654c195032e02ac9f046db803a01f235ec70d0d791b067ad8f0903aa38a2190c12906411afe36086db0d7d310617c8bce84831bd43768c41063906fe0df850d04813276238915899330c7418c8c958b1e3462648c1dd03c63afa39ec71d2289126ea27873d08dd0b7624d82dc991f0864118467b8cee19ec3834c8d80d601fa645c6fd0dde1a0a643c64d0abd320e26984df186d0c860cd81990d4e0c82640c4cb098a1a6c27b4237846e38d263fcc7f06760ce45174c7f96d20d045004c77845a0c1263ac181219231d2639ceeb08023bb2638cef11fb231be1028f7698db1c743414c6b9bea385a634c651255d28b63248a2c98cf1c5c9d34c6582be0dba0a6c43508da053484f4c63822a135c19e91968feb19143fa885e98bf06049d94a2d886a28b2159d1e521320aca62ec2eb05ee2dc262bc721179d1a1e328868698ab05b43834c51815608e2627c651058d313608e831898970a0413f8ea89893009429b90d9209d1f6e12482c7058a1bd43ed47938dea1b42256c4ad09e1053e199814e8e7f1e4c39f4c478b3a4fb2622c2bf039d1af62ce86bc988305741b74c359e6209b47d84c2fa7da37b435a93e09857061c88e48658e22159c4324c118b8217c2607c16702be051a5facbf320123e0c1028f0297e72fcc7678f2e97e7080c1048f9497cf1c648cd4be58ba21022208c09d08212f6e12483d497af0a0476f4bcb9d163a442578e8c9783046406d8146975b184c24c935a974b128421e4b8b830e051a5c4c2fb26391b3636682810e7d1b363668e5d04d6392a366c26905063b9a363c6cd0d8e1c1a5c2cb53093626125c0c62f0d112de6124830680e301c41ef4a6785ce0b5453345838726494c47e45818b02160c3834b47a6ee4cda59fd2b115512cce1778a5a965f196c9a54b298bfe18ea583c27b04e64012160c2c125c9261e502894d01a6261a578c29d060d1f763ee8e5495c3103421c4abf8a3248d255cc849018e4292549c0f111f9269e2ff844e83ef31dc03781f7134e05da4fdc6fd0dde1a2a4fbc6250c5614aa4d3c0f718ad247679386651e5524468ba90388dcb1c7c37249098c9e196c18149038e364a420fcc1fd03f2163c18e48fd8c9e12021fac3f5247d23e672c82691dc523ae61382a0919b105c54e408d812602341ed4447872603c424084470a55218677a86631df121762e89388909b024c3fe482f905e17aa024c84d0092244402689088093012c0248952909b291448e804712e1212632d931a8f330e343eb430d865e08f418687992385210e2a792ac887310e48a444bd8b1a12f41ee483d80e616440fe483b8c06113a3f7c5410c751e4e1378281050a39ba39fc73f04da09fc7d3473f9d2e099c73a417584ba42820adc0e902b64c220b8c4d92511058e38d9326825f1464292863a81b334ec0b1816b02e232340ba86fb01b204bc39f46fba486051a06cc0d90df627ec132835d13ee))) (q (q (ReplayFast.packedGroup 6 0x1404268893d083a30cc44fc3fb19591c0e26687030a0214141fa83df0b4a2cdc61c489b8a0614046188c37086a308a44bc4cd0df21bc444b86d491331074603485b9132216a44bc6f90de24b7c369485b90b6140444b8bfa9133133437c86f1180a1b5244bcc0109a22fda42dd2c9247a0fa41f18d7a8e9f0bcc2b3874e8e8b32143a2485984ca350c0eb8ca6829b216c3d188590fce0532120c2f904824dac16486eb18c9225638f8c6507a90e1e2f78386912716b42d9852a9123107460f488f8c5e189c295488d92c22abc24c8a9e911708b44274889965e21de941877a81e321dc078847e910f2c3c4ba848d1629220e01f8ce291031364a164157a6ae092482f81568b5316a41ee858d0da909c678482711db521fe04d802090fb17fc963912290f74a0c206946690f3107448a487788fa1dec3298256834714e413d81e11b722c940d1487587e2437c28c904690e71a6c368487180ce4dc22bbc6fd0dde1a122bac0d105ce1234075930506c1141e2bb85070ae921be011928090db155499a486b9346067c434cc8916e1007e00f80e090a70f240bf482f93f61692401c19b032e0bec62747d39d06075c726479da79a4f946e6479b887a0c123cacf391d711d161328cbb03b63292396c64f09424aba0b5c16b18a91bfe25383ba8db7337c65046bd89425132190c2050641152617d8bda8a8b14cc37f412780d6049a1e8c0ef07a1149e325943e812b08440c180948827104c82444fda7a21f5a09bc181026d0ff60f1934e86cf0eac64943218a6e4aaa10ac4dd281d084e0f193fa82b7118c81741578dea0b3200ec183003a0ff445a81ef042900760cd819902ae450445a801d064a237200ec8e502b6084c03d88b502ae066c0cc9141030614a40ca851d003a149c0cb8523045a1c6c2de88dd219643740f7832b1006231c086817f09460abc9e68cc102ae1c6c45a8213033606648a0818311be229419581b51192310446a42afa83623b20bfc09320fd056e0c184fd07fa055c15787190426060c00c8195032e06640ad886910d607bc195886d1882015c43781b51d6a2ef4660415b9146084c0ab82af0e321cb461583fd030606540cb8199064205fc0da815b03de3ad4a3482090b6a3cfa0adc8b9116613ec08b818301120d5400c805702b621e20bfc18301120b3c1aa819b032e05fc45c88b3115613ec08b884911620d9c43c417f8656060c0f78019032a065c0cc805702fe310443e80471bc637340eb88ca82ff060c04482cf06aa066c0cb8303118a2dc443d884909f6045c0bf80471186124c07587448643084c1fe801910fe0e2c02b832111560cac45f43218306066c0cb81b5064222a443c823d008e3792190c18303de0cac190887a87fb066c0cc8157228223720adc17f02b60c2c1904367892603ac0bf80470e890c860c18197033206d40238de28427084c45a42af98b2060a109c213033606640ab9141030607bc46e4213916a066c0cc8157228223741098331042b241c45142138db6066c0cc81572282060c10a88910b920abc1928873111621fc9eb82f910ee224c1678881110e06d4074864704250abe4838880842b066c0cc8157228206540cb822d111632dc79d8ecb196222020abc18304220abc1178321116a0abc0c188e511ba07bc10a882f0a8a0ff44478367064221d40ab88b486cf15149dc421590ea20bc45a851d0a4e06642dd8f870b3a24020abc1830e1e0d9c3d287790f2a08540ab88db230222322a2c54900f615122a4c183116a22540f78875033215247c3879b28d10ff619088dd0d7a21d445a8183033207bc7c1879d1f0e0ff42a4479d83060abc108822f0f3722d443a818303de20bc2d080ab00f623cc655889e8d7b0c8443a882f116a060c00e86bd111207bc03e80ab11e632ac44046bd864221d441788b5055e060c0cc889711b207bc08991811f061e743cd87950ea21dfc429945f0d7a21c447388830fa5225e45a8183105e351c3d287952302225619088dc910720d442647d3842a238a190c875105e066c0cc8321063233ec08e8883112a23443e98886912b066c0cc8319023a0c844178897111f225444748978336066418c811d116a060c441882f0e1e043c18d868f10ea06540cb9197112e22040da8898912f45ec0c08876912b136447f4883855e239243ac82f116a0abc0cd8199067e0d2465a8c4d111520be45a82af03360664474882f064a0cf44708c4d112920be453882f195221d2417c183055e4b6a374c7c319b11516157818309fb08441174367a76a0d9a21fc5f920e639c2157c1830336007c0cb8199116e13f41578897117606d4386843f189a0c6c441868f0a8a24144548347019a0374730443f916e0abc45d870d030613f444b81b50336065c45686930a8a10fc454823d1e8115160c18897036a17241aa819710fe22e443c85670c8e47ac67586e8855f13f445b851d0a4e230411685bb030606540cb8199055e20bc2ce889b11a606d42a2482f855e13f428e8527118208b42dd8183032a065c0cc88a711c206d40f78f3b1e7e082475a42af89fa22dc28e8527118208b42dd8183032a065c0cc82af114e06d44178cee91333cec1028eba905f060c27e88c10a3a149c11685bb116e0abc45381b5033206540cb80ab19824fb410393cc855f066c0cc831b0d1e313419082ab0306) (ReplayFast.packedGroup 6 0x2eda4f6c305060e212412489ed172604f436b4d798afe35e26bed423085535ee75a82071d7535e6031840124ae4bc26bacf7d04063ef25cfcf3f04063d6250fc0ab1bfd07ee2c781fa942b2e7c50a8a0d0666287a444c65b1112229c9474d73880a44326b8c58f0e0d35bea0489a49a9b0d641888d4c98ab004c62a81769adb196c07b82cb051a21226b4c4f310e613da5dcc35b17710ba64aa895905d22592532ca6512ce0bbc55b4bbf9e4e07946ec4bb981ee23548584ba381ee196c12482cc972b070c0104a15864a0cfc50a44ff89fe2e541998bbe973f0cf41a48331173d2e4e5d18bb906662e4a6b2c7190da12e8e19f8325174535864608605054d357e19b8343068a287a6aecd130591353e17182ef1679111e68f84471a9d356653a8693156119ce38886729aab125c5b24d5180ea439a6a6c177017e2412353c6a72509352629d8abf0b7534364618082940b005468649bf879a41fa4c3ca05130e26fa2fdc71f0bf5351e46f81c89a8b344c3834d4385f6223c3424d41991627ec44783009a7f194417d8c669a7b1c5c45d4d3b890e4dfa69cc8ab039d34de15f87069a6b062c18282bd02ed34ce45188b281e33f4c078481d903a195c2954d2d891a24ea695c3930abd343e28f8d0e81fb03f46e381011c75244682289109a47180c68dc0c108993456436839e9a27196432a852a99933324485469f8d3e132641484c89a1f149432e467d8cf219f43834d0d803603e2683cd190a3206b2682c349135533a6436914a8cd333a4334900f0cce4002334c6650cd24012099c18f0a9e04ca504c349141134064c0881a99ff340467f8e249a0333fc1d48fec99ff0e9c1d88e1a99fb3eec1d88e0a99f71c744478ceba8ae1a12674cfbf1f76198c7db492b92560ccc4984ce3996a1bd46334cdf8d3a32d2666c06903f1331e033807c988b156c62240fd820a03f475342c38366099430282c30b0214aa660c49d229132ee03393469973196c07b88c323dd32de64084f2996b18b4658c7170da132b60e7811b20be05da3f9c11b0fe532ae6ef83b11e6531660b48161028d288e37a86eb0d09285e5118c59142d288e19f833d144532a60a1813d02ed329e653833f067a28ba653cbc90692286253dca7b060d279685d833d067e2792650d2950ac7158c2154c939f7e0a1473b4c8987f60202642c7c90609319677e84011df531661a48bb898ab11dc1ce4c4fa3aa073445b9368987300ac2a7925e84fb09f47844c29918602025efd2af0d1214eca2b4bdb823605da5e6c0ad014e05da5dec03126252ca62a08b288837106c4914b85970a2dc25a6c829098d2d1e34f84c2965f02fc07c441b95fa106c5844b258a72009c95a4983969a260c16d8b3a946f170c23f4907850a4012482c60504ad240620c8c3c901f106451344c1898205aa395cc130836250a28ac69f09910dce34d812a826714d42bd8373095e17d440785150f861cac09948ff80ee0082479c26d04f23e6a476c2051dd523a609281210041239e48a841b1539239645c93688e7f03bc06442718e7e09c4727424184920902471c0950449238610c883c91bf00f401c817691bb05a487490510baa103a46dc53120c12366200842691af00cc02a803111592356188817691a7105458448d1914a1b4e09c81768ce31a7436945fd80de05da2fdc651262d16362b382f70ce10f661ed83d90b1a131a0dcc53b037204bc2fd85fd070e16ea467c64f09421a2a441c8831197232c08280ff1c99232e6e881011b75220e9e28dd88027004c441486d802621b21c3c013070d19ee009867a9193004ca3141f7802607da463c013168d160600985809077004c41d46c780261b1a160c013058117ce00985f2918b004c8d7472380261c8a271c01309c52066009881887af004c1eb48c380264dda301c0130c0523060099460917f004ca1b48bb802651b245cc013198d1a36009868c8c0b004c30248b78026477a45ac0132165030600980c09167004c8d648b1802646aa456c0132189215e00988569157004c89248a9802643ea453c013215d229600990929147004c84348a180264222383c0130e0d05de0098176913f2584a018a9e912f0ea444b489b881a46a244bc401005a28dc21548918026220c1cf45af8026065c36186c90b5e449429540738026444c41e859100e606641f890bd1a52449c847808d23f204a40c2908323ad216e28583c28a27144c28683c300160e2230fc0ab02cb41c4040401382ca187c00945f98eb241b492c42458bf20912381c5f518391be629086388de3006c0ff45058a0a0bac17289a08a0b256c1738a78887f0c2c21f4133878a003c09945038a7209bc9f44501874e2f7a1fac891180d059637c81650de2133436a83fb10b505960b2850107ea308a280c5011906140c2688a388a0714046418a3287eb0594515850125f105b600d80e082cb225c266816502da051c95e885b00f61bc41fa8d390e06140c5878c23068a0cfc3598b650a0a2f12381c6f10a022c5c61b8345067e1acc5b68bcd0a0b228c6c7450390b614142688c131286107444f8c3c87eb140c280850507ea302c97b8c0887eb225c42d807b113601e428085051142306449c84af112222941fa8c290e0522960b684cd02ca2c3c0a386f11a6e1acc1a2833f1afe2d945e288a3853a2f3a450c89b10b6)) (q (ReplayFast.packedGroup 6 0x3a432387a90e8e1e349e78107056a008c61c42a5815a029c115800f250608b41e3819520c606b428b8543073e0e8471a884d1ada1bcc03583050b8600845e688a301860a921e3c0ad09ce08ac0079283045a0f1c182830706b6148c46182cd003a092c0104523845a0f1c182800f01ee03bc42e839d074212742918020878f0f1c71a884d0de61f0c5e683f11a5244f41bc47c3815608ac00792831bde0f1c71a93cf0e32066411685e1014222441d084a90a461f0c79490391eca38ec36cc533004a1b623e1c7c3109e1f342d08ab091230664115800f25064b0423b888b18e11f0e6378ef0878f02ac115800f250637bc0cc80ad014e08b49af8ce7073a17c496086f30e32222c9e78c6b078e315408d89e50f0b3dc477482051f790f1e9d28ef11afe3d2a0ccc0ad014e02ac273822b001e4a0c11685e1014248a468c92151a0e215c3c283a5033200fc1e388b7060a222c6f789e51dd23eec7a28fbd1b26382a0ccc22b1a32147c0538069235248a40cc80ad09ce003c941822d0746170c3e183c706091f0e1159215245202ac0cc80690f0a346428f80a72352003c1d185c3179a0c4405690e7116a0e9427388571a0e4a0c11680a1258237bc44589e51f323ba47a28fbd2792382a3c2c22b1a32139c90a922910ae147c05380692352341c05680ab001e4a0c116839f112200fc08e83c7060a222c6f789e519fa2a2a256c5cd03324dd400a938919ce12842568ba48db30ec461c450b832a150c44781b089cf1bb495244ad8a82160a1f1c51f07450f1e391824785962de4166400f8456003c2f8850b048e12b49a983c6848f44dc055850b0a26003c2f8822b26a602b42e687051a62178405084af0f0a091c36c8a290a9a3c6c20084e707c64a541f08f2f0f6632ec92188171e6e14c42b893ed11be4d423c2c0a11dae287c5148f968db31e14799450ba26e003c2f8822b26a63284055800f0be208ac9a98d811a62178405086d8895f0fc486f42c193ee1b42007cd31045a08ac2f086ed0de61c6438e80ab0a16003c16084ad1c5a406428980ad014e0284012853303c630e47af8d0d078e485445b89e51fdd0b0600782c1095b44dc78842c19c5a406428980ad014e0284012853318723d7c16083c79f16080c7f742c19a32485428f82c0801f144c050800f095e44dc6ca8a291dae21d47838f1b0afe10042738063252a0f841f187b717e61f0c25683c69b2b44dc6c7cf331b0b3e5c3c2c203201912be0078dff226e091e1238dde877f091c6ff400f8a2602b405380a1033201a441e8d19242a341c2bc851f0a4a1e140168d851b0e2f3445b8121010600841f083f92026072c1df8a29001e3c6a1dfc3e1204a40fc20083bf095e4b1c8184d859a32147c683921500d2144c0508d95109e3bdc7f18a298a66363a3c2d21506123464292851f0af2341c0348199015a029c6ef8e430a9a14cc5148d87179a22dc1888e271abe381c3c292c71c6528a670b8d95109d142e055871d0e321bcc3768d31045a08ac2f08a29226e142c650cca1040a08247bf4ca19d9a081c77d4a298bc208ac1168d310dda1bcc38c871d0156142c6c280a1226e1b6643a8563194228a436c4ca1840a14dc6504d7d87ca139a686c2bd060932861048d8f1f09158e2b18dcd040e374a627c8750db128a61f284e70802328476a4a179146037a44bca17023a2e4a3e6d3a312b9158e10482051bed142e6c280ad014e06640348d19242a341c28f85190a4a225c28585631e1e37546c38bcd116e3bec4f281dd1d7a313c1fc8f0d194e18cc9638f1308b23c2a2b1cd190a4a146490a8069033202b405382091c363fb40f18d87179a22dc68683f91fd618cc9638a9f1fe211647f4450ba42a0c2468c85250af2341c41e8069033202b405380a10ac6142c6c38bcd116e343418883e107f21f34297854d194210046328edd1abe1e149638f148f9b0f8478c8f051e5a100435a83bf23da28a2285c0a11bba375c285854d07ca10043f8842b005249743e645639a3215e490a883d00d2066405680a7014214dc10485631b0e22dc04183e107f2363c7fa900708020efc6be84d9144d363e0128d8e8ac7082490a883d00d206640508e251b0e2f340908e1d00420f9420080290ac6209a44bcd190a3e341c90a806901420b046ca884f112e3d1c7758fc71c1a364e29b8d91804a30e244bcd07242a346428f82c11bde20f405088970a163bb46c88ef48a17375c1f2850a8583072c1609358912f346428f8d07242a01a40508537041236540e58def112e496440b87b3109e36640128d929b3320f470792f11bcd225e41e88971c4936560cc9359058245ba44bc025005a072c6f793c720b2225c7e74d85874a44dc6c08cbf997e34626c0cd811b2a08146c24d959bf20ec47c44d819b2a08146c04d9587524fba61cc1dd1871364e29791769b2341ac44bc3e5112d363e0f191769b0b3c3c1d88dd49b030e9c1d48ddc997f14641bf45138a2640641d88e2c8a270e9c1d48e428a1702846ea8dd71b023612123c2031c4d003e20082ab197e10ac3e687b30f021efc1c4851319b2142c76b83c3242a0b040078309048e3b926c6d3c31f21139e200842b09ce33626c5c2f705e228721dfc42b09ce0efa6c3d05f060936160558dca9b070e540104d81a5e210042b14d7f83aa2a2a5dbc2f705e2) (q (ReplayFast.packedGroup 6 0xbec3d4889715ad11b60078975162a11b4116801d04561cfa236c0eb045a003c579818101de0074115804500aa042c58787430e8e1f943d483690dba1c3c2368b1d086610d458b88290d36132c697883d222a283a444c88907751cfe1dd9283247a1c74a1584e71c6a17c4953886d074617346bf85410a5600fc30082cc8e0b326c3bd92091afe1c14448443d8e3a003c00e822d0456121c55e8ca30e7e0eec652843d11130e4c2a0889105f62222448c71d060235fc44885f08e7f121c007801d045a08ac443864f087a326c2a0877b08fa0e049048d7f0bfe1cfc2d24ca386b609940da8ad6989f38841d8900081df316c05580ef15f344dc55dcabb15d32ba478281df1c492ba60f081e51ba52aee7dd8ee903c6382a4b8d1371bdd216642c8e2503b23d5a42cc1e503b637a239ec73d1dd23aec0ed8f048e7b313c0f081d31ead15d6007897281df03bc05582cf0e790ad6389836281df02ac2ba822b1b0203bc89b93e110b205ce1168d0d226e0c14183923d179a0e6425391e702e60ddc03d82b482e721c40b983808a7f0fe465d42b5a4f248dc7a741738a823d3a077c22b015615d494193e104564a0c1168305060e35b407782b501e605cc1d142b5845a0c1c1159283056a446c27340ef845a0c141159283003a17441c7919d0a7e03bc24e80208a7f2134116830506b60c1c00e82b50f921bd42738ce91126161429f85c08aeb0b3c05585750e7b3614116822b001e06cc9418d3119fe2be44b88ae91af62aea2bacd8f0156003c11684a10aea00741158d851946145c290923d0e79363e055800f0456363a6c8c00f2655363e6c08d85250633fc57e4d85a26e4f826c0c3bb226e4a0c9f04387870e160429d86c30b8135fe2e685cf1a81316e0078a4a98a7099462d81d903a6314a6bdc1811a4a43941b04ca5801e221a62dc26518b607546524d539de23f5c0f18e109a5734ac57a82f112ed34ae17982f712dd1e3e3c78d2498cf51443268c6699fb17342e7888f0aed33ae0d981cb115709944554ce98e3234c46748e3499cf4a9c315873c999f212494191e699572c744ba8b1b161e328695d89f090ef21dc4244c77801e268a2bacaf312ea2c545668b0f030215d2637c4d1162d31b638786b922f2478a5dbcbb713420bcc4d94c559a264c32627cf4503ae3eea5fdcd13048d2e7e1c983950d3d2e4e41484c4940f3c0c71181e3200d27fe6af89ff067e281a5bdc11b0be5003e91e800e96f3007408d8146954f0cc44ff4a7984920c62448c679112129ce18a80c304b527f6192833d13f9294e2d885ab0bde515c67586c3070d287e1ad905f004205dc06182cc93db2a1416f8b7a93534e8c2a4497d9c263f740f18ef2917f0e5c69848978fce45aa448c581111d0b6e4b08a7f05b629aa445cbfb17ee134c51247cd952a2a7c26e89de8f87121c1dd8d3a8cdb2adc4b38a8515462a9c17a866c8f2b23043194539804a14e461c43c798ba0f1c17282ed13510f1e1e38b708e7f224c382c6570abd1b662e1933d28ca194c44945438cae34aa1e3c2f705e625f2152c35902ed008e125873e801f44dc11580230e3a17c49a98e350156003c94185e10142150c2f0822d001e08ac94180ab00461c742f885cf26a61bdc2e682c109ce02849f683c7054a279403d91dd17260ed48328c6c854b363c15285331e0d150e32f87950ac614c41d0852f03ba141c61c881f004a1f5462783e508610b0600e82c08a6350cc1049433040a3e121ccc7190be21bdc9ec42a59b1e1b647838d911c4d066671a88be832b1bcc38285f08047139c115800f250608b41cc8305060e008c0ca81ad056a35b428b803f1b0e0e8c42e849c804708b41cc830704ba0c1415582a5074a0664055822b001e4a0c2f080a10a864fb41df8d8f0db200ac2a78d530ece1e0c39a8757102e013c67b8571004614c472d8af11e6d1b665cf8ec4877f0efc6ef4543845a0e6418282ab054a0e940cc822b001e4a0c2f085430db214bc3ca81dd0a9e41dc6a947959af608141048f3a8db3150c1168399060e097415283a5033208ac0079283014246549e494328a8706640558562873344dc15283a5033202ac115800f250608b42f080a11bde0e6436c884f258250043ca8d8f094e3ca42a18f648f2b129c71d46d998d63bdc3ca8fe30a870094291c53318710e66055822b001e4a0c6f784e7045a0e6400e884f25820b2c3e6803f0b4221742f88719150a2adc17a8966873302ac115800f250637bc15283a5033217840508c6b27fa14bc3ca8c39004a0ed44468ef0854b44dc15242b59d8631da152c00f054a00fc0cc80ab09ce08ac941822d056a0c14123839927da0f1c5398a7914a60c9466743c799560efc1d88d848733003c15280ad045a0ad4182835b00260664055856307420f1c71a83990e3212a424788971f02081478043c7801e0a94056822d056a0c141ad801304564a0c05585230be21c6444b83c68a4708b415a830709ce003c152803f04564a0c18282cd052202b41ad801301564df44f683c7a7c22a2a1d0c3a1076250ca1d0c20504124b4215ac2a5003200540cc80ab09ce08ac00792830bc202848b7888b18d60ad477b8f510db23f8a15ac0ab03320a9400c822b001e4a0c273801522de222c6358def045a178405093fd0a5e0ec4547895b14f229a40c0871306d2) (ReplayFast.packedGroup 6 0x2b0638b8684898f2ca42634a8396e2298417b89848ef3177c4604743a7262722282cb6f28e2249a1e3d20312a50bd63a185050ef22d22174c3c705d22a0c17a8ac095072ccc5414af7917634e257ac349067a2d42569c40d10f12b162468b6a957b482c1804ab38b1e162c33e497b85c225ea53eca7d10792a8e1ad8d449543176494d44458ca222fa220cab3088a110253ed1d7211d11e62c7847903fd29ce4e4848d185924d649a8bf1083a2ff2510c6f50dd61a0a306c6fd0dee183462149dd94fa2a8c1a089dc901f28844078a348e7f007402b873f0a5521e655688791539294e621840e94871bdc2074a29976e501250cc6f5048d27f635488aa93ef401474784651ffd26a64d4827f04ce39ca4d4cfa304da3a4a35bd1350d6d1dce41987732475235e0b787c90c111ade83880570dc21adc90545b7802a235a2d7c5b70b5d01ce90d8072829b13440a6470b8e1626a24f4cb5f1589225644a89e88677357c19d49f5875628a244ac33713f91dc6300877091270bf444a4609803a224a25bc60914e50f7625b83ed0a320f7400d851b089d27ce2d885ab13cf007429548ab836622aa4d5c00f045d160e2c19438887705e421d49a985c62eb216ec71505b907de03681f692f30794a3b496d8cb64a3a4a3c1dd24c122fe9aa91ee914f00749ea4897828604f445848919f1e40447b08d79203513862708a2a911309fc1408e8690ef065457a4867813e05da42bcd2b14852136140826b1dc120ee17282eb135520a641482e705ca2582414c98505e229823bcc2f112fd0b26164935520bd1d163bc8744903b35740cb82c48f8b0bd44ec478f954229f417a895e8ef335bc17882f717a51d1653f8aaf05ea25823a1c50514b91c3e5e4834714311c1630592c710cd1b869aa916e8d1b121c9d8466f818605da2e5c71d0d09138626e84e11845093e12783188aeb332c7478f0104da3e7a289cba1092e2ea2285c6d710e613ca265c94b1442125c515447986260a9a100c1cb0a3e14849638200887b030441d437d903a1c1a077cad101de2b0a0b9c17312dd0cee3828afb15ed08b638c86d4815302a4579422b8ba6501a10bc075004106e61be896e833303d46a8405595fa01544ba400f801e316a0cac9f306822c8a077c34113cd01562488b14801f003c1168af3032a0154077822d0456003c0dc8199042e0cec4ba8b1b157a2bf450789f10e261b8419c8ad7159a196c9b6433b8372003c1168d2b0879085e0cc800f015203ba0ccc1950372003c1168d2b00aa08ac10b8199287a25d458d8abd15fa1c4c370804d0ad62b5c70a80f7265619bc65e4199842e06540dc8575001e08b469580550a2625d40c083690f521d1c0cc8181030a03bc115800f012634c494192c10676042c0268afc8677039c07488b715a62b6a10bc195001e085c6988198842f0154007822d037234ac0ca857509523f5c11592830156435a0dcc05501de003c00e8217037202a210bc71d0676085c34286250c56467c89f874514a617c210bc70114a6139a0dcc19500aa003c10b81990e3a51ac00e884d0ba222fc71a858508f233ec28587450371085e007819503321c740ca8055003a213471a8585094a2f7a0cac22d001e2bcc0ca8055001e08b4695822b16362af44ba843d0e2606048d8836916121e942e5808b0ef2085c0d981b525822b5a0cac00f045a0654579428da23637ba0cac00f051a065219dcc6719c50a361788974832b0154396871d001e00741158195287a0a341ad865114a61a1442b85f10b9e27da146cabd162a2b5c58481b50f1e47ca0cac0550e3a03bc007801d032a19443428b1d06760ca45668ae719fa18bc4d488a71821065602a872d0456003c55e8975162a2c7456b81810e1e06d48e5836880ab08b4007805515e505ce4bc832912d902a69948b1c80ab065402a8575045a0c142658307045602ac255877b10ee4a0c14684ac80ab06542658055045a0c1432d830701de02a4086868d141d02a60ca84cb00aa003c6554055845a0c1407b835b003a061402a80a700ea439c1ca83bb02e6404a02ac185015201545ed46dd81b60082289c7130e1e2c8a265c195059e10f663b822b001e2c6c55e8975162a10f438981810c8a0da43d487a50fce21143bc846f0f8a0e0c6928d31161112b69fb8c911ec60754793443d963625d458a8713030203ac8b84195845a003c57986dd087a03bc00781951a6202ac256867f15fa25d402684cb2856144c6b28b1d0d6239141d38e2e8e7f00d464344ad801e38ac57e437d92f20d044a341958dba10f438e80ef0456003c941819501561cfc33f847706fa132ca1585f11aca12b458e8341065227c48ee8ae6899703bc00785ed265632f458e834100f627c21bec71d109a0df471a419587061b7421e871d01de08b400781950bda1d0c6c8807b197a2c540be84cb16391d0e1c180ef001e25d458a8181099650f458e473f801e2bf44ba804d1c7237ac0eb91371bb1066603d932a832b06540cc437d8a7a0fbc1be4199a8560662382c33b067227d236ec43d001e11b657e8975092e2c3a21ec71d001e0074116822b087a2af4651846d09422e944448ba509420074116822b0e0911b6007822b045a2bcc38e82cf01de11b433f923d285617c46b285cd163a0d0419489f115ce34648ee44cb859e0cec3878acd06d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b431fca610a0f25841778aae86c30d8408193a5279e2e140cf898286c3040c1b0846992b231744d982ed12fd0d86081849505cb26ac545423f866e3eda0a8d0a520b611f423f855b256d040e23c919f05ca1c3c0818a4508da354a081c70f05ca197c23c919f13f6442408185e1001e1c74957801d117603ec0d28e111de2354c7eb9457031a297444e895b14d214cc2838579262a205c23489470a9e08444058165047e3e6c8298e7f179e276a07dd2af0c7e44244fd871d1176003c5458b531bde1adc0cf81b3176a374411e8151066e0d8402380fb0f524c0449441038e1e0b9423c919f02061a9e6a98a8a88d33d2c52e86f3221227ec34588bb0c9e29a45448b7d23e62bdc3c880170e964e1c479810682071c3c545870f020611460cf8b5282071c3c08189ae847b25fc379910913f61a2c46088bb15ee22ac327898b0396416c00b89ad04323bac9c384691db23bbc11e84510d4e2662081c479233e0b946e8870f0c1e011c08180ff17d22d4c4998a65176a0cdc38a920506d11c3e17293a505ca0ebc1d68e1482e70d5c0b942e588f2467c53182e510751ade38e8def22121b941148cea8b5b467c41d42e594c60b9417a86e50d6e1702172c47914c6015602a89fb22120b9438782390e3a16b4957470f8e3e1b94345864f0e1d0b9616982eb05ca1adc11c8c6913111ade37286b680ab467c41d805505ea29966f7910914c920ee5df81df03c238e202ac83b078e0154566848f044e101241dc83b150735544c2483ba33e0b4c17582e51bde27ec8848a65131234f441d4a658e3e1b941138cea907720ec1a28aba93ef0b544fb8a7e94c7298451fc96105aa0b9c4fbc6e514d50b9e1738a7e93e712544d5c1a50362354a4c1c983076644dc77a4983a26e37424b7c049149e291400793411fad24364b4896b18ba0bb44b789b30097012c486496f9c7a09ec8318dd892d32bec62e897705da25a24b5cc5d001e067c17689b3139e15a48318f2692b32d44547495392c2125c54f492192b60b54534470f930a124416f8b3a8d6f0bac169898e891f123c17582d312d5123e4a982d5147d11e6344848f08f24f7c0d84479891e1a2423c848f0d12125439d448f8d12123c831870f12e6235c35b470f9506235c9e78c5d033e0bb448689b30096378413b8dd28b832ce44bf82df14b916b645d864f0b81123e831800f0d12123c387873b12e64f3c2d68abb033e06241a28dd110c244745f7804d13a1123e00782e9044e0624247911d11ae2dc45318669123a40ec71c90330d66077c53248d7960e3c0413b8f2a912f324c774473f866e3ba239dcef11f6e0a047ed470f970a298c7eb45ad8b5a4f3a35bc96918ba28f22f6c0bf04b10f1e5a4896f078d17064c18491130916ce54d8a968b5b2aec19b93aa891f123c9e78b85080a161e62e82ed164511e65c293a51aa629721c3c423124d0d766218408846344dc052422fa7660da49c18c3a83ff31fc3878b4a814b02940b9c35d02cb08c4117410ba2261032052c01113e60294628800f045e042c18283070522059400784e72416015a0b2c0a513e63144007822f02162bc418383050ba614ec2f788c1070e174c00e85ad0c12344c0e2855e82a7400c2f39000824b049450f410b8cf2150402b810b0c4e180455e410b80ae00d48968095003a444433e82250b1e1cfa052c0ab014a0c1c0858c510e3a2f7a085c9f3014a02ac6288307060217b438e865118fa059402b8c870c12181490540a593e60294085830507721dea099c423272d042e05280ab174a08e2052c0ab045e256418280ab18a207fc27386b7285644b4838801d059e43d42e987090e3231f40b2807d012a08941f08157112e444c1dc915b221a112c05290011ea63fcc801900513ee3fdc0998ffe814b0294085815317320ccc5e4415398ce082481a903d08b240aa085c325067e2ec2052c04502e62bcc0a883690f521eb43a3873b0216054c07580a5124107fe05589f312b2314411785ed060a44b4838801d08f214f402b8095006a08942c381ff18aa170223cc5ef0bda0c14838801d0b6616b44d58d1315461adc23c8f4f044a157c46b4959815605944ac80ab13e6314438e822f17be174c2d985ad0c0a1cfa4acc0ab054e25648974ca7987a250c20e8c12994b30c424689cc842b08545154ca3882a301a648c9f102262b9a63bc59f0419319e78f8e5508ba3caa518ca31091a252a62dc4a128712d8620a8b6098231ecc9744bf183ae401a5efc22f21ea08e2577caef17ed08c60078230824b006c092817684e31b341384aef97f212344db49ef994e2c4c577834113dd2f6e4d48f04849b09349cd49f393e631425dbd29b081927ce01b800f00ad0e1e2f7853b1ac20e1c3ca865913e52eb6317838095c32b849414b9196e225ec5b88a5705c6255256cc6bb094d19be8d982df15b102fe05f866e96bf0b7c5c84b558a86438a4acc139027e22c2379c7010de61a2a341c6510d050b464ab82d112b125ee17b897a96a32974177895a95ff2914580856715fd299e1758a6694e729cc60f4125859a049496b47058e0a479a260c4c108792d26561896905e228f2152c0c3017e0a9412a4a6396e2298c52e856716a9298e2b58a629667233c44f4b2385a6264a536cc5d05aa29b24b7c2eb05ca25ba58ac71715ed2bee52791e912a5) (ReplayFast.packedGroup 6 0x16744e643639846126461f42e7987e124c61842e5815a0ad60538a1681f7015402586890c5a03ec4e689bd056a26bc24489c50c9e1a2c38f89a5067e2be215ad13700960154344862d01f627341dd83f71576299419f89a4847f3f8c70b81e31ded03ee02586890c5a015417280fb21e608fc2ce864f056a1a2c38f8bd105e20b9a07dc2e522121a2402a804b06c603ec07e81af1bde0a5c55d833f06660d242659453191e0c6c5cd40fba2362e04344862d1aee16ec234888308a2220c344862d170235dc07d4469852e2aec84083330a2511460828101088b07846e243f79bde08e4372905a86c70b9402a801d009644dc6f782ef06c603f607e910e86c7015489b8def00961a248328abb050e0d2493c8a2b02a228c2177c6890c4e18b45c085bf0b7650d42c283f707760104570905b0d3e330c22242e580961a24316805519a6308c2468c31119e1c7c5ea82f105ca43cc173c8cf0e3e44dc6f7828702a2323c93c910b040a220a172cc23091a30c4467871f17aa0bc4344923d1fc6385c88781e3035e3bda15acbe9092e307a143d45300f608e211fca730b3a308c2468c30820f188c284861c80ab223402a804b12c2041408086890c5a227c558864f0d161c7c16d8a7f171242c419f8d631b7d02be2ce870d11010156025868913f6183c316889f0c9e1a2c38f8aad113e258454f8ab114fe125c2ce818127660cfc54587a710721afc26d84df0d7a2a544ef807b10f1012e057804b12d201544d5804b14950156057933b009708fc057804b020e01544d582e9077644dc15a84ac80ab01544b04107847e02bc08382e9050e08a417282ed12f6101443442e5a802298420282d0856b08a49414287815e01540838b7112ca0b4c4c9823f05d208a46b9410780aa08fc057804b020e0eec89b888d1bde4a0c82d8229130a26940cf83370e260d8c43087a90c1e1e1c143823b273e4432083c46900ab02bc02a8c5d020e0bbc5304107815e015462e8aae80ab012c057823f00aa11441728e111fae078c00783bb07064c54228891514c2041c552838d153a105c54a83fb2169041e32280eb08de1fac3f287af0e9a2104083922d04fe033455882b513be30ac53f42e59c223f5c0f18aae80ab08fc05784c705ca08fc00780af00960eec89b82e71bde0544216920d2216015446544c785d23174a008a6105a208a420242e7a80233244359150847f02bc11f896905ce067499d845085cf02bc11f896905ce354c52542e7815e4cec11fc2e7130a0b9c5b79063015e0b9c5b8823f0ace31747eb8def1c2a21a40a880ff241a3a0a173c23f015e0b9c2638c5d05da273a263c2e7047e067c057925508a10b9e057823f05ce317417689ca85cf44dc1734479985608e2173c23f033e0b9c2b38ef485cf08fc0cf845105ce11a605789ca88a306940d88ef085cf418c173823f0ace067c77a4365814e2282173c23f033e0d9411f819f20c60b9c05780e518561cfc5e942e7815e18dc11f82e720c612640cf8ef90c2a308a1b2d13711950b9e11f819f20c602bc61f8ef90c32308211fca61015e141c53082e505ce08fc53f42e785ca02bc530896105ce30ac4ef80cd01ca39fa173caad14c205d45588fdb0b3a35247ec42e5815e2232168c2d112ca0b5c4ab42d185de29b2057c2e514960b94530804b015e4abc32882e705ca1144168835f06c9114695786510c961784344919f074a3f5c7088ef10a6611440b28211128e468c7a544519de21a2422881a50c7502be1728a6105ce1a248cf910913f60b9405784691a7a0b4461580e508f2257c4a2834301a63a3a23ccd3d05a230ac07282d51106282c1398e8e88d302bc1728469105229fa234c6890de627ec38f88c10fdd0d964fb8960815f0b9c344919f05ca3bc41b2845104723edc19b8343065609fc4ec8a711cfe02b40a280ae88a330ac0728e7f04fe3eda1b2c3651f6e0cdc1a28a8486cb1a240d286f313f61c7c460863a85cf0b9453082e51496012c17282e70e5a227a173c04b05ca11a4228836505ce2582234c71716651146172896108a21a2488482e50c1e2ab453f8ab10b3a0cdc0c093b318da1e9c6ac869110722aa46d18129099a131a228c2e500960d9638f8b3285a3299c168436180d20bd610e937485cb012c344919f1bde00748d18689221227ec37286511a7a059495781c3043e08e405683d70776085c5948d2915c108f676882071e01040e327888681f7442c02ac2031575012e02584790096292c0258acd00aa012c4d583c70b5a123c38f868680ab11b4025c0fb14c244dc081805501f64f3c02588d68207015407d93cf009606940d8873a81f7012c02a80fb170a26ac5b884690ad62e1471c81df20c6247207dc04b00aa03ec48689aa81f7015424a404b80aa012c9e78a8b0c7e4e92025d19f00aa03ec0258b851075012e62e8469233e0bb40cf849512d6012c6ec40fb93e60156344810301f6015453080fb020628fc02ac0550b59040e07d82f50dca170449082d305d6262a07dc0fb274a0b9407dc10312a603ea081c0fb1306067c54140fb95161a2408184cd233e27ec8848def06c2114407d860f110608f44d8871f0e2e26845ab89b5276e0d948bc8da286c337bc62980e5157604ec39c814111be2c545ab410382060d8423cc97312d238444d5896e86c311e40818361092a)) (q (ReplayFast.packedGroup 6 0x2ea41868c188de72d94378cac513090e1e1c38b6e8d970bcc4a746bf96162bb41948ae286e704fc6144265839622ac34e81b304ca072c0e48d471156005400b837283bf077c0f28f2c864f29644ea832714b50c4e2c783130de220620bac1750d962dc235ec09502c91ade26f89de8843108454a40a981521adc5ea834914351ade19f833d147117f66a58cf50a5501b603685fc8d6726043ad46598d6619644a446b3867a341216aca6b14c20b544b046a78e3a0074312862b22891a2e67e85f08d0f0e3c1cb84a48cdf4b4c7f386b31fbd196619f8950877f158c1df40f581ea1962333c57d0b5d19760a2807e8cb3026c66b463fa45235c460d462f8ba21272311c4ab0095108621089148c3b239c54541d9a7f207940ec8f3c8bdf277c1a48ab08b7724ac19f85ba8b832cbc46a45bb92620c9449644ff89fe2baa199c333067e2e5a2c3c3311765124e1a4833314250b4616885871721036606c9184888b124c54a4293852611143c245af8a6e43640d4459b8f1e27044de82f7178d14ee30184488a270a8c92482a885a30b445c84509a7b62f82249c8cd122911465b88499130911062b48b1e87a32934528859b148d0bbe170898c846f1c8471a41038a8248da02ac1c302c9012e02a8a4b088244dc02583d100aa040c11b8689110e11b4525801d1bde27ec88482390b5a0bbc3cc83bb0726223c43a85928207015411b871f02061a2a220d13705850f4689b83d100aa0b0c52543d180aa08dc08192ae850f13040bb423780aa4cea06cc66f08a225da02ad23d01b2012c344862d226e01541618b81046e144c1c08287155a1eec4f28152858b475c43c40d9a47a44dc02a804b0b5e012c02a82370a12144c06c825d0b7611040b2884f04224b041e881830a76167c4ae807700f60fc41fc93a30dc22f349a282c50dea092424945bb8a26012c9eb822700aa08dc16180a7047a01a468c91a90a321494251807b0c664eba289c0550096144c2d7c5ad0479144e11b8233042208e402580550586097429d851307e22b4a29dd0391c763d947948cf7250e4bb2289c085185616ca284c2c304ba38447788fd71fb231c467b85ad0eb23d2c836854f1b69136e2ee85ae846f142489b8236858720ec6a9423780aa08dc1618745274a1a9a161c23709b6003c3908229179e4b549a88c7b01ad08de26d800f003a144c0b285d30a7617bc29e8c89046e0b0a29dc4db009616b402a823d847a363410482051f0108f611e8f288a2708a494183ba89b7136c02a851302ca31ec29d45af813a089229dc5d304221784273853b1452213c71584f90dc201a4112453b9c223bc47a593a51fae14cc4a3451389b6003c02a80d90e422f3c96a8c7b095a50ac71a8d151c562a2a26dc0550096097426d800f0a26059442785d307a2025411280691912139c3704513801e007402a80d900961c845e7948925aa02141bb85f10a76229c47593ae89f34b040b790ef0cb20b2a26dc3a50bc238447788f4b27ba3f5c2998cf70a9e3392202c2df1705015689b851300aa4432161c01507762174660423787760e4c82d82c3216101560b9851300aa003c00e804b0b5e05442d68405284a223424a82e5247a08dc09c813f09f221d462b8abb11be32e489d9323109e4d9426d833f064a31ac023892c880b015428985af02e6003c00e804b0b7610140e1865b197208a445f818b00f2419415445bb8096416c14a82a88b5f37bc44645ad8432132c0b282412429114617b84508a770b9406d80790041144e02a85098e3a007402586890c4e18bc89f85f1255e193431386091759141ea29816489b70cfc192899e899708643c544c78e0e21b432e44978f760592249d307025512260b2823901220892234d1d70465111610382091d910fde57083ba86c705cc172c0df25fa02e405b8bcd00f90a4e6ba8ef6847f42540b982e48403061c11c4105a7ae08ca07ec0bf04b503ee034808280ab015402580fb088a08043a28293047e03f44e489cb0ace0b844c78241133604141fb89cd06664032082cc2b12960cc4915866881fb0bdc082810105be03f461d8b8d0b3a090461f8baf18561dac6df423f847e27244e5856705c2263c120899b09b60fdc72181df1e650a4e3a28363052611a44e582e10912263a234c2f705be12245c64363899608fe17b810505be30ec5c68241175e124c61f859d1c8607846ef4201a26e111407d8055047e08044e489cb0ace0d8c77a420180aa111411f820111060d8e1048aba84030154222823f1bde03ec025836308d22aec14b82070412443476490b102a201a410c820119990d8e02a8445047e03ec92a859d06c511a602a84451bde03ec36b910d284a0542222c0fb00aa012c2348745226e125c22289c913960b843338567131e131c120899b166a136e6158abb0662252a222c105020211144414497892e132e4e489cb05c2199c2b3898f098e0a5c24444c79e6a077c722449785ee0b7c5c68241175e124c61f83331575124e615876b157511a689b805508d2272407d89cb0ace37bc77a8abb0406340c7bd4469a26e11a2244d0b1221911a602a81730096124c2348489110614ec6f78629157616bc101929f2215124e02582a908d311a4244c3fb0b7d11be5cf913088d301546f780fb00964434602815107de49e499184f888a30b844c743f79392) (ReplayFast.packedGroup 6 0x6241ab85c30da50ad60c4835713e50a66053831703120d5c15a801d0532089c14782ff06ae036c10b8075027222e40fc85c32802129c91e823d149527ce05388a28e474834852830315260382172c14505c90c5e0c48357118905ae391831702d6162c851446d88da12b24f5c2fd0461276e1af816493af2eec0c089b681bb01ec06e46b78d6e2a7a394c0250e51272e23b8896938b00c404f40c982d203224e0c2bf039526fe0ee933e9377237c62245b38b5a12b2045cbdd01162caa1e8c5b307a126d625584ac84470afc11149b3895638e24d8c31303f126be1f9817e935b01ec17241fd8b1e07f220fc41f15f926ae138897a8f171c5c40a878b196126a6666811d242926961fd83f90dad26864d08f1d050639424d0c28104fe3a7a4cfc069235125fe19e937a811f0e5404748778d5e2f8a0cac8770cb212640ca8bd90692287243bc877093206e220fc41f160925f62aa90e0920b25f481f441f883e2c6244bc03f01f10f8e15b82a4811f170c809408d811e024c1f1808c912b2254482897f112d266e23a8d1a933323946f649939c3e1154714487fa7ea30ea396c87f1529042e085872c8d771aec858498fa65e43e4568498d8a5e179c6808d66931701a417a822706da05ae64a816a9313065c020802093072c7426f89f092fb3cb41028f9287430e841d8900c83bf077c4be46f98a2e1be2382c70521610c461108d3680df01bc18892a90bd926062a08d1092ef1c0424240c38c02030a4afd361143d088e111870686774e0451a40ef8676257c077444192ee2bfc9a0844091f326a447c8bda92ff2b7419689ea920b241444b435b86b650820cac195067e0cf451d497b96b62d845b7443f9f1e3ffc7d690351e4a40a42be843e90ff505454547e58fca21fc3c24977949e4d0452248d3960a234c58c435b9e5a074c7b3412586b60492064c16f0192025a433c32b068a29da2c3c01d20be219c16644938926161c51d496f864a0cfc53b496ba7da1e7410393e0866b27c458e833515cd03c63bd80f092cb02140a18c2892bf2bd44ff437386e602121ecc3d90989257657293e092b709c4530495980ca027a4abc017121d1ade35b8ab092a7174c9a8494b876a102a26bcbab091a266a26ac4d7144a28e426a8a329287038490688f2927f36fc74981e31c9d24f67aa8bf11e0524de8028ff708ba3a3a475c8eb05510b6616c8b7683bf077c71f81e11bb524ae1c78a528eab02cc22d875480a3014474847fb8ff614cc67240519e0609b47d0400d8e6a003402848e596ca2dcc2688b6c9007200c495465791ca49a221fc203087d11f632b847c926b066c8664933830a32b2498c1971959111e28d8446925b06145bc492b8ca2350a2d4c06b0b5110fe133843e8b0712842c142c18e2e0b02488c2cf12211e3e3c78a2a92532c7458b84d913e10c4e17a831287eb0fd449c49218bba243c44145158a2a146c890491d9f9a3f147bc8d791e99243e1c8888e921b2c641e7c3cf1245042617b8108920f37bc43c4905868622541958a0c81c7457c07148f3816e1212473d0b1094d195693780852322096a189c3130e0d095e5db84da84ab195458240c384ae09540619114912f22545a08aa71585222693780e08cab248c2118b1888a311445b2427d8a4219549ac42779112239c13b827d1c9d09de13b82751cb9222644b88891df20a0c72647018dda1c02473c27904e609ec74b48d7817e094a45dc8bb18964d0c72a44d7a6f2135a135c26b27c111f61c9847c919b233462748d5a2920eea466c3ad075e3892465ce911e060a1480548bb9d1e241c780488b91162d4a453cc351d5d016e01a805a81371034941809a9143115c2318ffc913b3a9481b845d2051145695c811f0a290a1e23a8473050d223e04b840e91172dbc2128926910b4bf493c84029107008404b89be8637092450c831a89af300426b8c36910324e44a184d112790df6414837c899f04ec66e4215899e0852191c32313ad026e205840901364d4228ad1212572148428a486791be0af44334133826624d2436c16d01c2417c05d82cc862b0ae415d831502d605da3f2c7e510d921fe1418e5890db0a04420ce4503aa3db23f2c2810ed7078c0eb8df284d721043f2826b0ed63adc0ee8ee290d73c1478086631e11218648589bb083a2722099c133126e105449f485d994e18548ec45478a8e2a52426c943084630f204bc09710fd206605f881890834f843f2878489031c0424041419dc63adc0ee8dce8277050409d817690770bf425541238a9e048a18ac177062a17b241cd05f059904ae5008b5909ae2d8a01dc5c302560084242803b02ed20a637b8b548fd727f40e647e584ce0a0470481e31f65085610a888a89bb429488644cf9116133c26e8a328f5f047c2624791910a0c123c7ca3909a228ca25bd227096d13862708bf68f171a7446444c1a506072c6a394070ab6059c0b484c109090c361868c228e971d2c65744b78396351c25b88aa8f0b378479a81dd1d8d1dae6f0826b1b9d1d3672c82831e69029617f80a48e97213479882671f611cfe39f874b04d62f5a3a5cfaf04ce3caa39fd0051f3e09bc780473b946a243c20e8a268e031bd437e870106f90a9615282568e5b475c82d84da8e270be4118441189b6416c2084387870e2d6a387cc8b120a09c2186cb87182a))) (q (q (ReplayFast.packedGroup 6 0x6600c890e915b05cc45a488583fa459a400c0391001093e090824e90db01f4369c13f02e61b4a387c25d0e1d19b6a00866c8b83065c499435986b217023dcc7b91109007e00f886c8db306146a84529803a1b62223c529088d19660508420837319640dc48ab9946307a43ac80f06622e8242dc85b1f8e0ea470a485b874e0ec4706484388b23702410ca991042397422d8f22904311642328e528ff74f5c0b2414f8e1a053a3fad2d916311f8e5f6890118251d9e4c18b0e8b27179c62444d187ea329c268888118161074619457182b62272280d10913f6164a0acc025209e1f8c3ab841d182101763fa87671b923ac463d8eb30bce056402e8e9f0ae200dc5de85011d3105660ac87f58ece1fec6e447eb8bce10041f28ced0f9e20923b3c7670fea3ac23e2c081093a04ca3b3c7c5226e39743b387ea8f8b3ac43e2857103c629322b8c7c5001e210c73691270ae23acc1f0882107e23a7c2bd885b1b9217843b38c48908720842b88eb3226e39741028a4a90433ac442d8dc903c61f1689b8e5c8ae3216c6e485711d62078c88d8e5c8ae33ac442d8dc90762178488d8e5d0f8a14cc6818e6d108615c4410876110ea355a421ceb110b6372488d8e5d0f8a153474c928307f6210a43ac2031d2d216e00787fb00bd210e00785e11086372410c8e6d033a3a5c1018eb103c60eac74c905b1e9e28f413882b704ed210e3fd926a8f9f1f3c21347fb8156210c3fd88170f660edc74c83a525e24ba474f83ff10e91fee75880ab226e39743fd81d7108744d473147fb9d620edc74c91371cba0e94055853324b2178402747f58bce1fae91e8eb28f8b398c0ee854f247a3acc6da88210ec2355c3b3c2091d2d1d4e2a787fa87131efc3d9802d0802216c1c447378b8625da39ac72104521faa0c9c193249d0b1e8a482c68e6316ec492472998ae08ca34ac1450dad19be3e289e285c719bc4b38a6f05c62ada337c66f16be2742337c2f705c22652302d18d277e22a22fcc0ab00be17a602b85b782e616da2dec23902ca174c112458582e622ca2b9c66f1f7e3ee43578fbc8a7b31bc58e450b81e244ca27dcb051246105c5844457821a3582215c01d017e096415288e923050ff65bd8a16854b181415240ed8b0a03b21f7c57d21a649b21cfc5e71de90da613b8b7086cf003c526435186a21d4c4ea4351819a297a0a7c5c90b3a053a179c2f305e20bdc5ce42f3933a0bcc4cb42b386a20aca1b2c96f22510b5e79084571cad07c6005802903e208440e642c58dea1bb445589c085671a5427d87f4854701340c087150ad250641b441238e2e142a027c2c5046500be10b92fc800344dc7738fb305463d0c0eb854f000238241d885331f4e00bc2f08571128e208410887611aae082410183651f6900be7d980011c1244dc77382a31e860ec4299802f128e0844159402f9f66000470491371dce0a8c7a181d7076200947d3802b005e14cc2f38fb51a120acc108840d193e048c3b3878304061cd43ab8f6f009e33dca2a9095083a0d148e88c12856700bc1194001805e3ecc00083a70ffe3ea2000c3fd226e3b9c15980271cea0004017801d05463d0c7d9854f03ae14cc68b85e70ae2205c3d9878320f608443ff8fa925e20e247d583ff00d60fc409389c511ba04fc69942b385463d0c7d9854f226e3b9c0eb8533247a3ed42f3857110421d8497582091f4d03b629e83ef0b7900be0558fb3073e3ea41d382a31e8600bc050854f226e3b9c0eb85331c1215cc012804f279630e41b387310e6e17a43c1882123924a3407682d705650e7e7d9839f0762326c704439f814244dc7738fb30a660a8c7a1839f1c1215cc0128faf18720ed42f38c7b1f690e7e1518f431f66153c89b8ee703ae14cc01b8cf3076e145c29e837b073e3ed41f083ff0bce15c4a3f842a8ae702841518f431f66153c89b8ee703ae14cc70480250056013c9e587310e6e09743c18821239215cc42182ab0cbe0c0c7ce43fda47a3ed21b2d1d31edd0a8e7d983fd226e3b9c63e8e0903c60d9410c8f6f226e3b9c7d382a304be080c51e43fd86ca08647b791371dce0ff41018fa687fb44dc7738c7d1c12078c01285331aae1d5c3af87590f661cd48368a13226e3b9c63e8e0903c60d9410c8f6f0422355c3ab876f10663eac1d88a4500d614cc10f8d170aba4754a418fb50afa07c4005872907fa02844568e7501fe0ed47d743ab8a66078c6ab83ab0bf126ee29981e3075600b4394436598fa38247d991371dce345c4dd8a1901c70974138836501c526ee7d991371dce31f470481e31f4e345c50d825d04be09c4941813f0272059414c8d47137633342fd8f6f040601244a186fe943731f47048fb3226e3b9c50cccf70eb241b43af87350eae1ecc0f180250a664a0c509d2211f510f5617d83d48b97139c2e5437987e20de2506c7070cf646844784a0b860e282a3c9c6ed0f25282e174910d094e0692476cf7311da3f22500d26f04b127fe34e86d493fb266c0bb4199803a06624fbc67f1a21182638e8608914b381c70086b11c110d6ea108ec106b51c0e1ab88a4862b1a0c18042a5862a0a922a5c51b0a2e152a342c3750e0519360c38357015622c225cc4b90879192e007805e86d30bc41b446098d0a17c4325864d0c111246075849127e127ce3489198856b01d400e82b523ee) (ReplayFast.packedGroup 6 0x5cc0b5406d82e601b24b1c173141912e60b984b881c705cc071495b82e626b20ccc17303311e2e0b9878a854b05cc152495582e6285a037c17300dd0c460b9831091af05cc46b458782e6161a189c17306250a1e0b98286899f05cc26744c182e6130209dc17302751c3e0b9870e903305cc40c437d82e60df229dc1730a75251e0b98ca8927f05cc61444c782e6131a2f6c1730bd902fe0b980be8db305cc36c493182e62aca3bcc1730ef11e560b98794924b05cc6b0491582e634d22e0c1730b81237e0b98d388cfb05cc33e48d982e6351a464c17311bd195e0b98656918f05cc49848c582e62f32009c173002519ee0b9867a918705cc46448c182e6231a363c1730d8d17ce0b985f2917305cc46244e382e6138a458c173118522a60b988c0914705cc45c40c182e60302402c17311611e860b988a88f3f05cc451470782e61c1a0bbc17302ed1e3e0b98d228eb305cc4fe433382e604e436e813f00250c961998ba7064a2f0a301c78f23da320c60c45df82e6177c30146db865a016a272c36f0cfe1b5a209ca8b122a109455643dd838a059204fc173245e027c46243718826003c36d434b81ca0c2e1a18267819a016a0f9c11b0df5000e18582670a6e1ad42be834b0f3e1e843b7875d03e6000c0d442a7a26e0a9a02dc05b1d2501ce1f88cd480b70dc474891371c9e016c6df923d1d2a14dc1b385e707d21d646ab8cf7040a09747338073212a3a2c096857b07ba205c40f881b0f66201486090750b463a2435586af00ba15045948e8d17961394229837f076a3a3a1eed1371c9e016c6df87591aae24fc91e8e95040a399c1d885e70a6e359c14d83dc8eb344dc02d893f247a3a546df8e4f06e23a441f483b10bce14dc3ad8759218241b42918d67053624921eece89085a39821b8c3f906e23a2c1b38cd486e348f474a85e7226e016c49f8dbf1c9e0d9c2bd83e5189208148938e6680b70dc41fc83dd00b60edc74483a5247a3a542f3837107c2359c40f83f10faa236474543dda26e393c1b381d7226a398202dd1371c9e0d9c02d837107c248f474a8e9107e23a2c2bd917d00ba1abc1b3898d0ffe3a2202dc1d700b639821b8c63d21a23a3c1d6923d1d2a179c89b8e4f0a6e3a242a683710ada198c832805c86e315341b883ad247a3a542f391371c9e14dc40b881b2182251c73382050a4630743f583e91d163a4492183dd281a01724a3c367224d243e022804a8a4708149364367928e44dc0558dbf1c9e00941d280a1247a3a54749893f0bce148c4fa8e611d120d9c102890e928f02ac6df800f247a3a5474983b10bce44dc49f8a8c924b3984744890f885a399a3fdc7fb046523a64558bf691b726f44a280d312a9234e1bf851b242d0036142800c87db0fb41ee427d832e44fc2e9827d04551f4e3e98e5e8407234c10482031cd5234e72d82071c9121d625083ba8fdf1c7487a46a18d421a743f7477d812e102a380c6010fdd100e380840288b700ac3be866308b521be118836b11611df61d9886e88b7446422d457186a6191c64b4509801e258a22dc1dd11b50d5e40a943a8563388471e86b11c75056e2b8815b08ca116c816423b815641c2111ccbb179a25920fdc5911542306a0dac10b0465022e0da808b001e1fd20dac03b247a089c0da9137015632fc4b541b5a26e0d5c113836d036a022c01d923d001e02ac1df804d0e8506d60078069099607f4111408b95fa44dc01d923d015608ec04582fd10761254256408ba47a44dc57e823b015600ec1b6822706ae022c256929712d601a44c589b0811748f489b8afd0476003c5f087430076089c9b382ff01162dfc5958be916a606d407481fb033e03440b483171c8d08ee1b6822703120d5c11d84cb09821294284823c8477089c162928305fa20ec15b8d3b047a01a44c581f883f72bf489b88e9007648f41678227001e06d46ad877d0f1a0ac411d8ccd063233bc03d8874807744dc14c923d001e292c469807b00762ab44b081fb087b167455841fb953e277c2f780cf1d2900ee00784a3044e0db491e896f0daa1ef40fd890f06ae1a6c0c493bf014e10f48c68967003a01ec03b8947124a00ec4ad496fa486259e91e801d06da089c1ab86d10dae240c0fd80a7134a35a403a8ca9128e170c4adc299247a0d5c25382ff05fa19fc3c5895a928f292c91e823d113e48f4525823d121e223400e9445196224ce9219102924b06240538357018202fc1b68227247a19fc2538ccf0606099431883f9003a20a436a490f953a003c492890f1519249620c8aac921f106454548e9801e104a469c00f094522d68868574909b01d409c905f17990a2e066833905151f163318c028b0314ac87185810da90f761ee838088c7234c00784fa801b009c5929219001a1d7a1a6c3e507c20dec1f083e9203e1f1492190270a6a234474e88b5025a3fd414186b120f23c64013820903521d743ad87a121820d341a5835f0612118c80e83b511d221342f09473224e15f47c649018286266c65448e9801e4e1435f84151641118e3e28463162523460a284f6916b0fa480f87c507c213da3e2c3e507d2407c3e283e1116a05fc0078ff520f23c6410488d2916b490c2ca88148f8b0f941f4901f2486165440a83e128761f12223c525088d22ce0b988d083270dd40c942e582e60b921b9c17306e5)) (q (ReplayFast.packedGroup 6 0x18b438b801d01aa1a748c8831712c644449a943178e2e03544ff84ef23221a7403490cb05ea19f402540d581aa0c5c09f8c2b0c5a0bbc11c80a711710c5e1cb8c7d01aa30ac19f831701aa003c00e86250c561c5c3fd804b222219dc38387a10d8a44144964397862e0354615801d0c4a18ac19f800f0ff64444244433f85de08e218bc0d5003a1894315862d0e2e485460d80692222147c34c89630c0a012c27790ca81ab19fc33c8717003a1894315862d01aa06c4177831722221c1c3d0863f0d8a441411e8397030e089c19f807900ae046c01081470f3e087c1f5c4ad14950e5e18081c509110cfe38b90dd0b520e2c113841102650c5e177862d0c5606c406a867f242a0594119823d0716029c91183170aea2b3206ac01d0c5618b406a833f0dee1b14871839707d608c418081c5113e19e4315862d0e2e06c4443863f12d50fae0c3838b044e06c4443801d21c61a6444f8c1b220a046c02b81470be6087c4b543978c560bbc119807b07010cfe06a801d0c4a18ac316867d222244fc0b28717071633ac44f81b104664d8c44380ab12d5035633f86790e2e437400e86250c5618b498780d50602416c1cb86f728de444489f855502c60cfc0d88233007602ac1e5c96b08c50e5e33f86250e2e437433c930f0c5a18ac00e80d506021c1c3d09445072e022c1e582ef04650f2e1148d0a81ab4c3c07b896d214a44449ca870718c20b32059c0b301a900160028570871f00148dc4367800a204a1a7c6290c62310a19fc93105810c564918afd084a2c62177d23d0d4d0b7619f892e85470a9413841d5804a0754827428b806600c4369425781563232126c3b511a508be25d8758837f0ab413081be840f081c17b82ee840f10144dc41d99a0e081c0ec420f93d22b3c5ae85a116e9083645b85ec8417016c450893683cf201c22441c1a8561cba0c7c6bd02ed06067208f311376405a06ac02701aa06a2087c52719cd03064de86a31455013654f8b0f12de0d7c0c1804d015607ac38a80c1165a26f461182f118be0cfc2ce87a90f4e1eac3a387870f1a1dd4418810f180e171c20a93a90e9e2fdc610807b0302305425088750c9e012c1c9913706ee1ee40c781c102a243b482d82fb16ca2ca4138418f8942175c6458d4101ee160a0c0c07b145626f4178818101560d7c075818f0dde176c2eb81e710062e1c6a091f3090e07748b0418f937a308c19f82f1030202ac1af800f031d0706048822503da48f4105819d27d9063e233820f041a078c0f691610912121c46a410f937a0bc462f87a70eea308c2ce833f0122475c20685dd071e0e441de810f145601d42e0820d03da0892087c9bd05e2317c3d687cb0f46308c2ce812d096a306442984e107d62fda060c005021e030438b896f161e01340f5871501560d3c0c78b2d137a28ac60a809105e2317c19e80eb0f521e943d387870f1a1dd40f3810d1a7e2e1c8f98649036608940f6923d038231dc5fb41c18382301c2e388110d1e32d20f3c9bd05e20d7c5b2819f05164c0c3078487062a012a0e0d1d7081a042c1c783cb247a1a74160418f8182060c4b7804d01560d7c250864f181a2574596410f81821c5c026807b17ee01d403d8185001e060c4558b2d012617748eb895728860e3c3c785c11a5e095a060c6ab12de2c3c02681eb030202ac007835f0b3608bc3d487ab108a20c4060807b1842043c5fb88ab28862cb2060c96f06be166c0078b0f009a07ac0c0822f0f5620c43d488450d561c5405580c11842159c087818f090e012c1829417137a28ac603833d0b8e17ac2ca86d7090e012c578836701fe38920c7c96f001e2c3c0f586ab06be166c0c0822f0f5221143d588311842159c3b48715273a19cc8a68a2b0dc6190432185eb0b32165c4de88fb031e20344058765106e18840cf92e30382079a0c7c18d031e079a087c56706be166c0c087150916129c9ce867300961b8c32286410c860c1c2f588f511ee09742cc859720d103064b7835f0b36003c587804d03d6060411787a9108a30842b380c102be0584087824d0f320e3488b86fd0baa4eb2087c4cd0e2a003c4558bf7145613a419e9197022a3062060c4cd12de0d7c2cd800f009a07ac0c0822f0f5221140558567021e012c1828307226e0304126c48b0ce6191460a40c1801e505c852942511562fdc053824d09d20304227410f83d6159c4b7835f0b36003c5878181045e1ea44228715090e129c8a68b2d14562e1c048833d232e03dc087817683d7003c60f404d801e307c4b78181009a0bc44de4181830226f2026c9bd17c225bc9d987a9108a1da43a38b0f009a15a41518419092207ac0d98b2d180e30540cf809116ca48f416e8c230156260a16ec4db085e1034889859117461a7416e82c11841260e2b4859d1c852576312862b222218b48cf804b0cf219f418087a10d3a07144ae42dd937a2f8416e8b8691bf232446f46158c2a3f924b7cbc5044e2cb24b3c5e70755227629b9155209d0b5e16b845308c2394a426d18d0abe16020adc84d02b63a8c02e48439c6201744218dc2909b056c44e805d08b23a820edc1db03a607847b541db9e66076c762417382e62132111c173044516060b98580920305cc480486f82e621ba215c173085503f60b980fc92cb05cc63c43fd82e60ff2302c1730c09115e0b9845682d7) (q (ReplayFast.packedGroup 6 0x83e100890f20e23842106c1a506fe08040d2820d121a06b4778820f2169085620084271e961edc978420f840208341fd8132841b243c70883b723ae08cc100c90f015638420ffc4fb0c5e095208dc46700e503ee072805a81cf02ac40240c5898633e40934083818a4ce203fd0650a2203ec83c811b01ce43f4041814300fe05bc6078c0507021a5428b8519217a102c8ea81e680ff01fc073912701f624fc0b081870b79079e2228ded185e4fb41f48c0080ff039c08d907901f641941c0807f0a2e20040f3813f054e49a494941e782ee22dc09c81e681cf02ac0a1811b20ca03ec03a80ad014e007483c8511070201fc5e0802101ce231480988b710e2079e82e82a681cf0e0428b80ab20f2419403f8511010613f40a180fb247a1b5c08d80ad014e003c16780e7181e06648ea80cb090e129ca2984a30fda4dec6178c75187904ae8f38d26823741e407d863d247a419403f811b0b9612d208dc01d0702146431e8083217a144483c906500fe03ec15480db0efa04cc055808301f601d4056800f003a41e4288906500fe0aa409c86dd119237bc2a384fd094503ee83c80850156020c28884fd21d602b4053800f01f6050c18987ed247a41940f3821512aa23a44108843019e39a47568eab09c23a6a03fc143010614441c0923d0a2e146485e807f023604fc0ff812b259e22e4053880104d6165a095c695025507fe8a788b8825723945fa812b001e13f44bd412b870e2f94231411b81060e0428c90bd06f6050c03f8c59129648f436b8c0f0a3a146c288812b0402051c08d80430f6207fa100c6d7015a449c0ffc8e517ea118a095cc59181e09c410680ad224e04cca1591dd140101fe0728143247a020c0f380fb0702146c288807f1042210c0958821004a48f436b83810a3242f429684d517ea06a43ab875b0f6643040ff820f0402016c22e8ff8841f408480a9075207d08063588b7283ff410c8118ced208104ae36b84d50b0501fe36b80fb025609dc138807f03fe1354465407f81f60dac1b6807f001e13f4474407f984a01fc032842a825704ac5fa8ac683cf0e0428d81e7089e11d493380c51189050e041814309e5074612e82a304ed050e04190ab0a3242f428e8517215a41bc83290790a2205140a184f107322054111840902de04cc03a85c3094e0b0434e85930bda26aa041c511010641e483290ab20de42b428c851d040205140a1813d09da0f640538489118a24042cc8075001e050c0a284bd14fa0f6c8ee840f23ae03f42c981d104e2083c9f68a608b33003c9c287e101fa164c4d543d981060f640b782228b2f11145f285468b270aa415380bf0572096a1ecc073010642b4100890120de0dec4a59299285604ca100c085010632ec04180ad215a029c3ac88351901020e041811f0a220e0491e851b0a3a0f64039808124d22e4c8ad8065285608043ac43d9823e029c05680750eb233e452183d881074ee4042808326d234a405380ad00ce13245c986070eb116466f691d503bd160e465857f84fe0a0402e4571840a199a2acc9e513a514f629e8b0e8a4f39a472b82051d59144e93c8512887f40d481b8535087d144e89982a6818f0a9c0ad80c7272a182c899913b0ef6096a23cc3f5093247621b2c36521aa44a21d5d23d1d0a0eac1f0851307d23a04921852700b90eae89b8e4d1d063a1429785e70ae214642a0805d07560fc41fc84791cf63a042bd86af0b46209483685590f6239942708d6b1b79156689b8e831d0a14bc2f38e5f0fa615621d5c3ab06f515c61c08e8307e211e41bf45598ab20a6a23cce8507c239ec2b88e79076e11e22b8c5e70af60e9420084270f6e209c00586170785109e3e884268ab33a0c1d883a71b7a326c73c45558d921c1a1d5ce850aaa41e46de8e830bce39341d584791cf10eae1d589f5040a02848938e648aab3a141d28e83076e02ac73c91371c9a449c66a8e651cf608143f54551830e4712293c5950c1e41e47418e7704ee0aa43588b690732179c5b3451387c2149c28990791c9a082473b452780ba147e1f090648a270f842898e7d07d23a041f683e51cf5144e83c8e4d06f6115473f83b9076a3a0c6de89671cf1143683a84010dd21eda270c57f03c608141f2859289bb1fd457e40418aba0104463408d87e201ac020855d032e34a40408405015a023446344b5a0f20aa4602942b0702146c007912723ba129c28980f706e50b1e85883a30ab20b1a16cc2d905b512460759310891748f48c64489827a01d482f88c480ab005402a86e088f30ed402544678156012a22dd4570d8d11260ee845a885f198c0138285164a33443ae850d105a484a1a8c35111b5106609f88b2882b00e44ac43dd934612b219dc537164a1abc3594155803a220a002c5510009052e0138b250ebe1d043ab87d9050a05540a584d921510ce608d88c0865b18ac31291111a790c9e9ca887c86470c9c19189d9065a29c2191c33906450c4e19d8a24845b150400d419b890e137200dc4150e320e5c855918d045a10644ff8d63181e31640cd92232462451c148801b062644b42de804b20b64f9a0cdd0ab082a1c644ff8d63181e18040cd918d0b0210641cb863905220f741654419872e061c38d8d1106dd10561cb8d1108f1101605386d8872f48f406a433f803a44fa18bc2110306444206ac6250c56) (ReplayFast.packedGroup 6 0x121c00e82cf06ee17f41ad820d12d60efc5fa8aaf110225840518a6b06a603a4385838f14ee045c555420d8a7a37b452540c98272231409f8177003a0324242923d041a429c273823286b72c3c4de83bf17ea22040238a9e841b03244848484819303241da84aa81930f9c09c88c5027e004c06488b102ee12841ad840704520832203c01d066604fc04f8233080e0f121f3c1391a4204fc458801d066605dc1ad884906010f1691e85a486b7087c941425f8a9a153c7ae41758f7e0f9c1e2400184be23941ad817514ae3f8400082ad1ed112d628a87ae84d709ac4cc418183024102254d0451222046a248c5d311c511fe00e871d247a1a2a02ac055117d0aee15d91a082870fe40a1414b88b2052a23ac48d092105562e8815488db14dc29141998dd606620b7c15f02dd0c9628b8324888f194c223446980be08c2116d23d045910662a0867480df05a40374019802e006207ac00f01e90ad614e80e524fa48f433f84a71212498c15a822d060603dc16686f9100210621f7c7790a550b262c382c887531a0c38743a7874e1f3a0c8c19107dd05661d481588637090418d446783c626fa22ecd4d103111261d687ea87130ea41c441db83b622ba0ccc6f7097105be0b78198864b14844954287850e1e3a0aec3250d7d01be0ae806e885732cc4904427843e08ca210c5770c11107e33d863280bf022c02f440f83c233942a243f388422a2a1e0c0fd054d0e7e37b915a873304641f98146841f083c6e94207a2ba467c36b4057873e3bda01ac07f040e003c1ed803500ae0f0499982c2840f003c48980570cb22a1a02bc057001e0e6202bc00f077600d693580350a8e11148ce8056806b1ffc1ed8c05081e139c00e9071218e4cf40198035198a0b2c103811a881f04cc3ff846887b701fc832868887430dc43eb8442873314443ff804a86d315044fb428ba12a0a2c064435d8c9e128400e933d006e0082186c407003a22a43d0863a8583117c43b42bf803a1df215dc0e5072e04ba147c01d14a507e62a08601067d05ae9a885f0824b194437041018bbe113a07ac5d30ba24c7a045d137011503764c7916881170374008808b0126089c0808973149603d40fc812481eb040406e8a4b12e600440458093044e062407a82f9024b098c4da40f592e6003c2208011012600741818acd11f20adc15c82bb095a4f8425487e501ea049206ec0110116024c113810105fa098c06e846d149503760458093044e0bf413182ff02d60ffc1b681010312003c33f828f0f3e037420f428f959a004400e800f03a209c420f86f711ae02fc1f0807706120c7c0108167008625f45258d850f3a21544d041018202089c0458093133d040605582270116024c0808263051e31ec4b5428f81160afc14782c118f60dec1fc93bf0bdd0b06113808b012604041318c7b27c20efc1d08a8a857f05fc694828f80f60dea131d283280e103a080c0ab18f604020fcc2f9003a06240b9870282d7089c4cf808a8203022c11380a705fa062417c810112d64f3c11e84a901ee242407a88b112bd040617e82bd057e4a0c346883b047903b61dd918f0bfe4ffa036c4cb0432059463e8abb057a0afc15b836d06d601b40b581f881ab10243be80bb0c19032600e909500d204e409f89350042333410d879e814b004400a80ab0bd1013e893823c802b44dc00a80110772043c2a090ab00220ee41db8015021e013c2a080d5003a040413180c901da4efc05240c986ba102c2ff86010191098e0088015009e0ee40878101076e016c2a080d5015648f48c6828f0732006c15082630a090a3e2a080d520ca007433a82a1272a44cc34d91c12679043e15483688203150483291a701ab23ac31b404fa47a00441db801500b60ee402786890a8244244fd80ab0b4a411c204810f01aa456c43084d11f7204047ff410f81560b02052c957218d013e00883b9002a490c3444015802200541db80ab00ae00cc62d9137014a4bbc02d8031006a21bc89683b913d60b3c00e923d0106047408f894704a6082c5de804f021e0a3c2ba904d14c10a3e44f893d01632394230830c809f02c4027420b87e22372027d04d009d02c644f893d08c20fd2041c0ab21150056147888d051e082c058913700220edc1dc80ab218e005400b8033006a00c4437910d08fe120c68f90f7089e020c25d8cdd127a016c15384610a82419491b83f50a5246321d9c41d18590a3e058913700220ee41478c7d20990a3e00883b9074a44dc12e83b720023c0405590c7006a3d4c02785e10ea6009c2db805a841702c4147805b0e26097489b8011076e0ee400e820b221a02ac896907110de347c51b92c704b5082e05583a520023c040138057006a41347a98753247a054a058d13700220edc1dc80b1259e03c4285910d1302082c45d8b64816302ac97780ab003a02c42a091a111e2015c90583028163016c00883b9076e44dc05583b304e221ac2288027200a3e7c0588057060600d4155904d1b590f6611e83f9224d0ece5b882710a16082c610439981561cec88f83f486d319a4344836885830fd4151c73b019e2182131c05b1f3209e41318eda84470ecc22442158d861552107c19d15d1083626d8d0a840314f444841a5a2ae03941d5411b841e08342f0890f1c2208040d2811b01023f2c1f0837f19e60e947e18c7d0429))))) (q (q (q (ReplayFast.packedGroup 6 0x8f20f9c01d03e5080e101805a822725dc253410585f20f02066c0cd165a0fcc58740cd865628ac0668939183e0414611842317ee0bfc38f8b0f015e306444c842507922f840898ba906de16e40af84be82272c3c1a481130d260c3a082c211019a0bfc08243f3865628ac0668939183e0fcc61180af1832021420e9153180d0fce17f83dc819b0cac07289bd14562d94066805b06862c3a195d45316ca1c7c60f8b0f153e067c1fe8397247a4a443938ba917ee0cac2cf83f287fb514c5b28b0f183e2a7c0cf8c230b3a0d141f9d23d226e3c1a1f3c5c928b10c3e49c830f161d0f76316832287a348f43de4399813a1774215839920fd0ece072898707550e8e067805a82e711c40b9439f97f60c121cec67f0f290e6e454927e871f0bfc001418b86d6062a1b9c36b02ed0d9e00f80e486cb225434e80ee86b70fcc007872c8673178c2594323a47a288c6584267868e099a0dac397144232c2043c3970e2e021c61582fd036a0b2691e8356810f08e41648323247a021a191c3710ba20074a1d85b10b56116a0dacd0b088613bc33881b4863b01fc1dd416f80ea170c0b74313a8860592131c1c90072098a17ac2f50be10c369f0820927d90ac64a486cb128903d61b582a481d305a40b0880480a30fc42044003955a000c55683c5155a003c2e883f908890056074838e8007061c1c58c570452042c17d871d01ea003c91e9137000648540438a61056209c400a805b00a249f41ad84610ae90bee00f8550859316d41cb872681eb03d446142b190ce29441978a4084a7007c84a40f584a603d446b412ba4f204aa135c3b31811083660d823c83cf268c96080d8838312a43448aae83434e3453c80ee829f2ac452a814f14e9065609284a6831f118c4bf831282e70e6c1ce8521152105be03d87b5071a23744b2415790821e1208bc533081d042e0c3811f003e051a06bc36d046103561368e00819321141b3409f803a0ce2043c3970381013e02780ab003a012c1829137013e01dc1bb83fb27460eec3e48633010e2ae46c1409f8156012c183825d226e013c1d2809f111a4f840ca89ee813f003c2df80a1095a0f4479490031c763d944f281a0809f02ac1dd801d247a012c182804f15720e5410b404f81560e9403d9065003a028403a807b009644dc1c08307009e14640ab8c1b06ca25ac1ee4087874a0284055804f003a021c36b8793221a12b404f80c9064634a41fc85130a7e32da064c247261a4e8c5058380813f213c182811a810f021c88684ac810f2abca0089dd010e19b4309903b0bce40f2043c00f0a122a044f092bb1569013e9f08aaf280221ac0a990011c423d4c29c9004803f021c09c813f009e007ca29871f241a22e4070922f01ce2a4c04f83970f2e19e42a08295061a0e8a04fc13f009e007ca29871f010e48340708a93226e04e40738d211126051491e86951442237c67c826b113e1cfc530401f810e013c0018139027e007c3278239003a05bc271401f827234840278087003e288418e813f01ce007404f807b02ca02443cf817702e6225c08583bb06e1027e0018238803f04fc027829d072e1e5c33c88b90602200400f404f800600740a2813f009e02f404f807500f201ac458851508f61df4099409f809e483489b80bd0006021c00e8139027e1b74199858511920eec24a80c9013e035a064c13f0272013c906801d0dba232469083051b0e1f244249120809f013c183804f003a04e406d80c900f601d410b8d870cad03260018239009f013c04f813f0272039c89b8003010e0074064849501aa1b7446480d7895a104a06ac07908850326027809f027e04e407382f90006021c00e83bb0666004c032807900d60ff488b8132813f04fc09c80e7010e007403a808b06660eea027c13f1172027c05380870606066c09f88b9226e05b40018d21003a051409c804f0916109c41c409f810e0c0c0cd813f0272039c45c913702da000c690801d028a34bc880863710721cfc10f928302e60eec445404f8c6e1cfc4728117247a0274666843e8007021c0278723010e013c04f8003053a1e6a04fc01d027e1dec07b88b10665000e14e923d0d2a013c00791371a42021c00e8145027204fc096822928a60be466688d9100a000c1dd8333071a01e40f34003892a08f40248e3b1bb238dc7018dfb00063882027c13f009e22e407080f5247a169409f804f117248f407080f501ae0c1a027c00f027204fc4028087053a027c91e804f254e4432027c695001e44dc00e804f019207fc19940c9801e38ac064409f81b60a740078139027e201489b8d21010e007403c8333013e08a4a298ccd221a38ac91e8695047a03261dd8b0300920ac204fd23d003a4a9c6c3818e810f04fc043923d01aa003c25386810c3643d40648079013e0bfc0b240d581aa021c25340d581aa06ae03d807e822f13443a5850481ab007408b83b50cfe021c0a280730a2a03241bb80d5096a0ee489b923d0d2a243426881ab20fa2fd20d5cca7185e21e208bc08709490326444808106e60bec5024087810e00742e180a380f201fa043c139027e05dc06480bd241a025404385070955021e09c88c506e60324906813f02ee02f404a829d247a1a5400e8097082a22c42398d21059232646668585010e06ac0a280cb014601cc2908543073e44c2051d23d0942) (ReplayFast.packedGroup 6 0x2aec29b80051c4a0094006907d1f0a00bc0d487570ede1efc016803907c20d341f4807f024e401c800812d07da03fc0598ffa8073003466c8052805f016c89b8f0504ba23e414282b70a96403c06192cc8037165400d402d801a0ffc0158ff51066100410892831fd900ae1f88132803744dc0658f04802700b40f8855d1fd9001691e900d001a00142bd8052800b003491e900d0026018c89b8e2500363e8c78285370bc200940368111007200bc0d382110fde43d410c91270eae1d6c55787091eae0fe43c190c10056401c2d181bb037a223435682ad000901b67828e25189201b49f04063803648f480685e1226e3c1471280251f0a14c42be85711892032c47c402f801a26a484a401ba26e3c1491e900d0a6e17847128025001a004c01781110a62425401c836100d201cc0d385a501020bd47fa875b07f205942bd90c1200e10342d1861d0d5e0ddc00d900e805f003491e900d002600bc029c0731fe900be89b8f05247a403429b85e11c4a15ec8678c4910462aec9f0813b21da3e147f680630711004e039834c801b44dc029805b016a48f4806801307c20fa48039065201e14d403f9001069a0fb47fd8455005e0e940528e251e0a20fc088800c80a7004c1f0807f200248f480683e9200e419402940b580260f8403f9001014a48f480683e9200e419471280ff00b6014e2218145226e1e4c3dc80b5113d00be24f8013a26e48f480680a51c4a3c14012801302224f8405a805b005e0fc41fc807b1fea401c4f8915704ba16b42138ce11f0a1d5c26c806302e900be0528e2500fe26dc07f90008053029467f847707e221ea009cf05201a02b4053805300b61e7c0148531002622b400f8cdc805314dc0528e25004a028400e904f0eb643040798763005200bc01040539e0a14dc05280a700a614c401c806902620e944668cff08ee4acc8be83f1200e403c44d814b02e63fea098c0a51c4a028439993cb005a3d5c2168fec80a714dc0528e25004a0284827875b218203cc029876301fe00b48008fed076a2912079c0a5074a11dc959917d07e2401c8078ff50d5e1c9205acf05014a032a009c01300df48f480640139e0a0a2c712802500de0d8429b80f30f62238410c834d242a0c240988039034e004c3ab8fa313521e0405a92791ff504c628c85791c4a009444e86ab2156401c35783fd201d03ce782853705163894012806f1eae012c01582e5200e0fa407981d5148e1d6c86083f11fea0d8c867800102b23fb2079cf050a6e3eec01c81a700261d5c7d187830f020ab40dd81bf04220c2490a406f80da1cf2009cf050a6e01a414589351c4a04440148025034e1d5c3c1801301421ccc4ad847680270a2c0888069126a425409f8139002623247f68f570aa608443948164807301a4782825d02620d9c7dd826104f63e8c807893500de414c07988c5212a21b4116914f0072049455f413184ba3c1402d88f904f20a140378fbb201e180409890f1118904c6142900f04ba04c209dc2b7099504c6034807d0a8208b4966412b91921fc2088cabb27c248f4806853101d7086416281fc81974f8455d80cb01d6403c8be829d20ca198490683f107ed03ae712802527c22aec80680cb250610b487682111f0a14c47d1826f003e109c6948757230e3fd2065d3e11576032c1fc837b07020eec28b91d51002133c09d81cf02560392065c0a5247a403467f8a07019640041dd917d0dae0b0480740cb814a281c7128fed005a009455d923d201a0b3c9f080cb090e0ad469086d7201e3e8c357801f19ba49e406f8c451ff602dc22c8485145e140c4e18c17106e03ac0c981110261015625f805509860cdc62b82e8866f315c25f811b00aa44dc261933b26ca114419b888d033e3ba2261d23d105d12fe1dc864a89071c7425b40558906315c63e8055258211fc42744838906192c1dc811a803748f4007801b184d120e007801d00aa121c838923d218e170c01b848280ab48f423f84a7221a139c08d8c57001e0152241c4e7090512ee91e84e6897348f471a44b7801e48f45ef44b5853a0d9a259c01d0992456c96a44a9803e0d8a02ac2e9109e41c402a44a5a47a1fba158c2b11b1619ba16ec47b05ba106a24cc3f523b21264430448b9bde1adc48e443f82da10fa23dc72b17d9098e8eb826288ef01fc4664473815a231482f88d888e34a0c18e446f86ca0cb465840c18782030221ec43d14950b9e17389cc88b73294611444f913e316c446422f845e113a210c5650ad22aba051cc8f1bdd0006000842102ca024405144218002029c22d4001803a007c0a2813f027244dc237801300ca0ccc49a920d084208e41198c2b0e722f3c10f86370dd613e45a680008843144433083b5084212aa237c45b02ca028e1088183027e04e43cf80130146008222dc187003e04e439c817708ee129a226c0df24f223cc2534245817a11bc22640b5816a0912221c3f911a10a2e055828a887f1cdc253442b81564bba0fec06903f9109e29b81a8883f082405241fd86c205940fe836d0e0d103e354841e880f0adc1b5836d096d0bd639082f487fb163c59b89310cf6012a140c739010505ce1da8172820f421490788a5020d01761fe840700ba0a046dd440784fe0a0c6f043fd80b61b041428dd287e709744b443c1a6de033c0688a028657009c2b8430fa42a)) (q (ReplayFast.packedGroup 6 0x134014819700da1d140c4836f0dde089c94187d7001e090424982f70e8644dc009406d8156012c9eb82e9109e0ac419888e704920bca014c04d01562164014806d27ae215c174884f05621f6c19882f280db00a402680ab10b21d140c4836f0dda1bac03680d912d24dac19a406d809a02ac6f7885900521d1411381d9051a37c2014c04d015637bc42c80290f7603bc0dc938d05e20b7c3ed89ed14122b52026d23d226e0284036805703c6032c0518f7b01aa02ac025849713e201b402b81e31fc602ac1088d2902860d3408381df0ee6134c02640a38156003c3dd80a281ab01b402b81e31fc6082400240a1824602ac05083a510b6023443d40a18156012c0919137001e2c640508be9076a0ecc12e85ad01aa31ac47681111a523b246be8eec8197032c091c0ab12e1032e89b80ca8227159c58d406d815601b2088c1e31ef608147f140cb822248f405581970096003c08981650ff606241b786ed094e004c0658293014e132c5dc86de802702ac01c801311d5044e0558111247a065c10c829313e2032c0098063075504460558622821f21fc5ff41079f9e179c7e840f389121fca06ac0ab01423f8c70b8ef704263f22059c541246e2cdc089405981a61b6a004c12d0105001e00391371ba5001e003923d0166139c02c8009000a389c2f38533033a449c1b09095018601cc12983e107f216940968e1d00b6388c2bd80d527c208640fe40d5867638a42a092371c3e1d5412e826d0c6a3802059c05900120014003923d1c4e179c0ce8b1900d2449c84a807304a604441f083f91c3a016c62c93e11bd2388c2bd80270676226c71480b3183614944988cf10ea609748c740b380de44ec268406b846a154490a4059800a48f471385e7033a2aec5568007247a139c705806906c20bd42d2816504321b844274009801e001491e8e270bce2c640078005247a389c2f3819d001204440594009801e067455d8aac800f001c91e8e26800f37dc0028533033a179c2b1857d00b2169c035882310561dbc3b0800700122aec07982b501aa0cac02d40f38a82001471080f31c360eec22483791c3903ce0028533250643b41088e010fbe03cc0d4826d00b5002600285330bce169c415876122e6052470d805b0cc203ca003c0051bee15f42f3819d0ac601647148007021e412a003c0050a6637dc0ce85630bce0164035857d0b4e208c412906d1c520024083854d1c361e0455d905b21da0aac7008123000e15c2083c0050bce15b434283a5119a33fc64e8e1e801314cc2be85a710561d84404805b0cca382c690810f1c021a942b885f70ac200240c8406b800a14cc2be85a7104a41b44158761033a4f846f4904b25d6153c14d8009032215bc1d2861122fa38a202ccdf70afa16540028533033a06341f083e907ca388c70e83ed248601fc70f8e291c4223341ba85f508aa198c0d18e0b00b24f840db8de880b338a4002853300b20aac15b8e0104de041c12140599c52001491e8e27033a0efc6fb85e7024e01641f083e907ca01fc7118e1d1c4223341f6806b085e264c02d81eb0cb901662be85e70a66169c8b9832100b2386a093d05b1c3644dc6e9820f1c16132c91e8df7077e389c09180050bce2c64007822b00e610242318e1d07c241ac2b841239c52097413782851c02016c00f87c6822303ac2b140d5814a043c71482b506d2035402d410f84ba0294142826f00b64b3c70040f3896a012a076d23d2855032e4b481a4818b020c02540c3818648f406292431029031691e943a818748f45f340b584fe09a46e740b3a7c22ab2037d1d1045a1b5a036ce170bce3852031c975019e2c3a00ac3530029014e00784dd101e014c1a4833d0fc64f5c97d405381562aec67f8a8a80730ddc83293ae805f02ac18e8370805b00b4055822701160bf494180ec805b02ac82d8303060219fc1dd808a80530c8c012c62d233d006e1cb80e480270d8c4ad807506660c72006c00d247a3c1a006c0131e0202946e983af001a45f400680131e02006c78485951e061b5c160401b87f20dec006c0050b2a004c78080a50776179c006924307f2006c0a2844306ae048c92a400d814a374c0098f01000a179c29783a51e060fa400684310faa207c4bc8ee9005215042ca84b500b6118460f800f0059003600285e7014a004c1dd85951e02007405080251e060fa40068029208e00b460f846108a6016c0178efe805b411c77e80131e023c0c05283bb1ba60074a15802d005e3bfc06284530d9d00be2ff8244805b016c23084368053004c7808f030b2a3c2436b845f25cd00360098f0106ee15040068f08804b029405080130776490c1fc886b0036051422183570246473a00dcf09000a004c78080a51ba6016c087822310c63aec8768eda802702946e9807f07c20fec1f88f0700360ed400980048037001403f83f91e06006c02d917d1e1211941fd8f070d5e26940528dd307622f8a00dc07f07f23c0c1fd8f0707e20f840528dd3000a0ec4009824d076a198477f8f09134a116443b40138bce0ec477e8efb18ca10a483a400d88be2fda002c0a500de44dc00993e1000a0034119807315a5004e00983a50051004e89b8f050a6e00147128025001a006c556907d1f0a14c42be904f0eae1dbc3df80130ec6108c20e8cd91fea0fc42a3401b8036016c89b8f050222) (ReplayFast.packedGroup 6 0x8ca036c0010469018e00089268043007401040538002247a027c001122d013600089228077000448d402f80022462016c001128100a6000893a801f242c000c077005e0f84007804d0002128c029802d030a029c89b8075003a48f4055831d036a0104014806c8003014c026802f07c200b40538001226e007491e806300760c94027822705fa072c0da80a080a700bc1f0807e809b0134113801d00020db402984a700f5014e01d805280f700bc1f0802d014e01ec0009137003e0134113923d001e443445d808b12f62b344cf823c8117000401783e1005a06141b680a7015644dc00f801d247a310415383bb011e02fc11e82170722118a026c01d005e0f840168001001e007c89b804d00f60c1453d82a700c61224014913311d2129c0ad407b8a3e00ba03bc07706f500be016807b005d01de03d802c805f0dec016807b005d01b605084ac805f01fc0168185003a00bc053913700ea003c25180ab063a01040148aef095900be00e803b15de00bc031807f009d018e016818500ea024c0b2941f081a475c00c8041042e136c05f81fa809f00040559137012648f411382fd133e468c11e83ea805f48f49dd804f044e00bc049899f226e007401d84a7047a2c1201dc16f005900be0278227136e00b400082cf001e043c03182af0e220db401d80530ace2fe424d8383005d018e0078bfc80a700b403a8185001e10142e18029002e228c1ca84c1023e04048f3404f801e014c0278bfc80a70004016801f060a507c00e801901e5013e4eb93bb17ee00b4000923d001e043c9bd82af09460c149ce860f0c26300424486d6805b44dc02980a300da23140168165014e02b400e800100c60c14183923d0156003c03b8a0f031e09240fa8129024201c447f81c326ba0c6c12392f3073e2e8c8fa928b28621e440274077805a507c694817e80db00b40b2801d0002018c89b830500a602ac00793a3057a0ae49f0806d09b6063a036c02d001e07ec206818e80c7000491e802d02ca014c00e8063060201dc89b80ab000e00140f1806d1e0d01de23780ee80c748f40318cdf005a014c89b80a90145018e016913700a6283c051402d800244dc01680ab0312014c91e800f00ee37b450380eb17e6029c4aa8b1913e2018c75685e71d5501de1fc8077005a000404580ab044e014c89b84711bd901de27b923d0e3601dc34d893310e501de38d923d00ee13cc06c86d680ef44dc0168227247a118c27987bd242a2fd2016c4cd00ee032c03b8227099a000491e87bd242a44dc38d808b0312014c007801d0dae1b5407d869906ee0fbc067826505f200b2067c377247a1b5434c918d277e02ac1be896b0abe221c1da84ac80ef1334113923d001e1d9c067807701aa27e451a8a390b3a180c6cb888519b6284206ac0cf00ee1d9c89b80530c0648f405584cd044e365c44283bf01aa0d2405140d5a47a2ec4598833103de3b2c7c381e30a61033e0298001247a02ac89b808b044e003c879847127d9032e0558227000248f43de9215226e1c6c045805308e21b5c06c83ca80a7033c3e6800f019e128c0498001247a44dc5258053044e267c1b68bf500020a64067835b001e128c065896113be2ac41858a61021a1e64000810d05f20bfc22b817f093a1f5c25e84c680a7033c5259369001e128c049835b155a035453f896113be1c546318137277a02b40b28aa914c229d4a21805281ab2a54067c0cb0002035411380cf06da03ec07e8a510126267c89b923d07f22fd207ec0d5019e00041b686b701f748f407d8815135e1b5a07dc3f901b300040458093003a0c9491e86d50a82438a06ac96113be4fcc4ad83a3153d032e35586b70195033e01d8000819700040658069019e089c41e937502fe00ea067c17d019607b4355800f155a000416785590d5629fc525843d0eee211a065c0cb044e003c556870d0d5625844ef8a4b087a05e41a4814f02e22cfa065c001059e05f453f89df0682211c3d6875111de04d453a8115167d01b62f3806c814702ac04840a1a47a02ac007845b113e29cc62388868123001c00281e30019023e00082271a32343c0fe406d801e261c07d4053a56217641248358809b0c1c000402980ea02ac04784048027306c2c5863e8003000454f800112c200a40c48a4b014e004c4ef8955019e4f5c2f7805a805300a403b80130002029c056804d13be2a7c4b080cf12aa0eaa026c1650422060c16d874507ae2e540924029815601fc0254013815606ac02540018156012c009800100524b0403a81948053004c014809301224a0c017402980260614055807b00ea010418e80288003004c000812304c600be03d802e80530614007807b005e0e84377836f283d000600981850156012c82d8def0002418c91580a7035a0a9c28d80bf01fa272c45b4013809a004c014897505be2b5a014c05300260134055806d044e0f1c69f80a9005101b624b805380260134055804b10ae4f5c89b80ab0ece050c0ef4013809a02ac0098029800a079400340138052065c026800f00261eec16c865100a603bc1b28ac1065a1fea029cd3f142a15240b3815f02560682009c029032e013403687450312089c1b792830dde1f5c05082d12312004c02940a1809a00a40cb874503120dbc37780ab044e4a0c3eb800f014231743a187ed00ee1bfc38284728143))) (q (q (ReplayFast.packedGroup 6 0xe6030807b07c205140989137018648f4390822902d6023c039803902aa00f402583a5076a122a030c07b07c20514098804b06c644dc061923d0bc21d14390822902d6023c039803902aa00f41d283b51bde292c35b8527120a097c08b8ddb1e1a3b4c2868f16807b37bc09a403987f201ea018c069010100ae01582910c0201dc04d804a8057007415080fd014e1504067801d247a01dc17f836d02de06ec11e81bd03de0d8407583b7124a02cc3ca402986c601e40d1401d8bf2029c07e81af003a0a7415a920d077610e42a08029095900760158129003a01e497e402b835e03f42fc802b058500762fc81af0396007407082bb245e02ec05e80b7006215040ea881d00361e5c0e7401d835e17e40e580a702520a5c00e8017017a02dc05c80db006200e401e81cf039214842ab855b0432113418c801b081e490c1f884c4807b0a5c1ea88e680630b1c82d401d835e17e40e580df0346262401e807728a630ac00e402b822215040538129090e05bc24681bb221200ac014829f0c4e00c453992c302e900c60538129247a23f4030847d02be021464d89e707a6072c0fb85008057464c9089279027613ac1c991c102e500a6088848702da05bc15d848d032a09ac014400ba26e00d4928800b0cbe046c00890c7006600c40158057a21a43dc0df402b8976009a005c0a1001600d2013cc9b047602ac886400b9936002c10583f104ae015401580e723ae061c036400b9936002c91e81071dda009c5568c7d017d009e08d8fcf075a14dc91e81071f8215342b6881b218212ec02a8be5255e023c051846d1ee9002e08d923d0af60f9401380571dea14bc64d83ad077a31cc775854d074e15b43e0881707861ecc0058826804f029420f8c9b07ca15ec1de85f9075603a4013827f081605fc2d740bf9e923bb40eb8fce814300d49288035247a046c64d80a118fa431c0ed8033089d028691e8d6b03b645f40e04035a47a00d470b8e150bce384c00386b5226e37441048b1901862c7201ad243014248f470b8e1907f201fc01a83db023638542f387c4814348f470b83e500e6383a043c01b0d1101665b28b3d16da28b45b54025804a0f7491e80250e2e0bfc0d340258036009491e86d70f2630341dc8142804b006c91e81ab0bf61e2c043802502f2418c07140258592006e0d8821701a618b410980a1247a1ef4372922300360094108862b072e1c5c36a80bf00b207d453040598aea28c402c84d683eb1bc42568c6124b506c6315837e8143085c06986250c5619dc0d88215014207d40b082230d0e0a3a111c01b072e18b410882ef0cfe049c0b781d907560bac07e421785de01da109d23d01a618943158717193631f405940d381a60844316839701ca0f0402d40d381a606c6312862b062e0cfc03a40d38d8a084431683970e2e1c1c33e867b0c9e03940d8811b07561bc40698a3083631b1438b87070c9e0844316839703621bc45188343110d06c610984e90c5a0e5c07286c5018618ac33d817104ea09cc0d842138d8a1c5c316839701ca18ac383864f0cf608445a18213042e1bc45b683c127322daa10bc27504e60d0c51881b0842718b41cb80e50e2e1b14383864f0cf618ac109827504e6221c0d8c1b11ca9084e5a1862d072e08440728acb22ae221c9cc8ac8803718b400d4211842206ae38b81aa8423030c066420b841634a2107d23d120501ae035812e840b0b3c02a41ffa47a1c9a0b1d23d02c507ee91e85f080df48f403741f58e2e13920f8c0c30e6907be2d9823c813f061c607809e83db17ec03b41ab896e01da0b9c64f0155026e090823b018a431c63e80e9030e2f3c01988b70dda1b8412d408d963a2c6c5878af3194225d200cc0190ba2023402a83b7028a05ca046c0190356012a00cc1ab247a08dc11883bb0c36174400c8307060a48f427385d1093a0084045824b059a023404d41aba47a08dc30d8313094d02ce9df81aa80d70e5c8d0401d803a02ca000c00100d501be000806e8057000401541eb80020b720f2c0010965078e000847a83b3000415141d5803a10fa0e5c001120d06fe000849881d3000407440cd800203320c5c0010315021e0008086813f000404f41bd80020f62039c00100e506ee0008478837300040ff41b7800210520dac001045906ae00e884c835300741a741a780022f7a0d2c0010629068e00e86dc834300742c04197800221b20cac01d0805064e000886e83230004268418f800216f20c6c0010e61062600e8838830b00044e24183800209520bfc001079d05f6000865482f300044454175800234b20b9c01d111d025e00e809682e300041c3416f800221820acc01d0901053e000885c8297007441441498002104a0a2c00122bd04ee00e85fc826f0004934413580021872099c001088904c600092d4825700046534129800204ca093c0010a09048e000873a82430004896411180020fd2087c0010a8d043600e869e80fb000403e41018002245207ec00110f103ee00e8b4681e7000420d40ef8002331a06cc0010b750356000907c819f0004486404980020122065c00124dd02fe00e9444815b007485340ab803a4cf2054c00119e1029e0008d0a814700048f040a1803a1e82049c01d21c5023e00090948117007482f4085803a170a040c001010101ee000808480ef000411c40758002) (ReplayFast.packedGroup 6 0x54051809722a600ca00ac097014e01fca218b270b920d545b680a30e22197c5b2809f169e26142288015011a2dcc34880891a9e2cf432380c9269902265b2865f0146029c04f8b4f002a02345b9932f00fe11444c28097071a505c32d80f70d762b6416782cd14c206cc023858d0eda07a200ac65f00fe11444c28097014e510c5938089071a2db4501817b022a030400a94170cb603dc35d8ad9059e0b3453081b3008e04243a481e8802b353c00a8b3c813f025c053807f2886276a03fc09700fe0d7c048c16500e6103203fcb4f16d62db4051923d0e22197c5b2843500fe183c9978b730e3602344818a03168a134c15985c50bc6179429d903080ff2d9432f8869169e2dac3228b6d01461c4403f808d16e60534a2e859d159902360b181ff0d2e463a03fcb650cbe21a45b5864516da1c4450184d300fe2dcc046809110be0acc3fb85e5257d02465b58b6d16ca10d45a7923d168a083c19390310ace2982046cb6d16d6197c4348b65086a191438885e70cd6212c3f491f1130901fe26986450e22197c355814d0c6e13d4a2e8da9067101462b580cc809f011400540398ace1852014c03905be013a000c00100fe01541f8802a800300a41da807f07720fe491e8051011a00bc038808b000226948c687bd0e3630ac00e8013017e080a046c02f247a01fc1fc8377076a0144254803300520ee41b6836b00e201dc048809f05fe129c0568099069230bc0468221043e1544492839d020902b6045807106ee0fe491e89a5231a4efc88183d111520684009814b038e080c0f980be813f01fc1fc923d012e0d1404c89a5277e0e6a028c3f107f2014468e82bf23ae102c377807d02ca058462c8bcf17820d9a014c07f06ee06b2000c0d3005e01fc04583f9000201e406781df00ed000605e807f07f201cc03e81870002088410f807703be02b43d7915b0dd60a1a000c07d030e01fc1fc923d0052232409c811f000202b45fa4029836e01f403f83f90052027a069d1d7006500a61b1813f005222e2036c45b0b3a01b201ec9510b3a00f2061cbed0b3a030a067c08d09be0262016c4250059033621080b6805710340194003800600aa00ec0030039015e00180568197000c0f6400180060002061c00317d102fe00181d8817b000c0e540bb800606fa05cc003019902de0018aac8167000c58c40b180060692056c003032102ae00184408153000c0c140a7800605e2051c00302e10286001816e8137000c0a74099800604aa04bc003024d023600181228117000c08840858006043a03bc00301f901d600180d480e3000c067406d800629ca034c0032715018600180a880ab000c053404f8006273a021c003139101060018b6e807f000c4c8403d8006253201dc003187500e60018b8e8067000c03a402f800601da013c003029100663c2876b02ad000e0018011226e009c00190c700660064252823b030a00dc090835d0e3a07ec1b094130b9a03b41d280c3247a36240cb8081096e015410291dd128e0f8417e82ff032649440858071005e08f410180b117e900be4438200804f000c01380550105009e89b80ed0976000c11d8019074a030c91e90c70462035c0c98c7d006e08a417a81fb219636248ee85cd07c2047c09e83df0772009c18782008047249408240038006030c91e9137007a008c020802f00fe0fe41f88079007601840108165011602640e18043076a00e2017c03f009e00640209137010204dc0188065031e254c0998091078a000c04080670062030c18282b706320574017841709fd00fe027803d0082000c011801f226e0fe41f88079097603b41dd915b004200ec25b816513120e5401f81890e3a124464282470896443412c829102b616cc54f404f807a01040018023226e030c1bd83f100f20184010803b02ca07ac09a81c327c101061148721000644dc91e84bb097207f40208081026e06e40b5896b0265010625d8003045207f439081fb097203b401e8073030e007c89b80c3247a0fe403c932518b2303c04f806900da101c115804118821f0c04280f314960eec29e80dd24fa06044538e41008e013a042cbf5047a49f413888e480db48f4021806d12d6223409a83b5047901b691e8a4b185e2c72034c2290e4248f42f082fd071e33ac617896b1639008e00f81190046061c06583f9028d008e2418119003e030c18283070496008c08182a680c3025c3fe403d80f6023c07683f91a52000c89b807d01de0794032803d096e063c38e8100807b04c4076800301861c841b581fb1162173c91e831f03e200f4a14896b125100f691e859117ea292a01dc483060900e609a8c2f03c500be0c680d9005e0ca401d4003807211fc831871d03f60d842e78577018604bc25c84bb094a012c2f0814300fe45f40fc85410cc22ca425783e1074a4d6413e80fb1bde298401e8003096d00f691e80e50c060d4448e8527091d00e601c8061007a059489b804b00e6050c03f80790e8a022c0368219043e01a2036c4bb059501a62e9804b044a01a40e181c5076a0ddc08686bb0dfd01a691e803505260122030c04b0956018401e8165007244dc02580c3076a01fc1bb80790dfe23ac04280ad032d018601e884f226e012c061923d0c460ed40a186370ae61bfc25d8b73128609da01ecc570073023c01c80c3011a44dc030923d0525)) (q (ReplayFast.packedGroup 6 0x5e041800a802322ec1d48056801b08c4005c00100060034017836b003e004489b8295002e0a5412e801f03e615041c88037001601da00bc25d0082006c82d857507164cea008c00d003e44dc017800304ba09c400d801080270884019400d80020032008c0130039003689b800d25ea000a006c00d000609740088025003a002c380801280230034001825d003a0c0c2568011002700149f0806700ba00640ee82831c8d002e00293e111f20504134800a801b000c12e800d002600ac017801b002e44dc138401780360db40c5867f0c6e1be436288010a1e0c4425381cd199e005c2ff822e8027000c12e80e5226e000c017801304ba006c2ba827106060046008819a801b000c12e906300060974006802b005e006c138867f00060974015802f003623e400e8041022602ca00dc407043e0884031400da26e0032009c2fd23450036001825d005e004c072800505fa00341b5825d003600440118601007d008e002857505ae02e200dd05b0082097436688bb01e2221a009c00304ba0394020800304ba0c0c15b933b0ae9000e0008002801736ec0ee8e468007007400585f9002a002c002802f0242017c17f836b006644dc64d80e7012a059c8eb805700e2022c00181bd0fb9002e00a802b005e0be489b80450016004c0189065007a42b40be82a6801744dc01782ff0066002c256807f0035002e017800f06da00cc89b821f044224940118541001501160198073011e1044050806100e1001600e8045000a02a2022c03307e2103400e800500e100fe203821f00b1001691e8041000a067418640379a220094966401b80a202c2008c41900362ca2002c0050039002e31d82ff0c65001600280450022002c11d923d0772067401780330bf2020c30f836b001e0e6409090c70326025401b811f027a00fc17f807b0046041410e8589088e031c886823d00a501ee0ce8002807f001402280110016020c2fc861f005e0dac0198399002a067c03840058022074c0f082cf033a0ee491e8c7d03b63d8c0028209005e0a0416781e6803b01f491e802f003a02dc525843d00022a7c03d8aaf111a184c81e922b166e00fa03dca9f1496000405b801d087a01ec4ef807d0e1a00bc4b09453002a1b941a2861901a229ac16a800f14ea356414487890d7101f600e8ab080f70024525406f805a01f200ec08500de0074009802e80df00bc91e801d185613bc0ff816300de292c1038025036a1a6402080010606212403d401d93be0074525407d80aa291203dd401041900260968009226e00ac03d8001247a023c1fc8061040608f45fa84611379007600e812d134a01ea00ed22b003a0152030c23d077e03fc101401d8036000491e812d003a0284021807d002a0d0c0a980a500fd0076000812d003a018403ec1a9093a01f200ec003003a0c2c00a407f877644341c680ba80f3514c00a403f801e0832014c0b700520bdc170803e807725d402682eb008e00d2016c3a5005a00ec008806500eb0e9402a804880cf15fc3a64065892a26ca029c0b3137a2c44586805310ca2922031c36d01e901861a5801480ab00cc028c02f0082015426d840d001e444a01dc65f00a1009e013807300661034030402d805a00ea013cbeb004a030c0138011226e48f402093ec80b30a441f140418082000463e804a80830104921923d226e03ac5fa8001047a00ac101846118fa10dc1df4041a26e00bc019802b001e088410f802380820db41b58022807b020403d80671715008e0e88023002900ae1b1801f0bf20004025400f8002003c08e80ee801f003c025864d018a003e0078065005601f2007d1370056003c11f8d210631003e015800f007a0dac0bb805904820ae407b88b5002901660a28771011e0c6201ec00f007a005412882f9005604c40a2803306d605dc07c805925620c7c37a86f7044a416c98740598056023a01ec25d04e20c0c15c837280570bec1fc803105f6061c62691dd0dee00cc01582f9049e025411288c90332251c1128151165d00ae00791dd0dd6061c37b8c4d054a00ac019809d043e005489b863700ee026c0388099068a502a007c71f00b20bfc0078187007a47743508a20807b00cc1b39063002a0d8410d86fb03a1003e02c82ff06ce418c00a82fd0e3e48f40a2808300c600cc1b5836100ea086c012845d0bb215d403c800f0616277c47c93e108ce067c05a8dba801f010c007803d27da251203cc9f112ea099c58e406385fe005417e871f06321dc41d440598e3e2f3c062403d801e00f2020c27705520052007c00f139a02bc4e3402b8d3a1c6c91e89330da1008612080148027061c0ff84ef247a058c38d863100de46345e080930066004c03c9105004100560208097005600545b8808d012e028c03183cd079202243fb87f90fce1dfc03f8059002a2dc4031808d0146025c1e683c901121fdc3f387f90efe01fc0539443282e2c9c53083e71679016637986e500b101fe5b68097014e121c250805916d6261405c82fd08ea10d4371807f0706475c593885103660492044c09701460f245b683bd011a029c00a8b71011200942508b7316d602e447289f2811300545b8809701460f2401288e5012e028c1e48b6d077a00545b880a7004a2dcc34884b101122d92046c091012d02262198435070a2daa03fcb6b130a1bcc235401580c6) (q (ReplayFast.packedGroup 4 0x1400080070086012c00e82eb009d0016001859d247a010400e913703b5000e91e8003000a004c0584005805e001491e80070006002c02580870dca013c52882d315b5002e058923d0006003a002d23d001600140018011000d001691e8003001e002c91e80b3000e00b403780ab1602000c176803925960012005c02f247a001c001873913e20d1c015800b00b5004e003800f0023012c1f9804e801f0ee4003803b0039001e003800da47a000a003c00d005e007402a80010096013c89b8041247a22f40ed800f002216740038c2b0189004603492c10051001e01782e3000e0b9a007c02f004a1c7c467806c801b00340178a4b009625d402782df05ee2b5c3728b1a801b02cc525800d004a2c6c4ba856705ee44dc002400da26e25d401780b3163a1c340268a4b008e494401a8def05be0bdc0098ad71636032c01080790c1e19ec19a8c9113e202e4347843a801709748ab40078dce0052002c0051de9000e0058469226e0014001800b000e197c013801d00ea37742b480b2800f00b4001c00b00aa000c012804901560192001c00b00aa00bc0018bed0092003c003832f15bd002e001825d001610ac00b800d06d60db409083b9226e097405280e702ce05a408e811f0022269c035854125ae05642ba910d0172009426b832f08b5) (ReplayFast.packedGroup 1 0x3400080070006012c02782ed0039000e01780030012001400080070096007402782d305d6002c4e88c2b129d002e017800500021b940438994800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31204 : (runProg 6 (evenMask 217) (s31204,get4 s31204 0) p31204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R (R Z7724 u94 94) u116 116),(R u1 Z3 1)⟩,⟨Z1075,(R Z5108 u106 106),Z1075,Z1075⟩,⟨(R u40 Z1978 40),(R (R Z5813 u48 48) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2947 113),(R Z6807 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u86 86),(R Z4122 u84 84),(R (R u70 (R Z296 u66 66) 70) u86 86),(R (R u70 (R Z296 u66 66) 70) u86 86)⟩,⟨Z1306,(R Z5265 u84 84),Z1306,Z1306⟩,⟨Z2238,(R Z6127 u94 94),Z2238,Z2238⟩,⟨Z3116,Z7114,Z3116,Z3116⟩⟩,⟨⟨Z581,(R (R Z4710 u48 48) u112 112),Z581,Z581⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5380 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6335,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7243 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4972 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R Z5621 u48 48) u112 112),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,⟨(R u113 Z2727 113),Z6654,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R Z7439 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3800,Z7813,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u88 Z1162 88),(R (R Z5153 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2043 40),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2990,(R Z6834 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z353,(R Z4234 u84 84),Z353,Z353⟩,⟨(R Z1335 u94 94),(R (R Z5296 u84 84) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2276,Z6170,Z2276,Z2276⟩,⟨(R u127 Z3163 127),Z7158,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4793 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,(R Z5416 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7279,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z885,(R Z5002 u76 76),Z885,Z885⟩,⟨(R Z1815 u97 97),(R (R Z5668 u48 48) u112 112),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2773,(R Z6691 u116 116),Z2773,Z2773⟩,⟨Z3602,(R Z7584 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7850 u116 116),(R u65 Z130 65)⟩,⟨Z1257,(R (R Z5196 u84 84) u86 86),Z1257,Z1257⟩,⟨Z2109,Z5883,Z2109,Z2109⟩,⟨(R u63 Z3019 63),Z6880,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R Z5328 u86 86),Z1381,Z1381⟩,⟨Z2340,Z6227,Z2340,Z2340⟩,⟨Z3203,Z7184,Z3203,Z3203⟩⟩,⟨⟨Z710,(R (R Z4899 u48 48) u112 112),Z710,Z710⟩,⟨Z1516,Z5521,Z1516,Z1516⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6520 u94 94),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3418,(R Z7321 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z943,(R (R Z5040 u76 76) u106 106),Z943,Z943⟩,⟨Z1893,(R (R Z5728 u48 48) u112 112),Z1893,Z1893⟩,⟨(R Z2804 u86 86),Z6742,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3663,Z7652,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1290,(R (R (R Z5231 u48 48) u84 84) u112 112),Z1290,Z1290⟩,⟨Z2149,Z5996,Z2149,Z2149⟩,⟨Z3082,(R Z7057 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z4510,(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z1403,(R Z5354 u86 86),Z1403,Z1403⟩,⟨Z2368,Z6274,Z2368,Z2368⟩,⟨(R u63 Z3239 63),Z7223,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R (R Z5562 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2656,(R Z6591 u116 116),Z2656,Z2656⟩,⟨Z3496,Z7388,Z3496,Z3496⟩⟩,⟨⟨Z985,(R Z5070 u84 84),Z985,Z985⟩,⟨Z1924,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1924,Z1924⟩,⟨Z2859,Z6763,Z2859,Z2859⟩,⟨Z3704,Z7684,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7728 u94 94),(R u1 Z7 1)⟩,⟨Z1094,Z5116,Z1094,Z1094⟩,⟨(R Z2024 u104 104),(R (R Z5824 u48 48) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R Z5271 u84 84),Z1311,Z1311⟩,⟨Z2244,Z6140,Z2244,Z2244⟩,⟨(R Z3121 u116 116),(R Z7119 u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z589,(R (R Z4735 u76 76) u86 86),Z589,Z589⟩,⟨Z1447,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6348,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R Z7247 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z792 79),(R Z4980 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1788,(R (R Z5639 u48 48) u112 112),Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6664 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3570,(R Z7458 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z7833,Z88⟩,⟨(R u88 Z1217 88),Z5171,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5852 u106 106),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z2998,(R Z6838 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z385 88),(R Z4258 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1340 u94 94),(R (R (R Z5303 u48 48) u84 84) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6191 u94 94),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3175,Z7166,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4828,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z5430,Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z6482 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,Z7285,Z3322,Z3322⟩⟩,⟨⟨Z889,(R Z5010 u76 76),Z889,Z889⟩,⟨(R u40 Z1825 40),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2778,Z6697,Z2778,Z2778⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨Z1262,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1262,Z1262⟩,⟨(R (R Z2130 u97 97) u106 106),Z5907,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3037 63),Z7038,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4410,Z455,Z455⟩,⟨Z1390,(R Z5334 u86 86),Z1390,Z1390⟩,⟨Z2345,Z6242,Z2345,Z2345⟩,⟨Z3214,Z7190,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),(R Z4910 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1520,Z5532,Z1520,Z1520⟩,⟨(R u49 Z2595 49),(R Z6527 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3436,Z7335,Z3436,Z3436⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,(R Z5737 u106 106),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z6747,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7658,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3982 u84 84),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1294,(R Z5237 u84 84),Z1294,Z1294⟩,⟨Z2191,Z6015,Z2191,Z2191⟩,⟨Z3091,Z7078,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z518 15),Z4550,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1407,(R Z5363 u86 86),Z1407,Z1407⟩,⟨Z2382,(R Z6282 u116 116),Z2382,Z2382⟩,⟨(R u63 Z3247 63),(R Z7227 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4938 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R Z5571 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2666,Z6599,Z2666,Z2666⟩,⟨Z3510,Z7394,Z3510,Z3510⟩⟩,⟨⟨(R Z995 u24 24),(R Z5076 u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1938 40),(R (R Z5783 u48 48) u112 112),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u40 Z2876 40),(R Z6768 u94 94),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3722,(R Z7699 u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3771,Z7787,(R u1 Z15 1)⟩,⟨Z1129,(R (R Z5134 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2029,(R (R Z5833 u48 48) u112 112),Z2029,Z2029⟩,⟨Z2969,Z6824,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z334 79),Z4178,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1318,(R Z5277 u84 84),Z1318,Z1318⟩,⟨Z2251,Z6155,Z2251,Z2251⟩,⟨(R u63 Z3127 63),(R Z7124 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4768 u84 84) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1490,(R (R Z5401 u86 86) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2517 49),Z6436,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3269 63),Z7263,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,Z5652,Z1798,Z1798⟩,⟨(R u113 Z2745 113),Z6674,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7481,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R Z7840 u116 116),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5179 u48 48) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z5859 u48 48) u112 112),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3009,Z6870,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1362,Z1362⟩,⟨Z2316,Z6211,Z2316,Z2316⟩,⟨Z3195,(R Z7171 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z692 u6 6),Z4858,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1508,(R (R Z5505 u48 48) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2543 49),Z6492,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,Z7289,Z3351,Z3351⟩⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R Z5018 u76 76),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨(R u40 Z1837 40),(R (R Z5704 u48 48) u112 112),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2790,(R Z6704 u116 116),Z2790,Z2790⟩,⟨Z3620,Z7629,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z165,Z3868,Z165,Z165⟩,⟨Z1268,(R (R Z5207 u84 84) u86 86),Z1268,Z1268⟩,⟨(R Z2135 u97 97),Z5947,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3051 127),Z7045,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z475,Z4450,Z475,Z475⟩,⟨Z1395,(R Z5339 u86 86),Z1395,Z1395⟩,⟨Z2354,(R Z6250 u94 94),Z2354,Z2354⟩,⟨(R Z3225 u94 94),Z7197,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4920 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5541,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),Z6571,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,Z7341,Z3456,Z3456⟩⟩,⟨⟨Z969,(R Z5056 u76 76),Z969,Z969⟩,⟨Z1906,(R (R Z5747 u48 48) u112 112),Z1906,Z1906⟩,⟨(R u127 Z2840 127),Z6752,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3691,Z7665,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1298,(R Z5247 u84 84),Z1298,Z1298⟩,⟨Z2217,Z6027,Z2217,Z2217⟩,⟨Z3095,Z7102,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),Z4619,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R Z5367 u86 86),Z1411,Z1411⟩,⟨(R (R Z2395 u106 106) u112 112),Z6288,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z7233,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4942 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,Z6615,Z2670,Z2670⟩,⟨Z3521,(R Z7423 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1046,(R (R (R Z5084 u48 48) u86 86) u112 112),Z1046,Z1046⟩,⟨(R u98 (R u70 Z1957 70) 98),(R (R Z5792 u48 48) u112 112),(R u98 (R u70 Z1957 70) 98),(R u98 (R u70 Z1957 70) 98)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6777,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3729,(R Z7704 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7794 u116 116),(R u65 Z26 65)⟩,⟨(R u88 Z1156 88),(R Z5141 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2036 40),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2984,Z6828,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),(R Z4202 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1328,(R Z5283 u84 84),Z1328,Z1328⟩,⟨Z2258,Z6163,Z2258,Z2258⟩,⟨(R u127 Z3152 127),Z7144,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4787 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),(R Z6452 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7269 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4992 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,(R Z5656 u106 106),Z1809,Z1809⟩,⟨Z2766,Z6682,Z2766,Z2766⟩,⟨Z3593,(R Z7567 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R Z7846 u116 116),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5189 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2104,Z5868,Z2104,Z2104⟩,⟨(R Z3015 u106 106),(R Z6875 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R Z5315 u86 86),Z1370,Z1370⟩,⟨Z2327,Z6220,Z2327,Z2327⟩,⟨Z3199,Z7176,Z3199,Z3199⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1512,Z5511,Z1512,Z1512⟩,⟨(R u49 Z2550 49),(R Z6512 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z7295,Z3392,Z3392⟩⟩,⟨⟨Z935,(R Z5027 u76 76),Z935,Z935⟩,⟨(R u98 Z1859 98),Z5716,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2800,Z6712,Z2800,Z2800⟩,⟨Z3647,(R Z7639 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3876,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1286,(R Z5223 u84 84),Z1286,Z1286⟩,⟨Z2142,Z5968,Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7050 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,Z4470,Z484,Z484⟩,⟨Z1399,(R Z5350 u86 86),Z1399,Z1399⟩,⟨Z2358,Z6262,Z2358,Z2358⟩,⟨(R Z3229 u94 94),Z7215,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4926 u76 76) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5552 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6583,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z7351 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z978,(R Z5062 u84 84),Z978,Z978⟩,⟨(R Z1919 u97 97),Z5752,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u127 Z2849 127),Z6759,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3697,Z7680,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),(R (R Z4058 u76 76) u86 86),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1302,(R Z5258 u84 84),Z1302,Z1302⟩,⟨Z2229,Z6108,Z2229,Z2229⟩,⟨Z3101,Z7109,Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1421,(R Z5374 u86 86),Z1421,Z1421⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z7237,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4951 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5606,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨Z2700,Z6623,Z2700,Z2700⟩,⟨Z3536,Z7430,Z3536,Z3536⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z5098 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u98 (R u70 Z1968 70) 98),(R (R Z5803 u48 48) u112 112),(R u98 (R u70 Z1968 70) 98),(R u98 (R u70 Z1968 70) 98)⟩,⟨(R u49 Z2932 49),Z6784,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3738,(R Z7719 u94 94),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,(R Z7725 u94 94),(R u1 Z4 1)⟩,⟨Z1081,(R (R Z5111 u48 48) u112 112),Z1081,Z1081⟩,⟨Z2015,Z5814,Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6813,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u70 (R Z298 u66 66) 70) u86 86),(R Z4126 u86 86),(R (R u70 (R Z298 u66 66) 70) u86 86),(R (R u70 (R Z298 u66 66) 70) u86 86)⟩,⟨Z1307,(R Z5266 u84 84),Z1307,Z1307⟩,⟨Z2240,Z6135,Z2240,Z2240⟩,⟨(R Z3118 u116 116),(R Z7115 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z583,(R (R Z4714 u48 48) u112 112),Z583,Z583⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5381 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6336,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7244 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4973 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,Z5623,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6655,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z7440 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,Z7814,(R u1 Z37 1)⟩,⟨Z1168,Z5156,Z1168,Z1168⟩,⟨(R u40 Z2046 40),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2991,(R Z6835 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u40 Z371 40),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R Z1336 u94 94),(R (R Z5297 u84 84) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6172,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z7159,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,(R Z5417 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6474,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7282,Z3317,Z3317⟩⟩,⟨⟨Z886,(R Z5003 u76 76),Z886,Z886⟩,⟨(R Z1817 u97 97),Z5671,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2774,(R Z6692 u116 116),Z2774,Z2774⟩,⟨Z3613,(R (R Z7585 u94 94) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z7851,Z139⟩,⟨Z1259,(R (R Z5197 u84 84) u86 86),Z1259,Z1259⟩,⟨Z2121,Z5890,Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R Z6881 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4398,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5329 u86 86),Z1382,Z1382⟩,⟨Z2342,Z6231,Z2342,Z2342⟩,⟨Z3208,(R Z7185 u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4900 u48 48) u112 112),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1517,(R Z5525 u106 106),Z1517,Z1517⟩,⟨(R u113 Z2576 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3432,Z7331,Z3432,Z3432⟩⟩,⟨⟨Z960,(R (R Z5041 u76 76) u106 106),Z960,Z960⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨(R Z2805 u86 86),Z6744,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3665,Z7655,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R Z5232 u84 84),Z1291,Z1291⟩,⟨Z2152,Z5999,Z2152,Z2152⟩,⟨Z3085,Z7067,Z3085,Z3085⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),Z4522,(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨Z1404,(R Z5355 u86 86),Z1404,Z1404⟩,⟨(R Z2369 u48 48),Z6276,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3241 63),(R Z7224 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4934 u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R Z5567 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2657,(R Z6592 u116 116),Z2657,Z2657⟩,⟨Z3498,(R Z7389 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z986,(R Z5071 u84 84),Z986,Z986⟩,⟨(R u40 Z1926 40),(R Z5773 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2862 40),Z6764,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3706,(R Z7685 u116 116),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R Z7729 u94 94),(R u1 Z8 1)⟩,⟨(R Z1098 u24 24),(R Z5120 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z5828 u48 48) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6818 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4146,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1314,(R (R (R Z5273 u48 48) u84 84) u112 112),Z1314,Z1314⟩,⟨Z2245,Z6148,Z2245,Z2245⟩,⟨(R Z3122 u116 116),(R Z7120 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z590,(R (R (R Z4747 u48 48) u76 76) u112 112),Z590,Z590⟩,⟨Z1452,(R Z5396 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6416,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7259,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4981 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1789,(R (R Z5643 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z7459,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,Z7835,(R u1 Z91 1)⟩,⟨(R u88 Z1218 88),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2053 40),(R (R Z5853 u48 48) u112 112),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3002,Z6851,Z3002,Z3002⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4262 u86 86),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1341,(R Z5306 u84 84),Z1341,Z1341⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6199,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3177,(R Z7167 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z669,Z4838,Z669,Z669⟩,⟨Z1505,(R (R Z5469 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6483 u116 116),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3324,Z7286,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u86 86),(R Z5011 u76 76),(R (R (R Z911 u66 66) u84 84) u86 86),(R (R (R Z911 u66 66) u84 84) u86 86)⟩,⟨Z1828,(R (R Z5694 u48 48) u112 112),Z1828,Z1828⟩,⟨Z2781,Z6699,Z2781,Z2781⟩,⟨Z3617,Z7611,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z1264,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z1264,Z1264⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5911 u94 94),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3045 127),Z7040,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4418,Z459,Z459⟩,⟨Z1392,(R Z5335 u86 86),Z1392,Z1392⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3215,(R Z7191 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1525,(R Z5535 u106 106),Z1525,Z1525⟩,⟨(R u49 Z2596 49),(R Z6528 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z7338,Z3437,Z3437⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1900,(R (R Z5739 u48 48) u112 112),Z1900,Z1900⟩,⟨(R u63 Z2826 63),Z6748,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3677,Z7662,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3986 u86 86),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1295,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1295,Z1295⟩,⟨Z2211,Z6016,Z2211,Z2211⟩,⟨Z3092,Z7080,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4574 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1408,(R Z5364 u86 86),Z1408,Z1408⟩,⟨Z2383,(R Z6283 u116 116),Z2383,Z2383⟩,⟨(R u127 Z3248 127),Z7229,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4939 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u88 Z1649 88),(R (R Z5573 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2667,Z6600,Z2667,Z2667⟩,⟨Z3512,(R Z7395 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z996 u24 24),(R Z5077 u86 86),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R Z1949 u6 6) u34 34),(R (R Z5784 u48 48) u112 112),(R (R Z1949 u6 6) u34 34),(R (R Z1949 u6 6) u34 34)⟩,⟨(R Z2881 u24 24),Z6774,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3724,(R Z7701 u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7788 u116 116),(R u1 Z18 1)⟩,⟨(R Z1151 u24 24),Z5136,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2031 40),(R (R Z5834 u48 48) u112 112),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2977,Z6825,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),Z4182,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1322,(R Z5279 u84 84),Z1322,Z1322⟩,⟨Z2252,Z6156,Z2252,Z2252⟩,⟨(R u63 Z3128 63),(R (R Z7125 u94 94) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4775 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z5402 u86 86) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2518 49),(R Z6439 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),Z7264,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1799,Z5653,Z1799,Z1799⟩,⟨Z2750,Z6675,Z2750,Z2750⟩,⟨Z3579,(R Z7483 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7843 u116 116),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5183 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2083,(R (R Z5863 u48 48) u112 112),Z2083,Z2083⟩,⟨(R Z3012 u106 106),Z6872,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5310 u84 84),Z1364,Z1364⟩,⟨Z2318,Z6214,Z2318,Z2318⟩,⟨Z3196,Z7172,Z3196,Z3196⟩⟩,⟨⟨Z694,(R (R Z4864 u48 48) u112 112),Z694,Z694⟩,⟨Z1509,Z5507,Z1509,Z1509⟩,⟨(R u49 Z2545 49),(R Z6500 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7290 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z917,(R Z5019 u76 76),Z917,Z917⟩,⟨Z1838,Z5707,Z1838,Z1838⟩,⟨Z2791,(R Z6707 u116 116),Z2791,Z2791⟩,⟨Z3642,(R Z7631 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z167,Z3873,Z167,Z167⟩,⟨Z1282,(R Z5212 u84 84),Z1282,Z1282⟩,⟨Z2137,Z5962,Z2137,Z2137⟩,⟨(R u127 Z3056 127),Z7047,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R (R Z4454 u48 48) u112 112),Z478,Z478⟩,⟨Z1396,(R Z5340 u86 86),Z1396,Z1396⟩,⟨Z2355,(R Z6252 u94 94),Z2355,Z2355⟩,⟨(R Z3226 u94 94),Z7198,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5547 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6572,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R Z7348 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z972,(R (R Z5057 u84 84) u86 86),Z972,Z972⟩,⟨Z1907,(R (R Z5748 u48 48) u112 112),Z1907,Z1907⟩,⟨(R u127 Z2841 127),(R Z6753 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3692,Z7673,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4034 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1299,(R Z5248 u84 84),Z1299,Z1299⟩,⟨Z2218,Z6103,Z2218,Z2218⟩,⟨Z3096,(R Z7104 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4634 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1412,Z1412⟩,⟨(R (R Z2396 u106 106) u112 112),Z6290,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),Z7234,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5583 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2671,Z6616,Z2671,Z2671⟩,⟨Z3524,Z7425,Z3524,Z3524⟩⟩,⟨⟨Z1048,(R Z5086 u86 86),Z1048,Z1048⟩,⟨(R u70 Z1959 70),Z5795,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2912,Z6778,Z2912,Z2912⟩,⟨Z3732,(R Z7707 u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,Z7808,(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R (R Z5144 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2037 40),(R Z5844 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2987,(R Z6830 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),(R Z4206 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1329,(R Z5284 u84 84),Z1329,Z1329⟩,⟨Z2262,Z6164,Z2262,Z2262⟩,⟨(R u127 Z3153 127),Z7148,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4788 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1495 u94 94),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6459,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7270,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u97 97),(R (R Z5659 u48 48) u112 112),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2767,Z6683,Z2767,Z2767⟩,⟨Z3594,Z7573,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R Z7847 u116 116),(R u65 Z127 65)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2105,(R (R Z5869 u48 48) u112 112),Z2105,Z2105⟩,⟨(R Z3016 u106 106),Z6876,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5317 u86 86),Z1371,Z1371⟩,⟨Z2328,(R Z6222 u116 116),Z2328,Z2328⟩,⟨Z3200,(R Z7177 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z704,(R (R Z4890 u48 48) u112 112),Z704,Z704⟩,⟨Z1513,Z5515,Z1513,Z1513⟩,⟨(R u113 Z2572 113),(R Z6514 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z7296 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z938,(R (R (R Z5032 u48 48) u76 76) u112 112),Z938,Z938⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5721 u48 48) u112 112),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2801 u86 86),Z6731,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,(R (R Z7640 u94 94) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3878,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1287,(R Z5224 u84 84),Z1287,Z1287⟩,⟨Z2143,Z5982,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7051,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z491,Z4482,Z491,Z491⟩,⟨Z1400,(R Z5351 u86 86),Z1400,Z1400⟩,⟨Z2365,Z6264,Z2365,Z2365⟩,⟨(R u63 Z3232 63),(R Z7216 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4927 u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5555 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6584,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z7352 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z979,(R Z5063 u84 84),Z979,Z979⟩,⟨(R Z1920 u97 97),(R (R Z5757 u48 48) u112 112),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u127 Z2850 127),Z6760,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3699,Z7681,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z4066 u76 76),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1303,(R Z5259 u84 84),Z1303,Z1303⟩,⟨Z2230,Z6112,Z2230,Z2230⟩,⟨Z3109,Z7110,Z3109,Z3109⟩⟩,⟨⟨Z574,(R (R (R Z4659 u48 48) u106 106) u112 112),Z574,Z574⟩,⟨Z1424,(R (R Z5375 u86 86) u106 106),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6319,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7239 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4966 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z5607,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,⟨(R u49 Z2706 49),Z6624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R Z7431 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R Z1071 u86 86),Z5102,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u98 (R u70 Z1969 70) 98),(R (R Z5807 u48 48) u112 112),(R u98 (R u70 Z1969 70) 98),(R u98 (R u70 Z1969 70) 98)⟩,⟨(R u113 Z2940 113),Z6788,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3739,(R (R Z7720 u94 94) u116 116),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R Z7726 u94 94),(R u1 Z5 1)⟩,⟨Z1083,Z5112,Z1083,Z1083⟩,⟨Z2016,Z5815,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z6815 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u70 (R Z299 u66 66) 70) u86 86),Z4134,(R (R u70 (R Z299 u66 66) 70) u86 86),(R (R u70 (R Z299 u66 66) 70) u86 86)⟩,⟨Z1308,(R Z5267 u84 84),Z1308,Z1308⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨(R Z3119 u116 116),Z7116,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z585,(R (R Z4718 u48 48) u112 112),Z585,Z585⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5386 u48 48) u86 86) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6339 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,(R (R Z5628 u48 48) u112 112),Z1786,Z1786⟩,⟨(R u113 Z2732 113),Z6659,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3561,(R (R Z7441 u94 94) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R Z7815 u116 116),(R u1 Z38 1)⟩,⟨Z1181,(R (R Z5161 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u40 Z2049 40),(R Z5850 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2992,(R (R Z6836 u94 94) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4242 u84 84),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1337 u94 94),(R (R (R Z5299 u48 48) u84 84) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6186,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z7163,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4798 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z5418,Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6476,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7283,Z3318,Z3318⟩⟩,⟨⟨Z887,(R (R (R Z5008 u48 48) u76 76) u112 112),Z887,Z887⟩,⟨Z1818,Z5679,Z1818,Z1818⟩,⟨Z2775,Z6695,Z2775,Z2775⟩,⟨Z3614,(R Z7586 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7852 u116 116),Z141⟩,⟨Z1260,(R (R Z5198 u84 84) u86 86),Z1260,Z1260⟩,⟨Z2122,Z5895,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6882 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4402,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5331 u86 86),Z1388,Z1388⟩,⟨Z2343,Z6234,Z2343,Z2343⟩,⟨Z3209,Z7186,Z3209,Z3209⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4904 u76 76) u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1518,(R (R Z5528 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u113 (R u98 Z2577 98) 113),(R (R Z6523 u94 94) u116 116),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3433,(R Z7332 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z961,(R (R (R Z5043 u48 48) u76 76) u112 112),Z961,Z961⟩,⟨Z1896,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1896,Z1896⟩,⟨Z2806,(R Z6745 u116 116),Z2806,Z2806⟩,⟨Z3666,Z7656,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3883,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1292,(R Z5234 u84 84),Z1292,Z1292⟩,⟨Z2155,Z6007,Z2155,Z2155⟩,⟨Z3086,Z7070,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u106 106),(R (R Z4538 u48 48) u112 112),(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨Z1405,(R (R Z5356 u86 86) u106 106),Z1405,Z1405⟩,⟨(R Z2370 u48 48),Z6278,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u63 Z3242 63),Z7225,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4935 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1629,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1629,Z1629⟩,⟨Z2664,Z6595,Z2664,Z2664⟩,⟨Z3500,Z7390,Z3500,Z3500⟩⟩,⟨⟨Z990,(R Z5072 u84 84),Z990,Z990⟩,⟨(R u40 Z1927 40),(R (R Z5775 u48 48) u112 112),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u40 Z2865 40),Z6766,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3716,(R Z7686 u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R (R Z7730 u94 94) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z1100 u6 6) u24 24),Z5127,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2027 u104 104),Z5831,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z6820,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1316,(R Z5274 u84 84),Z1316,Z1316⟩,⟨Z2246,Z6150,Z2246,Z2246⟩,⟨(R Z3123 u116 116),(R Z7122 u94 94),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z591,(R Z4749 u76 76),Z591,Z591⟩,⟨Z1470,(R (R Z5397 u86 86) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6430,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),Z7261,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4982 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,(R (R Z5648 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u113 Z2743 113),Z6671,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z7465 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7836,(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),(R Z5175 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u40 Z2054 40) u48 48),(R (R Z5857 u48 48) u112 112),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3004,Z6854,Z3004,Z3004⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4266 u86 86),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1343,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1343,Z1343⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3185,Z7168,Z3185,Z3185⟩⟩,⟨⟨Z671,Z4848,Z671,Z671⟩,⟨Z1506,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1506,Z1506⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨Z3326,(R Z7287 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z913 u66 66) u84 84) u86 86),(R Z5015 u76 76),(R (R (R Z913 u66 66) u84 84) u86 86),(R (R (R Z913 u66 66) u84 84) u86 86)⟩,⟨(R u40 Z1835 40),(R (R Z5698 u48 48) u112 112),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2782,Z6700,Z2782,Z2782⟩,⟨Z3618,Z7623,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z161,Z3864,Z161,Z161⟩,⟨Z1265,(R (R Z5205 u84 84) u86 86),Z1265,Z1265⟩,⟨(R (R Z2133 u97 97) u106 106),Z5918,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3049 127),Z7041,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z471,Z4419,Z471,Z471⟩,⟨Z1393,(R (R (R Z5336 u48 48) u86 86) u112 112),Z1393,Z1393⟩,⟨Z2348,Z6246,Z2348,Z2348⟩,⟨Z3217,Z7193,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),(R Z4918 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1526,Z5536,Z1526,Z1526⟩,⟨(R u49 Z2597 49),(R Z6531 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,Z7339,Z3439,Z3439⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1901,(R (R Z5743 u48 48) u112 112),Z1901,Z1901⟩,⟨(R u127 Z2834 127),Z6749,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3689,Z7663,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,(R Z5245 u84 84),Z1296,Z1296⟩,⟨Z2212,(R Z6018 u116 116),Z2212,Z2212⟩,⟨Z3093,Z7081,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4606 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R Z5365 u86 86),Z1409,Z1409⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7230,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4940 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1650 88),(R (R Z5577 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2668,Z6607,Z2668,Z2668⟩,⟨Z3515,(R Z7396 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z1023,(R Z5078 u86 86),Z1023,Z1023⟩,⟨(R u98 Z1955 98),(R (R Z5785 u48 48) u112 112),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u88 Z2889 88),Z6775,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3725,(R (R Z7702 u94 94) u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7792,(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),Z5137,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2033 40),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2978,(R Z6826 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),Z4186,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1323,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1323,Z1323⟩,⟨Z2256,(R Z6159 u116 116),Z2256,Z2256⟩,⟨(R u63 Z3140 63),(R Z7126 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6443,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7266,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1800,Z5654,Z1800,Z1800⟩,⟨Z2753,(R Z6679 u116 116),Z2753,Z2753⟩,⟨Z3589,Z7484,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,Z7844,(R u65 Z117 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5187 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2084,(R (R Z5864 u48 48) u112 112),Z2084,Z2084⟩,⟨Z3013,Z6873,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z5311 u84 84),Z1366,Z1366⟩,⟨Z2319,Z6215,Z2319,Z2319⟩,⟨Z3197,Z7173,Z3197,Z3197⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4872 u48 48) u112 112),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1510,Z5509,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z6503 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z7291 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z922,(R Z5020 u76 76),Z922,Z922⟩,⟨(R u98 Z1846 98),(R (R Z5713 u48 48) u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2793,(R Z6708 u116 116),Z2793,Z2793⟩,⟨Z3644,Z7632,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z174,Z3874,Z174,Z174⟩,⟨Z1283,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1283,Z1283⟩,⟨Z2139,Z5963,Z2139,Z2139⟩,⟨(R u127 Z3057 127),Z7048,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,Z4458,Z480,Z480⟩,⟨Z1397,(R Z5341 u86 86),Z1397,Z1397⟩,⟨Z2356,Z6258,Z2356,Z2356⟩,⟨(R Z3227 u94 94),(R Z7199 u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4923 u76 76) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R Z7349 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z973,(R Z5059 u84 84),Z973,Z973⟩,⟨Z1911,(R (R Z5749 u48 48) u112 112),Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6755,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3694,Z7678,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4046,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1300,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1300,Z1300⟩,⟨Z2219,Z6104,Z2219,Z2219⟩,⟨Z3097,Z7106,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),(R Z4649 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1413,(R Z5371 u86 86),Z1413,Z1413⟩,⟨(R (R Z2397 u106 106) u112 112),Z6292,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R Z7235 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5585,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2672,(R Z6619 u116 116),Z2672,Z2672⟩,⟨Z3528,Z7426,Z3528,Z3528⟩⟩,⟨⟨Z1064,(R Z5087 u86 86),Z1064,Z1064⟩,⟨(R u70 Z1960 70),(R Z5797 u106 106),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u49 Z2920 49),Z6781,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3735,(R (R Z7709 u94 94) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R Z7809 u116 116),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),Z5146,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),(R Z5846 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2988,(R Z6831 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z346 79),(R Z4215 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1330,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1330,Z1330⟩,⟨(R Z2263 u48 48),Z6167,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3154 127),(R Z7149 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4789 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1496 u94 94),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z6460,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7271,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z864,(R Z5000 u76 76),Z864,Z864⟩,⟨(R Z1813 u97 97),Z5661,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2768,Z6686,Z2768,Z2768⟩,⟨Z3595,Z7577,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,Z7848,(R u65 Z128 65)⟩,⟨Z1236,(R (R Z5194 u84 84) u86 86),Z1236,Z1236⟩,⟨Z2107,(R (R Z5870 u48 48) u112 112),Z2107,Z2107⟩,⟨(R Z3017 u106 106),Z6877,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4354 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1375,Z1375⟩,⟨Z2329,(R Z6223 u116 116),Z2329,Z2329⟩,⟨Z3201,Z7179,Z3201,Z3201⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4894 u48 48) u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1514,(R (R Z5517 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6515 u94 94),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3412,(R Z7304 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z940,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z940,Z940⟩,⟨Z1871,Z5723,Z1871,Z1871⟩,⟨(R Z2802 u86 86),Z6736,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3651,(R Z7641 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z3879,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1288,(R Z5225 u84 84),Z1288,Z1288⟩,⟨Z2146,(R Z5987 u94 94),Z2146,Z2146⟩,⟨Z3068,Z7052,Z3068,Z3068⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R (R Z4498 u48 48) u112 112),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1401,(R Z5352 u86 86),Z1401,Z1401⟩,⟨Z2366,Z6270,Z2366,Z2366⟩,⟨(R u63 Z3233 63),Z7219,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4928 u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5556,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6587,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩,⟨⟨Z980,(R (R Z5066 u84 84) u106 106),Z980,Z980⟩,⟨(R Z1922 u97 97),(R (R Z5764 u48 48) u112 112),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u127 Z2852 127),(R Z6761 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3701,(R Z7682 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u66 66) 70) u86 86),(R Z4070 u76 76),(R (R u70 (R Z294 u66 66) 70) u86 86),(R (R u70 (R Z294 u66 66) 70) u86 86)⟩,⟨Z1304,(R (R Z5261 u84 84) u106 106),Z1304,Z1304⟩,⟨Z2236,Z6120,Z2236,Z2236⟩,⟨Z3110,Z7112,Z3110,Z3110⟩⟩,⟨⟨Z579,(R (R Z4678 u48 48) u112 112),Z579,Z579⟩,⟨Z1427,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6330,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7240 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4968 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5611,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u49 Z2707 49),Z6627,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,Z7432,Z3539,Z3539⟩⟩,⟨⟨(R Z1072 u86 86),Z5103,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u70 Z1970 70),(R (R Z5811 u48 48) u112 112),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2943 113),(R Z6790 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3742,(R Z7722 u94 94),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R Z7727 u94 94) u116 116),(R u1 Z6 1)⟩,⟨Z1085,Z5114,Z1085,Z1085⟩,⟨Z2022,(R (R (R Z5819 u48 48) u106 106) u112 112),Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z6816,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1310,(R Z5268 u84 84),Z1310,Z1310⟩,⟨Z2242,Z6139,Z2242,Z2242⟩,⟨Z3120,Z7117,Z3120,Z3120⟩⟩,⟨⟨Z588,Z4726,Z588,Z588⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5389 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2509 49),Z6343,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z7246 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4976 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2733 113),(R Z6663 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3566,(R Z7442 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R Z7816 u116 116),(R u1 Z43 1)⟩,⟨(R u88 Z1216 88),(R (R Z5168 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z5851 u106 106),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z2995,(R Z6837 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4250 u84 84),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1339 u94 94),(R Z5302 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6190 u94 94),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3166 127),Z7165,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4822 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,(R (R Z5427 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z6480,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7284 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z888,(R Z5009 u76 76),Z888,Z888⟩,⟨(R u40 Z1824 40),Z5686,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2776,Z6696,Z2776,Z2776⟩,⟨Z3615,(R Z7587 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z1261,(R (R Z5199 u84 84) u86 86),Z1261,Z1261⟩,⟨Z2125,Z5903,Z2125,Z2125⟩,⟨(R u63 Z3025 63),Z7037,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4406 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R (R Z5333 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨Z3211,Z7187,Z3211,Z3211⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4905 u76 76) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨Z2594,(R (R Z6524 u94 94) u116 116),Z2594,Z2594⟩,⟨Z3434,Z7334,Z3434,Z3434⟩⟩,⟨⟨Z962,(R (R (R Z5047 u48 48) u76 76) u112 112),Z962,Z962⟩,⟨Z1897,(R Z5736 u106 106),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6746,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R Z7657 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3886,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,(R Z5236 u84 84),Z1293,Z1293⟩,⟨Z2189,Z6011,Z2189,Z2189⟩,⟨Z3087,(R Z7071 u94 94),Z3087,Z3087⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨Z1406,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1406,Z1406⟩,⟨(R Z2372 u48 48),Z6280,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3244 63),Z7226,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4936 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R Z5569 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,Z6596,Z2665,Z2665⟩,⟨Z3505,(R Z7392 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z992 u24 24),(R Z5074 u86 86),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1932,(R (R Z5779 u48 48) u112 112),Z1932,Z1932⟩,⟨(R u40 Z2871 40),Z6767,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3719,Z7687,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R (R Z7731 u94 94) u116 116),(R u1 Z12 1)⟩,⟨(R (R Z1102 u6 6) u24 24),Z5128,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5832 u48 48) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6821,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4174 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,(R Z5275 u84 84),Z1317,Z1317⟩,⟨Z2250,Z6151,Z2250,Z2250⟩,⟨Z3124,(R Z7123 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z618,(R (R Z4764 u48 48) u112 112),Z618,Z618⟩,⟨Z1471,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2516 49),Z6431,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),(R Z7262 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1797,Z5650,Z1797,Z1797⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,Z7479,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,Z7839,(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5177 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z5858 u48 48) u112 112),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3006,Z6855,Z3006,Z3006⟩⟩,⟨⟨Z406,(R Z4270 u86 86),Z406,Z406⟩,⟨Z1356,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1356,Z1356⟩,⟨Z2300,Z6203,Z2300,Z2300⟩,⟨Z3194,Z7169,Z3194,Z3194⟩⟩,⟨⟨Z690,(R (R Z4855 u48 48) u112 112),Z690,Z690⟩,⟨Z1507,(R (R Z5499 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6488,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7288,Z3328,Z3328⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R (R Z5017 u48 48) u76 76) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R u40 Z1836 40),(R (R Z5703 u48 48) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2787,(R Z6703 u116 116),Z2787,Z2787⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z164,Z3866,Z164,Z164⟩,⟨Z1267,(R (R Z5206 u84 84) u86 86),Z1267,Z1267⟩,⟨(R (R Z2134 u97 97) u106 106),Z5939,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3050 127),(R Z7042 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨Z1394,(R Z5337 u86 86),Z1394,Z1394⟩,⟨Z2353,Z6248,Z2353,Z2353⟩,⟨Z3224,Z7194,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),(R Z4919 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5538 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6532 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7340 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z967 u84 84),(R Z5054 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z5746,Z1905,Z1905⟩,⟨(R u127 Z2837 127),Z6751,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3690,(R Z7664 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1297,(R Z5246 u84 84),Z1297,Z1297⟩,⟨Z2214,Z6023,Z2214,Z2214⟩,⟨Z3094,(R Z7096 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),Z4611,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1410,(R (R Z5366 u86 86) u106 106),Z1410,Z1410⟩,⟨Z2394,Z6287,Z2394,Z2394⟩,⟨(R u127 Z3250 127),Z7232,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4941 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1655 u94 94),(R (R Z5581 u48 48) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2669,Z6611,Z2669,Z2669⟩,⟨Z3517,Z7422,Z3517,Z3517⟩⟩,⟨⟨Z1025,(R (R Z5081 u86 86) u106 106),Z1025,Z1025⟩,⟨(R u98 Z1956 98),Z5788,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u88 Z2900 88),(R Z6776 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3727,(R Z7703 u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,Z7793,(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),Z5138,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2034 40),(R Z5842 u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2981,Z6827,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4190 u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R Z5282 u84 84),Z1324,Z1324⟩,⟨Z2257,(R Z6160 u116 116),Z2257,Z2257⟩,⟨(R u127 Z3151 127),(R Z7127 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4785 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1493,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6446,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7268,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4991 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z5655,Z1808,Z1808⟩,⟨Z2757,(R Z6680 u116 116),Z2757,Z2757⟩,⟨Z3591,(R Z7486 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,Z7845,(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5188 u48 48) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2086,(R (R Z5865 u48 48) u112 112),Z2086,Z2086⟩,⟨(R Z3014 u106 106),Z6874,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5312 u84 84),Z1369,Z1369⟩,⟨Z2326,Z6219,Z2326,Z2326⟩,⟨Z3198,Z7175,Z3198,Z3198⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4879 u48 48) u112 112),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1511,Z5510,Z1511,Z1511⟩,⟨(R u49 Z2548 49),(R Z6504 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩,⟨⟨Z934,(R (R (R Z5025 u48 48) u76 76) u112 112),Z934,Z934⟩,⟨(R u98 Z1848 98),Z5715,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2796,Z6711,Z2796,Z2796⟩,⟨Z3645,(R Z7638 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3875,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1285,(R Z5222 u84 84),Z1285,Z1285⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨(R u127 Z3061 127),Z7049,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,Z4466,Z483,Z483⟩,⟨Z1398,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1398,Z1398⟩,⟨Z2357,Z6260,Z2357,Z2357⟩,⟨(R Z3228 u94 94),Z7200,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4924 u76 76) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5550,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),Z6580,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z7350 u94 94) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z974,(R Z5061 u84 84),Z974,Z974⟩,⟨Z1912,Z5750,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6756,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3696,(R Z7679 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4050 u76 76),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1301,(R Z5257 u84 84),Z1301,Z1301⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨Z3100,(R Z7107 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z557 79),(R Z4651 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5372 u86 86),Z1414,Z1414⟩,⟨(R (R Z2400 u106 106) u112 112),Z6304,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7236,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4950 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u98 Z1750 98),(R (R Z5604 u48 48) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2673,(R Z6620 u116 116),Z2673,Z2673⟩,⟨Z3531,Z7429,Z3531,Z3531⟩⟩,⟨⟨Z1065,Z5088,Z1065,Z1065⟩,⟨(R u98 Z1967 98),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2921 49),(R Z6782 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3737,(R Z7718 u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7812 u116 116),(R u65 Z31 65)⟩,⟨(R u88 Z1161 88),Z5147,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2042 40),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2989,(R Z6833 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z349,(R Z4218 u84 84),Z349,Z349⟩,⟨Z1334,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1334,Z1334⟩,⟨(R Z2264 u48 48),Z6168,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u127 Z3162 127),Z7151,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4792 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1497 u94 94),(R Z5415 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),Z6464,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7278,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z875,(R Z5001 u76 76),Z875,Z875⟩,⟨(R Z1814 u97 97),Z5662,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2769,Z6687,Z2769,Z2769⟩,⟨Z3598,(R Z7583 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7849 u116 116),(R u65 Z129 65)⟩,⟨Z1239,(R (R Z5195 u84 84) u86 86),Z1239,Z1239⟩,⟨Z2108,(R (R Z5871 u48 48) u112 112),Z2108,Z2108⟩,⟨Z3018,(R Z6878 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R Z5327 u86 86),Z1376,Z1376⟩,⟨Z2338,Z6226,Z2338,Z2338⟩,⟨Z3202,Z7183,Z3202,Z3202⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4898 u48 48) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1515,Z5520,Z1515,Z1515⟩,⟨(R u113 Z2574 113),(R Z6519 u94 94),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3417,Z7305,Z3417,Z3417⟩⟩,⟨⟨Z941,(R (R Z5039 u76 76) u106 106),Z941,Z941⟩,⟨Z1892,Z5724,Z1892,Z1892⟩,⟨(R Z2803 u86 86),(R Z6737 u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3661,(R Z7642 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z3880,(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1289,(R (R Z5228 u84 84) u106 106),Z1289,Z1289⟩,⟨Z2148,Z5995,Z2148,Z2148⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),Z4502,(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z1402,(R Z5353 u86 86),Z1402,Z1402⟩,⟨Z2367,Z6272,Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z7222,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,Z5558,Z1606,Z1606⟩,⟨(R Z2645 u116 116),Z6588,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3495,Z7368,Z3495,Z3495⟩⟩,⟨⟨Z984,(R (R (R Z5069 u48 48) u84 84) u112 112),Z984,Z984⟩,⟨(R Z1923 u97 97),Z5765,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2855,Z6762,Z2855,Z2855⟩,⟨Z3703,Z7683,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1305,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1305,Z1305⟩,⟨Z2237,Z6123,Z2237,Z2237⟩,⟨Z3113,Z7113,Z3113,Z3113⟩⟩,⟨⟨Z580,(R (R Z4694 u48 48) u112 112),Z580,Z580⟩,⟨Z1433,(R Z5379 u86 86),Z1433,Z1433⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6331,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R Z7242 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4969 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R Z5613 u48 48) u112 112),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,⟨(R u49 Z2719 49),Z6628,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7435 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R Z1074 u86 86),Z5104,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1977,(R (R Z5812 u48 48) u112 112),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6791,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3743,(R Z7723 u94 94),Z3743,Z3743⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31204 ok31204)
