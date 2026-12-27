import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37846 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260681) (lf 7305703368091958116372) (lf 155653)) (node (lf 125906229436579) (lf 1026938372113596502) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808194401632412) (lf 9298194936729743179822) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 122057804218462) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502148) (lf 3375425) (lf 84670985994266) (lf 900812294652502148)) (node (lf 7315365933) (lf 9150341751067296202780) (lf 7315365933) (lf 7315365933)) (node (lf 963883583378350214) (lf 8486529204579442917448) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 110016824881924623227781164) (lf 8191147077034557440008) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10268893331) (lf 3449251) (lf 8781641067768174051376) (lf 10268893331)) (node (lf 106114751766697) (lf 8264916056523206393896) (lf 106114751766697) (lf 106114751766697)) (node (lf 64327672078421) (lf 98415417606152) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056439) (lf 693631317019148300) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 837761898996252712) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526441) (lf 9297969755648862617644) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726983244) (lf 135805658841102) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658419772) (lf 1062934181702746126) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3178773) (lf 8707754996888236507156) (lf 1204363)) (node (lf 3154452519) (lf 1117024657037197379) (lf 3154452519) (lf 3154452519)) (node (lf 12953575583) (lf 9298023806540972556346) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 8781280757807751200776) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 8707655926492527198244) (lf 9961593105864873598982)) (node (lf 130304812916909) (lf 8486340029205837201436) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 9298167936022699835476) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 891787501600555016) (lf 1957999) (lf 1957999))) (node (node (lf 48932092846089) (lf 3309953) (lf 1062952873400926268) (lf 48932092846089)) (node (lf 31339638464533) (lf 9297969753449839362088) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951430) (lf 1062947927477813256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566549) (lf 8781442889593360089100) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 1008900883859898412) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126003273486450842) (lf 8486457131592242069548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520860) (lf 1071955128611618852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2089087) (lf 999895880608120846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3359007) (lf 1071938083765469204) (lf 1155205)) (node (lf 2751766537) (lf 8855337958876459368472) (lf 2751766537) (lf 2751766537)) (node (lf 11806492703664705568816) (lf 8855337980866691924032) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8121000009) (lf 6493920521460625080328) (lf 8121000009) (lf 8121000009))) (node (node (lf 1220629) (lf 3318163) (lf 999889283538681892) (lf 1220629)) (node (lf 3154436111) (lf 9298167905236374257692) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 666609712007069708) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738740763) (lf 1080947482781679640) (lf 1071965570348023878) (lf 50031738740763)) (node (lf 516153) (lf 9298059825442386935848) (lf 516153) (lf 516153)) (node (lf 53332287332377) (lf 891811141905858572) (lf 53332287332377) (lf 53332287332377)) (node (lf 2040055) (lf 999876089399148556) (lf 2040055) (lf 2040055))) (node (node (lf 15101075615) (lf 1135002772938129454) (lf 15101075615) (lf 15101075615)) (node (lf 35738221912093) (lf 9150620983040286703660) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025195735) (lf 135802303217724) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023808625) (lf 108860241657870) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122313) (lf 3326251) (lf 846761398247063578) (lf 1122313)) (node (lf 3959808045) (lf 9372026936926361485336) (lf 3959808045) (lf 3959808045)) (node (lf 14228717700) (lf 9372026958916594040896) (lf 14228717700) (lf 14228717700)) (node (lf 909419) (lf 8707556831907562078216) (lf 909419) (lf 909419))) (node (node (lf 99516071190661) (lf 3342701) (lf 8707709976285125509168) (lf 99516071190661)) (node (lf 3288719401) (lf 9297933719155262193694) (lf 3288719401) (lf 3288719401)) (node (lf 16175079625) (lf 9150621013826612281444) (lf 16175079625) (lf 16175079625)) (node (lf 8657969201) (lf 7305577262904345001996) (lf 8657969201) (lf 8657969201))) (node (node (lf 51129237069845) (lf 1080949681804935196) (lf 1062971565098647640) (lf 51129237069845)) (node (lf 2023575) (lf 8855473075661373751336) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 98417296834574) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 792714901499052046) (lf 8523833403) (lf 8523833403))) (node (node (lf 15235063971) (lf 1080969473014235200) (lf 15235063971) (lf 15235063971)) (node (lf 103916399599773) (lf 8855301942174068244526) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051161) (lf 135802974634054) (lf 53332690051161) (lf 53332690051161)) (node (lf 116061638510497148659695712) (lf 6493947549655459119124) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 286727) (lf 3195149) (lf 8707655917696434176020) (lf 286727)) (node (lf 125906229469349) (lf 1080987065200279648) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592315) (lf 8264979113515059462196) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 130853897240686) (lf 15369789605) (lf 15369789605))) (node (node (lf 3020005381) (lf 3522881) (lf 990876589007536154) (lf 3020005381)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 8855473093253559795784) (lf 1646665) (lf 1646665)) (node (lf 139104127639781) (lf 7305757404690416893960) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3219847) (lf 999895882890199088) (lf 10671546515)) (node (lf 864788446912544936) (lf 9150359772062875484200) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510330785941) (lf 806234502379896840) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056419) (lf 738667310608580620) (lf 2056419) (lf 2056419))) (node (node (lf 10537312397) (lf 1026913083346157608) (lf 10537312397) (lf 10537312397)) (node (lf 16711622825) (lf 9150422824656682041388) (lf 16711622825) (lf 16711622825)) (node (lf 105181121517887267174711324) (lf 1071955127537877012) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067180221) (lf 846766893925957646) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 872488965) (lf 3326229) (lf 999880487445659668) (lf 872488965)) (node (lf 11745435815) (lf 1135043454868357240) (lf 11745435815) (lf 11745435815)) (node (lf 17114325179) (lf 9150593969139103825978) (lf 17114325179) (lf 17114325179)) (node (lf 8121016421) (lf 738665108095483912) (lf 8121016421) (lf 8121016421))) (node (node (lf 3288440841) (lf 3211609) (lf 846766895805202468) (lf 3288440841)) (node (lf 130303739076749) (lf 8486403079600620503068) (lf 130303739076749) (lf 130303739076749)) (node (lf 876635) (lf 9150666041026793046100) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 1071931485487562760) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10330573028832560988168) (lf 123154631229507) (lf 8707854098070271393852) (lf 10330573028832560988168)) (node (lf 93091568025198314593337364) (lf 9150422822457658785832) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 98415418540040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 8117414146134136815628) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 1116987274916986924) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026797) (lf 9150548925446248644652) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690034775) (lf 891811144321777712) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457101795695841518534718) (lf 891816085010481166) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3227941) (lf 738675007189975066) (lf 1105927)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575601) (lf 8265105220901695832128) (lf 12953575601) (lf 12953575601)) (node (lf 8121098281) (lf 8117233999950018412552) (lf 8121098281) (lf 8121098281))) (node (node (lf 46732801187861) (lf 3490145) (lf 8191345250811324891172) (lf 46732801187861)) (node (lf 91277957943850287122137102) (lf 9150611967044938924060) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862223) (lf 9298185957018279116896) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 846753699786244108) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404369013426366930962) (lf 711654512359882780) (lf 8781641079862801956934) (lf 10404369013426366930962)) (node (lf 1515699) (lf 8412670153098246389800) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 76973800620044) (lf 66526963769417) (lf 66526963769417)) (node (lf 2039929) (lf 8191345237617185357836) (lf 2039929) (lf 2039929))) (node (node (lf 15101075609) (lf 1135006071473012788) (lf 15101075609) (lf 15101075609)) (node (lf 68723570810909) (lf 9372026947921477763116) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025162911) (lf 1112518862949941308) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023743041) (lf 130849266401294) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4899282953) (lf 3375413) (lf 8781496940485470027802) (lf 4899282953)) (node (lf 1342130966160048162) (lf 8412426952121298173980) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1630279) (lf 8855392028460266979400) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 6936714436824497684488) (lf 16040943843) (lf 16040943843))) (node (node (lf 6641530511650192507012) (lf 3260783) (lf 8117459201921619902512) (lf 6641530511650192507012)) (node (lf 4362477613) (lf 9371729702649489375262) (lf 4362477613) (lf 4362477613)) (node (lf 16107962574) (lf 9150666050922397696102) (lf 16107962574) (lf 16107962574)) (node (lf 16175194289) (lf 8707529812508821061644) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537050976269) (lf 774706006654812190) (lf 129750962896984) (lf 33537050976269)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 135802302988302) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 990873288056143886) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 963880280748900424) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 8265042160611307880494) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585320401457348696) (lf 129754385449048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 8117261028144852451348) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 8117414150532183326740) (lf 9518817198302440767492)) (node (lf 125906229436549) (lf 1035953267949748324) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228341807) (lf 8486403092794760036404) (lf 4228341807) (lf 4228341807)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3227975) (lf 8781713113267584204826) (lf 774704907278172292)) (node (lf 33538124849165) (lf 6862972507520915324956) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286921) (lf 9150666034429723279432) (lf 5973286921) (lf 5973286921)) (node (lf 132507057823917) (lf 8707709954294892953608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429642887) (lf 3441021) (lf 891816086218522684) (lf 14429642887)) (node (lf 1080969475564863656) (lf 8264925063722461151272) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134705007206549) (lf 891811141637423112) (lf 134705007206549) (lf 134705007206549)) (node (lf 1859763) (lf 8781388846397831544844) (lf 1859763) (lf 1859763))) (node (node (lf 14832345229) (lf 1134999474403246120) (lf 14832345229) (lf 14832345229)) (node (lf 67624059232283) (lf 9371810775139363586092) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890977949) (lf 990890334647713818) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664395965) (lf 999889283538255886) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 8707854076080038838292) (lf 2483134469)) (node (lf 15503515811) (lf 1144052853146370172) (lf 15503515811) (lf 15503515811)) (node (lf 9371810785588751483038) (lf 8855473085556978401338) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7584145481) (lf 74772696383496) (lf 7584145481) (lf 7584145481))) (node (node (lf 1204243) (lf 3195229) (lf 8781496945983028166692) (lf 1204243)) (node (lf 1062946280693858444) (lf 8412670146501176623132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695883) (lf 8412724221582542372950) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332567638062) (lf 8781641045777941495816) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268893321) (lf 756688309610414104) (lf 8781650081564498575420) (lf 10268893321)) (node (lf 134702859460773) (lf 9150449844055423057960) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106603545) (lf 135799081385996) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980549845) (lf 846753704350023692) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966579351) (lf 837765197531136046) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504349) (lf 8855446056262632734764) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 999897535378866224) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678910) (lf 1062952873400696846) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617368583) (lf 3326247) (lf 6936768489915630878746) (lf 2617368583)) (node (lf 101716168319113) (lf 8855401009271242670104) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953526449) (lf 9150593972437638709312) (lf 12953526449) (lf 12953526449)) (node (lf 13282160192310947151912) (lf 666607520231620616) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 83418980840614172431630340) (lf 3228009) (lf 8781650068370359042084) (lf 83418980840614172431630340)) (node (lf 1071961176731410598) (lf 9298194926834138529820) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1827023) (lf 9371981940512506298464) (lf 1827023) (lf 1827023)) (node (lf 70926084202605) (lf 999876089398542348) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6862900449933387776138) (lf 837755301926486044) (lf 999907977518104646) (lf 6862900449933387776138)) (node (lf 1564851) (lf 9150548923247225389096) (lf 1564851) (lf 1564851)) (node (lf 103972048137830297584173128) (lf 999897532962947084) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712122612) (lf 8707863078881247084556) (lf 16712122612) (lf 16712122612))) (node (node (lf 123158188507288) (lf 1080966174479351866) (lf 123158188507288) (lf 123158188507288)) (node (lf 95509714830349899516968988) (lf 7084360467899201519662) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202699579551) (lf 108863664357446) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590849) (lf 1071977664975962126) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261111943) (lf 3359031) (lf 8191246166121964421146) (lf 110512261111943)) (node (lf 3288703013) (lf 6420223628153316507676) (lf 3288703013) (lf 3288703013)) (node (lf 98531217785703672605851654) (lf 8855401035659521736776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930637) (lf 8191093033839028895752) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7822230220957683957892) (lf 3408241) (lf 891809491833110576) (lf 7822230220957683957892)) (node (lf 7583834161) (lf 8855401012569777553438) (lf 7583834161) (lf 7583834161)) (node (lf 14698586323) (lf 9298276037806919712880) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 6493947545257412608012) (lf 958515) (lf 958515))) (node (node (lf 10478020865789331144716) (lf 963857191004717086) (lf 999920072146010204) (lf 10478020865789331144716)) (node (lf 8120705081) (lf 8264925065921484406828) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 7986675726) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 81372450553870) (lf 16846250171) (lf 16846250171))) (node (node (lf 88253503491431971867082756) (lf 1135017066589290568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 9371846805035894243374) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 16576938072) (lf 15101321437) (lf 15101321437)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 846758102396534804) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1144039659006836836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 9298167918430513791028) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 630578720528236552) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497671) (lf 3162443) (lf 7305703376888051138596) (lf 2080497671)) (node (lf 103915728511141) (lf 9150368772665060474908) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646729) (lf 9372081006510169096264) (lf 1646729) (lf 1646729)) (node (lf 1080994218402152620) (lf 8117459179931387346952) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346069) (lf 3506559) (lf 8781541995173441486908) (lf 48929945346069)) (node (lf 1532083) (lf 9297942731852075089960) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 990890333439754248) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389599349) (lf 792710506137124876) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 864785695783780396) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 8486403088396713525292) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 891811143516471332) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054572732) (lf 846773490995822606) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074084997) (lf 3293467) (lf 8781650059574266019860) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 9297969744653746339864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 9298276008120105762874) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912811049) (lf 1071931485486956552) (lf 6912811049) (lf 6912811049))) (node (node (lf 14161191059) (lf 3342685) (lf 8191246171619522560036) (lf 14161191059)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 128657491869834) (lf 9371954913417183887446) (lf 128657491869834) (lf 128657491869834)) (node (lf 140203907735787) (lf 999873892657643528) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393353) (lf 900803497686532120) (lf 1071960073998024764) (lf 12416393353)) (node (lf 9002857885867424759972) (lf 8412616109902717845544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882121) (lf 806241099718197260) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443416757) (lf 8707754992490189996044) (lf 16443416757) (lf 16443416757))) (node (node (lf 12953313437) (lf 1026916381881040942) (lf 12953313437) (lf 12953313437)) (node (lf 68723570860061) (lf 8486529189186280128556) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 98418102894640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841401) (lf 990900775847247886) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 8191147086930162090010) (lf 13355786375)) (node (lf 792726454291169416) (lf 9298167903037351002136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295834757) (lf 9298194946625347829824) (lf 14295834757) (lf 14295834757)) (node (lf 7449976939) (lf 7305604282303086018568) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3195245) (lf 7305757426680649449520) (lf 117108525670547)) (node (lf 130854635823270) (lf 9372062967922403770396) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040845519) (lf 9298276029010826690656) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202545) (lf 5682263784414951669772) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 8043618172539877081226) (lf 963856091493089308) (lf 999920069864292440) (lf 8043618172539877081226)) (node (lf 1564823) (lf 9371954888128416448552) (lf 1564823) (lf 1564823)) (node (lf 103972048137830297449857048) (lf 1112519959240359948) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712122552) (lf 1062926486464200716) (lf 16712122552) (lf 16712122552))) (node (node (lf 303139) (lf 900825487919087680) (lf 303139) (lf 303139)) (node (lf 139101174472891) (lf 8486340039101441851438) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918371161129118) (lf 1062958375723958342) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926621089889) (lf 122054381387790) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 900803497552822404) (lf 3178813) (lf 990876586591584282) (lf 900803497552822404)) (node (lf 4094009381) (lf 8264898035527627112476) (lf 4094009381) (lf 4094009381)) (node (lf 127007083520135) (lf 8855446071655795523656) (lf 127007083520135) (lf 127007083520135)) (node (lf 110016824881924623630630956) (lf 6936768480020026228744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838675991) (lf 3424627) (lf 1071953475720118320) (lf 5838675991)) (node (lf 132503030849709) (lf 8855473070163815612446) (lf 132503030849709) (lf 132503030849709)) (node (lf 981902380739747986) (lf 630578718045208584) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056437) (lf 8117261023746805940236) (lf 2056437) (lf 2056437))) (node (node (lf 10537361549) (lf 1116979578335592478) (lf 8781713150650979549278) (lf 10537361549)) (node (lf 12953526453) (lf 9297942734051098345516) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057749) (lf 122057803939854) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 891797393312530446) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517145063587) (lf 1026937272601968724) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905906333) (lf 8486529190285791756334) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 135804451029084) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 8117306064141126238228) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 792714904183635988) (lf 286725)) (node (lf 99517413531813) (lf 1035945571368353878) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298010295745849426076) (lf 9371981913024715604014) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7315693605) (lf 1071986465699643500) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155211) (lf 3408193) (lf 8191345245313766752282) (lf 1155211)) (node (lf 7315234829) (lf 9297915703657241051164) (lf 7315234829) (lf 7315234829)) (node (lf 1035941177416278150) (lf 8855464086054305038408) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507057873125) (lf 8707655911099364409352) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10671562903) (lf 3506553) (lf 990888683635441712) (lf 10671562903)) (node (lf 132503030833321) (lf 8412490009113151242280) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133264076821) (lf 135798812950536) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 6493992581253686394892) (lf 2023651) (lf 2023651))) (node (node (lf 103914386186381) (lf 900812293779554344) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 7084387488397454164012) (lf 12953526425) (lf 12953526425)) (node (lf 105180088500219139439820828) (lf 12013535246) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658288700) (lf 1071941381091704846) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335435) (lf 3195157) (lf 8781541973183208931348) (lf 1335435)) (node (lf 6912598055) (lf 1135039056821846128) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 9371846811632964010042) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720617126) (lf 630578723212591112) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1006739465) (lf 3342667) (lf 8781442902787499622436) (lf 1006739465)) (node (lf 130304007577741) (lf 9150422815860589019164) (lf 130304007577741) (lf 130304007577741)) (node (lf 876623) (lf 8855464092651374805076) (lf 876623) (lf 876623)) (node (lf 69826572574827) (lf 990866690986934280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10330428896601853558792) (lf 85771235647516) (lf 1071960072789884988) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 7379535391378320605224) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 1062924286836965384) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566517) (lf 792710508821479436) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 1026915282369413164) (lf 52228882915343) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 9150539918246993887276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135028616763703452) (lf 98417297588260) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023726687) (lf 1062946276330831886) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11074183301) (lf 3490079) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 3288670217) (lf 9150485864056349065240) (lf 3288670217) (lf 3288670217)) (node (lf 11806492703664571351088) (lf 9150485886046581620800) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8120999977) (lf 6936642379230459625480) (lf 8120999977) (lf 8120999977))) (node (node (lf 29139004497941) (lf 3342687) (lf 1062939679261392932) (lf 29139004497941)) (node (lf 7449468943) (lf 9371954881531346681884) (lf 7449468943) (lf 7449468943)) (node (lf 6375989319) (lf 9372081014206750490710) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 693631310173945868) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10404224882845128286226) (lf 1116976279800709144) (lf 108860241805382) (lf 10404224882845128286226)) (node (lf 466967) (lf 9371846801737359360040) (lf 466967) (lf 466967)) (node (lf 66526426865737) (lf 1112497969007476748) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089207) (lf 1062926485121859596) (lf 2089207) (lf 2089207))) (node (node (lf 12953297049) (lf 1008905281906409524) (lf 12953297049) (lf 12953297049)) (node (lf 68723839311917) (lf 9298194935630231552044) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862875) (lf 999902483382517820) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808609) (lf 120952453791758) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1677795335) (lf 3457325) (lf 8117414153830718210074) (lf 1677795335)) (node (lf 3959791651) (lf 6198817663272125448220) (lf 3959791651) (lf 3959791651)) (node (lf 15302459524) (lf 9298276011418640646208) (lf 15302459524) (lf 15302459524)) (node (lf 16040960235) (lf 8781343808202534502408) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3162479) (lf 8781496952580097933360) (lf 117110136316053)) (node (lf 4362477615) (lf 9371720695450234617886) (lf 4362477615) (lf 4362477615)) (node (lf 131956429406408) (lf 9150666049822886068324) (lf 131956429406408) (lf 131956429406408)) (node (lf 13577380161132323242032) (lf 666609716570521612) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 33537051025421) (lf 1116978478823964700) (lf 1071978764487606360) (lf 33537051025421)) (node (lf 9076653869361316282518) (lf 9150620980841263448104) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 98418102239246) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 846758097832804366) (lf 17114833147) (lf 17114833147))) (node (node (lf 1017911383462019235) (lf 1116998270033264704) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021037) (lf 9150449847353957941294) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329693) (lf 120958292295768) (lf 70925010329693) (lf 70925010329693)) (node (lf 116061638510494949099438144) (lf 6936669407425293664276) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 8781442893991406600212) (lf 286739)) (node (lf 125905424130181) (lf 1117015862219309152) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 9297996781644673400884) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 630578715562180616) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020136461) (lf 3547567) (lf 8707863086577828479002) (lf 3020136461)) (node (lf 33538393350157) (lf 8486276978811053899804) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 9150620998433449492552) (lf 5973286983) (lf 5973286983)) (node (lf 130307900350637) (lf 846751502642413576) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429642899) (lf 3375485) (lf 8781713125362212110384) (lf 14429642899)) (node (lf 1080961229026328744) (lf 9297933724652820332584) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916693) (lf 806241099449761800) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 8117306059743079727116) (lf 2056403) (lf 2056403))) (node (node (lf 12684861589) (lf 1035920282600914984) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 9297996777246626889772) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715324264476) (lf 806241100657721370) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139105067049149) (lf 891802890870751246) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 1062930883168370708) (lf 1409359877)) (node (lf 11342766215) (lf 1135043453861691459) (lf 11342766215) (lf 11342766215)) (node (lf 12819226783) (lf 9298167921729048674362) (lf 12819226783) (lf 12819226783)) (node (lf 6913040457) (lf 792708304429236232) (lf 6913040457) (lf 6913040457))) (node (node (lf 149536802717708) (lf 3227993) (lf 8117414159328276348964) (lf 149536802717708)) (node (lf 130304812884109) (lf 9150485866255372320796) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328519692063703106) (lf 9298239993616737894484) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 69826438291503) (lf 74775381344264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573028832560971784) (lf 125353654517827) (lf 8781641074365243818044) (lf 10330573028832560971784)) (node (lf 103916265447589) (lf 9297996775047603634216) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 76969236611084) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114389) (lf 8191201122429109239820) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671579287) (lf 1135001673426501676) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026781) (lf 9298122878036193493036) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701915) (lf 98418102566960) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204578824415) (lf 103359999082510) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 8117306067439661121562) (lf 1006706695)) (node (lf 97318121824393) (lf 8855392002071987912728) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 9150548936441364922432) (lf 106115557171377) (lf 106115557171377)) (node (lf 7583899689) (lf 8191020976244990836744) (lf 7583899689) (lf 7583899689))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 8707854084876131860516) (lf 83417800140907063963435012)) (node (lf 131403519221927) (lf 9298185919634883772444) (lf 131403519221927) (lf 131403519221927)) (node (lf 6375989263) (lf 8855473106447699329120) (lf 6375989263) (lf 6375989263)) (node (lf 9372022478413690945710) (lf 891789696731037708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421711769747) (lf 756690508633669660) (lf 990900778263347270) (lf 87421711769747)) (node (lf 1564857) (lf 9150539916047970631720) (lf 1564857) (lf 1564857)) (node (lf 53332287234073) (lf 135799081992204) (lf 53332287234073) (lf 53332287234073)) (node (lf 8658034777) (lf 8707854071681992327180) (lf 8658034777) (lf 8658034777))) (node (node (lf 105563720745112) (lf 864793392365174842) (lf 105563720745112) (lf 105563720745112)) (node (lf 68723570745373) (lf 9298276000423524368428) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862863) (lf 1071960077420576828) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023611969) (lf 8590655502) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 79791760605869319544422404) (lf 3391797) (lf 846761400931418138) (lf 79791760605869319544422404)) (node (lf 1342130966965370924) (lf 9150296715071022415900) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 56630687899719) (lf 9371900862525073948744) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846282987) (lf 7305649318299359805448) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 8191246178216592326704) (lf 7822122132367603810436)) (node (lf 7583703085) (lf 7896107270340352737310) (lf 7583703085) (lf 7583703085)) (node (lf 16107962568) (lf 9372026979807314968678) (lf 16107962568) (lf 16107962568)) (node (lf 16175177905) (lf 8781316788803793485836) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129237020685) (lf 783713205909569566) (lf 130850474541144) (lf 51129237020685)) (node (lf 8120639541) (lf 9372080988917983051816) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 108863664209934) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 999880487445102606) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 1026930675532202056) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 8412616113201252728878) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585337444088922200) (lf 135805524607064) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3227907) (lf 8191048004439824875540) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 8191201126827155750932) (lf 1106053)) (node (lf 6641602578041397330052) (lf 1080989264223535204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341791) (lf 9371846808334429126708) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260004) (lf 6493884492663606050824) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 85771370446980) (lf 3260743) (lf 1062934183045595162) (lf 85771370446980)) (node (lf 59926403915789) (lf 7084333436405832597532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646791) (lf 9372026963314640552008) (lf 1646791) (lf 1646791)) (node (lf 139104396091565) (lf 8781496930589865377800) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 3539325) (lf 8117459208518689669180) (lf 7895918115861830975622)) (node (lf 434227) (lf 8486285992607378423848) (lf 434227) (lf 434227)) (node (lf 16443416725) (lf 1112497968739041288) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 738667313292935180) (lf 1728691) (lf 1728691))) (node (node (lf 14832607389) (lf 783720902490964012) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124558541550665754) (lf 7896107278036934131756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733455517) (lf 1112510064575086618) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 1062939679260966926) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2483200005) (lf 3195163) (lf 8781641052375011262484) (lf 2483200005)) (node (lf 11745419399) (lf 8855148807692109463576) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 9150620990736868098106) (lf 1581121) (lf 1581121)) (node (lf 7584145449) (lf 990866690986328072) (lf 7584145449) (lf 7584145449))) (node (node (lf 1812111379) (lf 3244381) (lf 846766898489557028) (lf 1812111379)) (node (lf 1062952877965025420) (lf 8486457122796149047324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 8486511197877514797142) (lf 1925339) (lf 1925339)) (node (lf 110621361578709332299202606) (lf 990866693402886152) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268876937) (lf 774702708119928856) (lf 999902479959965756) (lf 10268876937)) (node (lf 134702859460757) (lf 9371810772940340330536) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348809) (lf 806229005090111500) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 891789697939456012) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966841503) (lf 864786795295408174) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860085) (lf 9150593961442522431532) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 1112511165563125808) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443547838) (lf 1071960072789655566) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 7305703371390492999706) (lf 4764852231)) (node (lf 101716705222793) (lf 9150548914451132366872) (lf 101716705222793) (lf 101716705222793)) (node (lf 869299194305118384) (lf 9298167925027583557696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13282196226605658472488) (lf 6051225685288554807304) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 83418980840616371454885892) (lf 3309929) (lf 999889285820432420) (lf 83418980840616371454885892)) (node (lf 130853696299174) (lf 9150666010240467468316) (lf 130853696299174) (lf 130853696299174)) (node (lf 1958095) (lf 9150666047623862812768) (lf 1958095) (lf 1958095)) (node (lf 62129856946225) (lf 1062926485121253388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8043492070650799079562) (lf 864776899690758172) (lf 8781713137456840015942) (lf 8043492070650799079562)) (node (lf 1466535) (lf 8412724196293774934056) (lf 1466535) (lf 1466535)) (node (lf 103971162662587912732344344) (lf 1112511163147206668) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905708437688) (lf 8781650055176219508748) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123158188490904) (lf 1116994971498381370) (lf 123158188490904) (lf 123158188490904)) (node (lf 106115557187765) (lf 8486313017503677579310) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194702) (lf 135802974306374) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889525345) (lf 120954869743630) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 92919001325701) (lf 3408183) (lf 8707755000186771390490) (lf 92919001325701)) (node (lf 4094042157) (lf 6862945485923151052828) (lf 4094042157) (lf 4094042157)) (node (lf 98531217821735768159698950) (lf 9150548940839411433544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930605) (lf 8707601867903835865096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7822230220957885309060) (lf 3457393) (lf 990888681219489840) (lf 7822230220957885309060)) (node (lf 91882494649641645491191848) (lf 9371909846634584522782) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916691) (lf 9372063014101892137072) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 6936669403027247153164) (lf 1007667) (lf 1007667))) (node (node (lf 10478164998020038606868) (lf 1008893187278503966) (lf 8781713149551467921500) (lf 10478164998020038606868)) (node (lf 3825541145) (lf 8486285994806401679404) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 16576610318) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 738675003700232206) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274378863047984037892) (lf 1144024265844047944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103915996946589) (lf 9150539919346505515054) (lf 103915996946589) (lf 103915996946589)) (node (lf 1843423) (lf 999920075568562268) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 6936714443421567451156) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 891794095985967124) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1080990363735162982) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 9150666023434607001652) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 8117197971152999383048) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3154370575) (lf 3195211) (lf 792723700276658212) (lf 3154370575)) (node (lf 97318390243469) (lf 7896017197248293535772) (lf 97318390243469) (lf 97318390243469)) (node (lf 630851) (lf 8265105231896812109908) (lf 630851) (lf 630851)) (node (lf 1135039063399415980) (lf 8191246156226359771144) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 48929945346057) (lf 3178881) (lf 891816088902877244) (lf 48929945346057)) (node (lf 1466531) (lf 9371729708147047514152) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 999897532694511624) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 8117360102938608271372) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414155484147122316) (lf 900814492802809900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 9150485875051465343020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103053717661) (lf 98417297260580) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548160517701820) (lf 891809487940616206) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1122437) (lf 3326235) (lf 999880489727410196) (lf 1122437)) (node (lf 1384489) (lf 7896107267041817853976) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 7896107289032050409536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121098341) (lf 74775380738056) (lf 8121098341) (lf 8121098341))) (node (node (lf 10403111059) (lf 3162463) (lf 8707755005684329529380) (lf 10403111059)) (node (lf 3288719375) (lf 8412724189696705167388) (lf 3288719375) (lf 3288719375)) (node (lf 7315628109) (lf 8855464093750886432854) (lf 7315628109) (lf 7315628109)) (node (lf 140203907735783) (lf 8781713103371979554824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 828746454143238280) (lf 954846693215076376) (lf 990900775847395398) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 8486403086197690269736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 1112485874379390988) (lf 48934106505241) (lf 48934106505241)) (node (lf 991351) (lf 8781541968785162420236) (lf 991351) (lf 991351))) (node (node (lf 15100797085) (lf 1035923581135798318) (lf 15100797085) (lf 15100797085)) (node (lf 35738221977645) (lf 8855464070661142249516) (lf 35738221977645) (lf 35738221977645)) (node (lf 105784551419033653416149022) (lf 135801498239024) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841393) (lf 999907975236206606) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355901063) (lf 3244331) (lf 8707655920994969059354) (lf 13355901063)) (node (lf 828755251310133384) (lf 8855464059666025971736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15369576581) (lf 9371981922920320254016) (lf 15369576581) (lf 15369576581)) (node (lf 7315742819) (lf 693629115311538184) (lf 7315742819) (lf 7315742819))) (node (node (lf 117110136283283) (lf 3244397) (lf 846773492874969136) (lf 117110136283283)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 15101190345) (lf 9372063005305799114848) (lf 15101190345) (lf 15101190345)) (node (lf 8657969261) (lf 6051198665889813790732) (lf 8657969261) (lf 8657969261))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1062970465587003480) (lf 1286173)) (node (lf 2023615) (lf 8486529186987256873000) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 98415686975500) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1071933685718958092) (lf 2056315) (lf 2056315))) (node (node (lf 6644080675) (lf 1008911878976176192) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 9150422825756193669166) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918370892693662) (lf 1071965574978715718) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926621089857) (lf 1071986461069115406) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 900812293645844612) (lf 3244349) (lf 999883785980543002) (lf 900812293645844612)) (node (lf 3020201997) (lf 8412471988117571960860) (lf 3020201997) (lf 3020201997)) (node (lf 127008023109831) (lf 9150593976835685220424) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016382146554406048989228) (lf 7305703361494888349704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2080563219) (lf 3252619) (lf 96765613899824) (lf 2080563219)) (node (lf 106114751783081) (lf 9150666011339979096094) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 806221308240166920) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8191048000041778364428) (lf 2007267) (lf 2007267))) (node (node (lf 12684861595) (lf 1134993976845107230) (lf 1062971566440939614) (lf 12684861595)) (node (lf 12416622761) (lf 9371729710346070769708) (lf 12416622761) (lf 12416622761)) (node (lf 53332555767837) (lf 135804584968206) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 84668301131790) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905424130211) (lf 1117009265149542484) (lf 125905424130211) (lf 125905424130211)) (node (lf 7084401006900703232156) (lf 9150611976940543574062) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 1062971569863491678) (lf 15369789603) (lf 15369789603)) (node (lf 3178761) (lf 8191093040436098662420) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 8117360107336654782484) (lf 548869)) (node (lf 125905692598437) (lf 1144031962425442390) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808193998979228) (lf 9298276001523035996206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676963) (lf 1112519965682810988) (lf 15906676963) (lf 15906676963))) (node (node (lf 1269899) (lf 3440961) (lf 8707854079378573721626) (lf 1269899)) (node (lf 33538393350181) (lf 6862963500321660567580) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035945575462789254) (lf 9150611991234194735176) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104396091627) (lf 8781442887394336833544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 3539321) (lf 8707863098672456384560) (lf 10268893319)) (node (lf 132504104607917) (lf 8486276985408123666472) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327403610133) (lf 806229004821676040) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023635) (lf 6936714439023520940044) (lf 2023635) (lf 2023635))) (node (node (lf 121506572230797) (lf 954855489308098600) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 8264979109117012951084) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983196) (lf 16576937998) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852675792886373586534460) (lf 84670985486350) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335443) (lf 3227925) (lf 891794098670321684) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1144046256076603504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 9150539925943575281722) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 666607512983814152) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288457229) (lf 3359063) (lf 792723702961012772) (lf 3288457229)) (node (lf 103915460010125) (lf 9371783744745506291740) (lf 103915460010125) (lf 103915460010125)) (node (lf 745539) (lf 8855473099850629562452) (lf 745539) (lf 745539)) (node (lf 69826572574823) (lf 999873890375893000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10330573011789929414664) (lf 94567328669740) (lf 103362683666492) (lf 10330573011789929414664)) (node (lf 64324987297813) (lf 8486340035802906968104) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108003719927611542) (lf 1071955126732570632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564533) (lf 7305757406889440149516) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850382935736334) (lf 1035922481624170540) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 9298113870836938735660) (lf 1548349) (lf 1548349)) (node (lf 1135030266232471708) (lf 846775148047990832) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138711704186634747966) (lf 1071953475719790606) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1220741) (lf 3178789) (lf 6936714446720102334490) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 9371846792941266337816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691421873) (lf 9298059838636526469184) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778593321) (lf 7305577260705321746440) (lf 6778593321) (lf 6778593321))) (node (node (lf 46731190542357) (lf 3375457) (lf 1071946878650351652) (lf 46731190542357)) (node (lf 61026049777679) (lf 8486529180390187106332) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 738667307118739468) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404368998033204142098) (lf 1134990678310223896) (lf 8191345269503022563398) (lf 10404368998033204142098)) (node (lf 516119) (lf 7896161319033439420456) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 76971719942156) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023655) (lf 1071933684510818316) (lf 2023655) (lf 2023655))) (node (node (lf 15100780697) (lf 1026919680415924276) (lf 15100780697) (lf 15100780697)) (node (lf 68723839311901) (lf 9371981911925203976236) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025162959) (lf 1112511166368432188) (lf 123710025162959) (lf 123710025162959)) (node (lf 70927023808577) (lf 122052099637262) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2751668233) (lf 3359023) (lf 8191201130125690634266) (lf 2751668233)) (node (lf 7181131821) (lf 7895918118056491204636) (lf 7181131821) (lf 7181131821)) (node (lf 125358554284164) (lf 9372062987713613070400) (lf 125358554284164) (lf 125358554284164)) (node (lf 15906726115) (lf 693629117995892744) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136348821) (lf 3211631) (lf 846773495559323696) (lf 117110136348821)) (node (lf 7583703087) (lf 8486285987109820284958) (lf 7583703087) (lf 7583703087)) (node (lf 15034073288) (lf 9298240002412830916708) (lf 15034073288) (lf 15034073288)) (node (lf 16175194349) (lf 8117234002149041668108) (lf 16175194349) (lf 16175194349))) (node (node (lf 51129237069837) (lf 1134992877333479452) (lf 122054381387864) (lf 51129237069837)) (node (lf 1515577) (lf 9150666016837537234984) (lf 1515577) (lf 1515577)) (node (lf 14832853203) (lf 135801497583630) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 891794094777597966) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351717) (lf 1135012668542779456) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 9298023799943902789678) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329689) (lf 122057803939928) (lf 70925010329689) (lf 70925010329689)) (node (lf 116061638501487749844697152) (lf 7305604288900155785236) (lf 116061638501487749844697152) (lf 116061638501487749844697152))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 792714906867990548) (lf 548883)) (node (lf 99517413499013) (lf 1135030260728823904) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 8265006135112823734324) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079461) (lf 5460866824533992112136) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5167751181) (lf 3162439) (lf 8781650062872800903194) (lf 5167751181)) (node (lf 59927477755949) (lf 9150359765465805717532) (lf 59927477755949) (lf 59927477755949)) (node (lf 48933166964745) (lf 9298194951023394340936) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639725) (lf 8117414143935113560072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546503) (lf 3391869) (lf 1062946277673500720) (lf 10671546503)) (node (lf 1080969475564880044) (lf 9371720700947792756776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443482325) (lf 1112485874110955528) (lf 16443482325) (lf 16443482325)) (node (lf 2056371) (lf 8191093036038052151308) (lf 2056371) (lf 2056371))) (node (node (lf 14832345237) (lf 1080956278874701864) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 1112485875318915098) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527069) (lf 90165859352590) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 1071938082557329428) (lf 2483101701)) (node (lf 15503532199) (lf 1144050654123114616) (lf 15503532199) (lf 15503532199)) (node (lf 17114325167) (lf 8855464078357723643962) (lf 17114325167) (lf 17114325167)) (node (lf 6913040425) (lf 846751500762988552) (lf 6913040425) (lf 6913040425))) (node (node (lf 149536802717704) (lf 3277145) (lf 8191201135623248773156) (lf 149536802717704)) (node (lf 846773498580074636) (lf 9371846795140289593372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794255) (lf 9298276022413756923988) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567834702) (lf 8191345235418162102280) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893333) (lf 702645114081869848) (lf 990895280705208380) (lf 10268893333)) (node (lf 103916265447573) (lf 8265006128515753967656) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 98415686041612) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712114357) (lf 8707709956493916209164) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819095707) (lf 1144008872681259052) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311931) (lf 9371909854331165917228) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 135801497911344) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 990895278289027086) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 8781388854094412939290) (lf 4764803079)) (node (lf 101716705222821) (lf 9150539907251877609496) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559225) (lf 9371909865326282195008) (lf 12953559225) (lf 12953559225)) (node (lf 8120770601) (lf 8707529810309797806088) (lf 8120770601) (lf 8120770601))) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 8781641061171104284708) (lf 83418980732527781374738436)) (node (lf 131404458762415) (lf 8855473069064303984668) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 9150621011627589025888) (lf 7449731087) (lf 7449731087)) (node (lf 1974385) (lf 76971719639052) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 774704907143184412) (lf 8707863110767084290118) (lf 102815008792731)) (node (lf 1515687) (lf 9298113868637915480104) (lf 1515687) (lf 1515687)) (node (lf 66526963769369) (lf 990890333708189708) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034745) (lf 8781641047976964751372) (lf 8658034745) (lf 8658034745))) (node (node (lf 123155906789528) (lf 1008908580441292858) (lf 123155906789528) (lf 123155906789528)) (node (lf 95507501207548606221221916) (lf 9372062976718496792620) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202833862815) (lf 103366106546236) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590897) (lf 999920069864292366) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 92919001325703) (lf 3424565) (lf 891797394520850458) (lf 92919001325703)) (node (lf 1342130966965354530) (lf 9371657643955939688476) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 98531217821735768226848834) (lf 8265105225299742343240) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1126030764565946594) (lf 738665111585325064) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957885309074) (lf 3309935) (lf 8707755012281399296048) (lf 7822230220957885309074)) (node (lf 4362477609) (lf 9371846796239801221150) (lf 4362477609) (lf 4362477609)) (node (lf 5839167571) (lf 9298276032309361573990) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 666609719254876172) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 51131384569877) (lf 837756401438113822) (lf 8707863122861712195676) (lf 51131384569877)) (node (lf 4362543145) (lf 7084333445201925619756) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 5905997838) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 1062930883167813646) (lf 17114816731) (lf 17114816731))) (node (node (lf 29139809902597) (lf 1080973871060746312) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115557073053) (lf 8486403089496225153070) (lf 106115557073053) (lf 106115557073053)) (node (lf 1585337444088905816) (lf 130853897093208) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3260675) (lf 8781343814799604269076) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 8707709960891962720276) (lf 1138821)) (node (lf 8412526040113757855906) (lf 1117018061242564708) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341883) (lf 9298122882434240004148) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 6936606350433440595976) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3293511) (lf 1071941382300352538) (lf 94567463469188)) (node (lf 59927477723149) (lf 8264925057125391384604) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 9298276015816687157320) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 846751505326768136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3359103) (lf 8191246184813662093372) (lf 1253401)) (node (lf 483379) (lf 8855220874082240544808) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 98415418212360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056518695862450) (lf 6936768482219049484300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103914386137229) (lf 810742500255236140) (lf 103914386137229) (lf 103914386137229)) (node (lf 105016045559963) (lf 8265042159511796252716) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218709) (lf 806241101328810020) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703836) (lf 1071946878649925646) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 990873290472652820) (lf 9463472261)) (node (lf 15503581351) (lf 7379454317788934766616) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567481) (lf 9298194943326812946490) (lf 70922862567481) (lf 70922862567481)) (node (lf 8121016393) (lf 999873890375286792) (lf 8121016393) (lf 8121016393))) (node (node (lf 10134659219) (lf 3277149) (lf 891802892078989348) (lf 10134659219)) (node (lf 1062952877763625100) (lf 9150539909450900865052) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794187) (lf 8855446079352376918102) (lf 1794187) (lf 1794187)) (node (lf 110621361574202983892762670) (lf 8707863076682223829000) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12416393365) (lf 783709907374686232) (lf 8781713131959281877052) (lf 12416393365)) (node (lf 134702322458773) (lf 7896107275837910876200) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 1112473779751305228) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547861) (lf 8117459182130410602508) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459926) (lf 963865987097739310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064438813) (lf 9298167914032467279916) (lf 33539064438813) (lf 33539064438813)) (node (lf 52232909938719) (lf 1062947930162167856) (lf 52232909938719) (lf 52232909938719)) (node (lf 1148553160883421374) (lf 103362683437070) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 792718202718519322) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 8855446045267516456984) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 13282196226605524254760) (lf 6493947543058389352456) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 83418980840616371656237060) (lf 3342697) (lf 1062939680603734052) (lf 83418980840616371656237060)) (node (lf 130854635831471) (lf 9298239962830412316700) (lf 130854635831471) (lf 130854635831471)) (node (lf 14966972615) (lf 9298240000213807661152) (lf 14966972615) (lf 14966972615)) (node (lf 8657969263) (lf 1071933684510212108) (lf 8657969263) (lf 8657969263))) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 1062958372301406278) (lf 8043618172539944263818)) (node (lf 1466519) (lf 9150593959243499175976) (lf 1466519) (lf 1466519)) (node (lf 103972048106303450790821912) (lf 1062947927746248716) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905708437688) (lf 999876091680899084) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1335331) (lf 1135009370007896122) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 9297969756748374245422) (lf 106115557187757) (lf 106115557187757)) (node (lf 8265145767599913156766) (lf 990900781685899334) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889525313) (lf 1062971565098647566) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 8781541976481743814682) (lf 110512261243017)) (node (lf 3288702989) (lf 7379454319987958022172) (lf 3288702989) (lf 3288702989)) (node (lf 127008023060679) (lf 9371909869724328706120) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 8781388844198808289288) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 3482023) (lf 999895880608448560) (lf 1237015)) (node (lf 97318524526761) (lf 9150593953745941037086) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698602707) (lf 9372081028500401651824) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 7305604284502109274124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10478164998020038557708) (lf 1026907585788018718) (lf 1062970466929311836) (lf 10478164998020038557708)) (node (lf 8120639529) (lf 8855220876281263800364) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 120958292295694) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 792718200033984526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139100905971885) (lf 8412679163596036030510) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843421) (lf 1112511168515915868) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8117459186528457113620) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1117019160754192486) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 9298276004821570879540) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846534) (lf 8190984947447971807240) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5301854223) (lf 3244363) (lf 8117360116132747804708) (lf 5301854223)) (node (lf 130304007577765) (lf 8855247889082935050268) (lf 130304007577765) (lf 130304007577765)) (node (lf 745549) (lf 9150548947436481200212) (lf 745549) (lf 745549)) (node (lf 1135037413930598572) (lf 8707754990291166740488) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48929945329673) (lf 3211649) (lf 990895278289256508) (lf 48929945329673)) (node (lf 1466515) (lf 6862999535715749363752) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 1112511162878771208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121131093) (lf 8191147079233580695564) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 954857688331354156) (lf 1302559) (lf 1302559)) (node (lf 1126004373065261234) (lf 9371846803936382615596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232520916) (lf 999897534573559844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9335178535360133824700) (lf 96762929217550) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 8781713109969049321492) (lf 10000375941)) (node (lf 26940786647049) (lf 8265042148516679974936) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705601592) (lf 8265042170506912530496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584129097) (lf 5682263782215928414216) (lf 7584129097) (lf 7584129097))) (node (node (lf 14161240211) (lf 3211615) (lf 8781541981979301953572) (lf 14161240211)) (node (lf 7449485359) (lf 8486511165991677591580) (lf 7449485359) (lf 7449485359)) (node (lf 6241755149) (lf 8855473100950141190230) (lf 6241755149) (lf 6241755149)) (node (lf 132507192058031) (lf 1062924287440945160) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 32437673631771) (lf 1008889888743620632) (lf 999907975236354118) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 8855337967672552390696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 846775145632071692) (lf 66526426882073) (lf 66526426882073)) (node (lf 1040503) (lf 891789700623810572) (lf 1040503) (lf 1040503))) (node (node (lf 12953313433) (lf 1080959577409585198) (lf 12953313433) (lf 12953313433)) (node (lf 35738221977629) (lf 9150611975841031946284) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664121374) (lf 891816092325429308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 1062958370958917646) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 8781442897289941483546) (lf 13356032135)) (node (lf 828759099802173576) (lf 9150666008041444212760) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15369674885) (lf 9150666030031676768320) (lf 15369674885) (lf 15369674885)) (node (lf 8255283307) (lf 8117261021547782684680) (lf 8255283307) (lf 8255283307))) (node (node (lf 99516339658901) (lf 3260781) (lf 8117414165925346115632) (lf 99516339658901)) (node (lf 3288719405) (lf 8264916051025648255006) (lf 3288719405) (lf 3288719405)) (node (lf 16174932169) (lf 9372081019704308629600) (lf 16174932169) (lf 16174932169)) (node (lf 7584194609) (lf 6493920523659648335884) (lf 7584194609) (lf 7584194609))) (node (node (lf 15944730714125) (lf 1026906486276390940) (lf 1071977664975962200) (lf 15944730714125)) (node (lf 1368215) (lf 8855464068462118993960) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 135799082319884) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 693635708220506126) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 1026926277485690944) (lf 319523) (lf 319523)) (node (lf 103916399665309) (lf 9297996778346138517550) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371950412022486253726) (lf 1112519963132674118) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926620958785) (lf 129750962896910) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 7379454317793297612932) (lf 3277117) (lf 1062934181703254042) (lf 7379454317793297612932)) (node (lf 7315234853) (lf 8486258964412544385052) (lf 7315234853) (lf 7315234853)) (node (lf 127008023044231) (lf 9298167929425630068808) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623630434348) (lf 792708307113869320) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 2080563207) (lf 3408249) (lf 8191345257408394657840) (lf 2080563207)) (node (lf 132503030849705) (lf 6420241649148895789096) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076883) (lf 630578722608611336) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007251) (lf 8707556834106585333772) (lf 2007251) (lf 2007251))) (node (node (lf 14832345243) (lf 1144001176099864606) (lf 1071978765695696990) (lf 14832345243)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057693) (lf 129754385448974) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 990876586591076366) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413499043) (lf 1135023663659057236) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697964) (lf 8855473078959908634670) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 1071978769118249054) (lf 15504007331) (lf 15504007331)) (node (lf 3211529) (lf 738671711339446292) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 8191147083631627206676) (lf 155655)) (node (lf 99517145063557) (lf 1026943869671735392) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 7084387492795500675124) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 129754385612908) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3473729) (lf 8781641055673546145818) (lf 1155085)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442438) (lf 9371972920119112007752) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507057873069) (lf 792708309798223880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429659287) (lf 3187075) (lf 8781650074967428808752) (lf 14429659287)) (node (lf 132504104607913) (lf 8855211866882985787432) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804051) (lf 1112473779482869768) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 7305649320498383061004) (lf 2023603) (lf 2023603))) (node (node (lf 121508719730843) (lf 1008898684836642856) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 8855274919476792344620) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726917660) (lf 806241100255068180) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105067180253) (lf 792723697592205326) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 729663413244969092) (lf 3277077) (lf 990873288056700948) (lf 729663413244969092)) (node (lf 11342766243) (lf 1144046255204073539) (lf 11342766243) (lf 11342766243)) (node (lf 12819325087) (lf 8486511182484352008250) (lf 12819325087) (lf 12819325087)) (node (lf 7584145509) (lf 693629111150690312) (lf 7584145509) (lf 7584145509))) (node (node (lf 3288457225) (lf 3424599) (lf 7305757420083579682852) (lf 3288457225)) (node (lf 130304812884133) (lf 7896107269240841109532) (lf 130304812884133) (lf 130304812884133)) (node (lf 876611) (lf 9298194957620464107604) (lf 876611) (lf 876611)) (node (lf 69826572574767) (lf 1062924286098604040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573028832560988180) (lf 109960491499587) (lf 8191345264005464424508) (lf 10330573028832560988180)) (node (lf 93091568025198314593337380) (lf 8855274917277769089064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 1112519958971924488) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980582645) (lf 846753701665669132) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 1080958477897957420) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222026805) (lf 8265105209906579554348) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 1112492473865175088) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 96765613572110) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1351813) (lf 3195173) (lf 7305649328194964455450) (lf 1351813)) (node (lf 97318121824421) (lf 7896161310237346398232) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575613) (lf 9371846814931498893376) (lf 12953575613) (lf 12953575613)) (node (lf 8121098313) (lf 666607517547266056) (lf 8121098313) (lf 8121098313))) (node (node (lf 46732801155093) (lf 3440993) (lf 90168544133156) (lf 46732801155093)) (node (lf 61027123585039) (lf 8855464061865049227292) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 8855464099248444571744) (lf 5302181903) (lf 5302181903)) (node (lf 8855513644349823500462) (lf 792710503452491788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404369013426501156891) (lf 1143997877564981272) (lf 8707854103567829532742) (lf 10404369013426501156891)) (node (lf 93696104730989123072213014) (lf 8265096200508301541416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426865689) (lf 98415686647820) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023639) (lf 76974404599820) (lf 2023639) (lf 2023639))) (node (node (lf 15101075613) (lf 1116991672963498036) (lf 15101075613) (lf 15101075613)) (node (lf 68723570810925) (lf 9150666019036560490540) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 1062952878165819452) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023743073) (lf 129749620555790) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4899151881) (lf 3178801) (lf 8707709964190497603610) (lf 4899151881)) (node (lf 1342104577880981538) (lf 8264852999531353325596) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 15302557828) (lf 9372081002112122585152) (lf 15302557828) (lf 15302557828)) (node (lf 16846266603) (lf 6493992579054663139336) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136283269) (lf 3244399) (lf 891809489148756016) (lf 117110136283269)) (node (lf 3288703017) (lf 8855220868584682405918) (lf 3288703017) (lf 3288703017)) (node (lf 16107815112) (lf 9298276031209849946212) (lf 16107815112) (lf 16107815112)) (node (lf 132507192107185) (lf 8191020978444014092300) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569883) (lf 1144000076588236828) (lf 1071986461069115480) (lf 51131384569883)) (node (lf 4362543157) (lf 9372026945722454507560) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 103366105989134) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 81369766199310) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139809902627) (lf 1144019867797536832) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 7896107279136445759534) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313305) (lf 135804584968280) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162371) (lf 693635712381304852) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 846758099712180244) (lf 548899)) (node (lf 125906229502117) (lf 1144037459983581280) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 9298023803242437673012) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 5682227753418909384712) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121271134789636) (lf 3211591) (lf 999883788262293530) (lf 9887797121271134789636)) (node (lf 59926672416781) (lf 9297933718055750565916) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 9371981927318366765128) (lf 4899528713) (lf 4899528713)) (node (lf 139104396091621) (lf 8191201120230085984264) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429708439) (lf 3416479) (lf 1071953476928258096) (lf 14429708439)) (node (lf 1080969475564880040) (lf 7084333443002902364200) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14832803989) (lf 846775145363636232) (lf 14832803989) (lf 14832803989)) (node (lf 1859795) (lf 8707601870102859120652) (lf 1859795) (lf 1859795))) (node (node (lf 12684861581) (lf 1116985075893731368) (lf 12684861581) (lf 12684861581)) (node (lf 4094124059) (lf 9298023798844391161900) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218715) (lf 135800021516314) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 990882084149297166) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 81372451110932) (lf 1409392645)) (node (lf 11745419427) (lf 1144050653250650179) (lf 11745419427) (lf 11745419427)) (node (lf 17114325151) (lf 9150611983537613340730) (lf 17114325151) (lf 17114325151)) (node (lf 8121098343) (lf 891787497707782152) (lf 8121098343) (lf 8121098343))) (node (node (lf 149536802701320) (lf 3178845) (lf 8707709969688055742500) (lf 149536802701320)) (node (lf 1062952877965025444) (lf 8265096193911231774748) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925327) (lf 9372062998708729348180) (lf 1925327) (lf 1925327)) (node (lf 110620845065368920025317422) (lf 8707854069482969071624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84122774184073) (lf 711652313336627224) (lf 8707863105269526151228) (lf 84122774184073)) (node (lf 103915996881045) (lf 8855301938875533361192) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 76973800013836) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980549861) (lf 8781496932788888633356) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966579355) (lf 810743599766863918) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504365) (lf 8486511174787770613804) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 990890336124108848) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555360443678942) (lf 999902477677985806) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 738675009874329626) (lf 1543626759)) (node (lf 97318121808009) (lf 8265105198911463276568) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559217) (lf 8855446067257749012544) (lf 12953559217) (lf 12953559217)) (node (lf 13282196226605658701896) (lf 8781316786604770230280) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 83418980840616371656237074) (lf 3211625) (lf 8707863092075386617892) (lf 83418980840616371656237074)) (node (lf 104465417232550) (lf 9150620974244193681436) (lf 104465417232550) (lf 104465417232550)) (node (lf 1695943) (lf 9298194964217533874272) (lf 1695943) (lf 1695943)) (node (lf 7584211053) (lf 990868890009583628) (lf 7584211053) (lf 7584211053))) (node (node (lf 120407060603027) (lf 783712106397941788) (lf 8781650087062056714310) (lf 120407060603027)) (node (lf 1515671) (lf 8265105207707556298792) (lf 1515671) (lf 1515671)) (node (lf 66526426767385) (lf 1112510063635562508) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 990868892426141708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 123158188507292) (lf 1026922978950807610) (lf 123158188507292) (lf 123158188507292)) (node (lf 95509714830349899919622172) (lf 9372080991117006307372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699612319) (lf 135802303545404) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590881) (lf 1062970465587003406) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110511187370119) (lf 3506485) (lf 8117459189826991996954) (lf 110511187370119)) (node (lf 1417261) (lf 6346436651858344083484) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 8486466154184659615816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 8117306057544056471560) (lf 1941613) (lf 1941613))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 8781541988576371720240) (lf 7822230218758660702340)) (node (lf 7583703081) (lf 8486466131094915432478) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 9372081023002843512934) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 6051225687487578062860) (lf 1007733) (lf 1007733))) (node (node (lf 51131384569869) (lf 864777999202385950) (lf 8781650099156684619868) (lf 51131384569869)) (node (lf 4362543129) (lf 7379481350381815316524) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 12013207566) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 1071938082556772366) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894341157) (lf 1117002668079775816) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 9150485876150976970798) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101321437) (lf 135805658841176) (lf 15101321437) (lf 15101321437)) (node (lf 3293443) (lf 693635715065659412) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 8781496937186935144468) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1135032459752079460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 9150593965840568942644) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 7305541231908302716936) (lf 7449927751) (lf 7449927751))) (node (node (lf 94568470126730) (lf 3342663) (lf 6936768495413189017636) (lf 94568470126730)) (node (lf 90673421238059478307602444) (lf 8412499009715336232988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 9372062992111659581512) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 891787498916200456) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13745439023113) (lf 3383707) (lf 8707755018878469062716) (lf 13745439023113)) (node (lf 1482931) (lf 9150368779262130241576) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 135798813556744) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7305703363693911605260) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 837764098019508268) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001528627387) (lf 8412616112101741101100) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709890928797) (lf 846775147242684452) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054703804) (lf 90168543707150) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10000343173) (lf 3277083) (lf 8707863083279293595668) (lf 10000343173)) (node (lf 15503515783) (lf 8855193843688383250456) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 9150666026733141884986) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121016361) (lf 1062924286097997832) (lf 8121016361) (lf 8121016361))) (node (node (lf 10403094675) (lf 3293533) (lf 8117459195324550135844) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 8265105201110486532124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925259) (lf 9150593984532266614870) (lf 1925259) (lf 1925259)) (node (lf 132507192090855) (lf 8781650052977196253192) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094446217) (lf 837753102903230488) (lf 1062952874743267388) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 8265042157312772997160) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 806234502648332300) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 8191246158425383026700) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671595673) (lf 1008901983371526190) (lf 10671595673) (lf 10671595673)) (node (lf 68723570860077) (lf 9371954890327439704108) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 1071955129416925232) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 108857557303310) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 8117360110635189665818) (lf 11208302727)) (node (lf 828759099802173604) (lf 9150593950447406153752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15369674953) (lf 9150620994035402981440) (lf 15369674953) (lf 15369674953)) (node (lf 1925227) (lf 6936669400828223897608) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 3178861) (lf 1071946879858491428) (lf 99516071190675)) (node (lf 1071961176731410598) (lf 9298275991627431346204) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714439) (lf 9372026976508780085344) (lf 16040714439) (lf 16040714439)) (node (lf 7584210993) (lf 76974403993612) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043618171440365453450) (lf 954848892238331932) (lf 1071965571556163654) (lf 8043618171440365453450)) (node (lf 1564839) (lf 9298167911833444024360) (lf 1564839) (lf 1564839)) (node (lf 103972048137830297584074776) (lf 1071955127001006092) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905708437688) (lf 8781713105571002810380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2617548835) (lf 1144016569262653498) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 7084387489496965791790) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161194654) (lf 1112510067527876678) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889394241) (lf 1071978764487606286) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 756688309476966532) (lf 3359035) (lf 891797397205205018) (lf 756688309476966532)) (node (lf 7315267629) (lf 7822176177757792567324) (lf 7315267629) (lf 7315267629)) (node (lf 118210990497927) (lf 8486511190180933402696) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630988) (lf 738665114269679624) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 2080579607) (lf 3391859) (lf 1062946276331159600) (lf 2080579607)) (node (lf 106114751783085) (lf 8855464062964560855070) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 9372081032898448162936) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 693631314334793740) (lf 2023669) (lf 2023669))) (node (node (lf 10537361557) (lf 1080950781316562974) (lf 1071977666184069212) (lf 10537361557)) (node (lf 8120639513) (lf 9150368781461153497132) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 135804450734094) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 846761396367736846) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608580) (lf 1008922874092453972) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971869) (lf 9150593962542034059310) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 1071977669606621276) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 738671708655091732) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 8191246162823429537812) (lf 1335431)) (node (lf 1368103) (lf 1117024658312331376) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 8265006138411358617658) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720846502) (lf 8707493781512778776584) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5301985295) (lf 3260747) (lf 8191147092427720228900) (lf 5301985295)) (node (lf 103915728511117) (lf 8264979100320919928860) (lf 103915728511117) (lf 103915728511117)) (node (lf 876621) (lf 9150593983432754987092) (lf 876621) (lf 876621)) (node (lf 1135039063399366828) (lf 8781541966586139164680) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 48932092846101) (lf 3277185) (lf 999902477678215228) (lf 48932092846101)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1062924286098300936) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 8707655913298387664908) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 963864887586111532) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150620029082) (lf 8265096202707324796972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1062947929356861476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1139544861982818492) (lf 990888681219162126) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 1062930884510711828) (lf 11074117765)) (node (lf 3288670245) (lf 8486403077401597247512) (lf 3288670245) (lf 3288670245)) (node (lf 11806492703664705601584) (lf 8486403099391829803072) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7584129065) (lf 6051198663690790535176) (lf 7584129065) (lf 7584129065))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 891802894763343908) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 9150593952646429409308) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315496973) (lf 9298194958719975735382) (lf 7315496973) (lf 7315496973)) (node (lf 140203907735759) (lf 1071931486695702536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 32437673615379) (lf 1026904287253135384) (lf 1062958370959065158) (lf 32437673615379)) (node (lf 9002857884217955877012) (lf 9150485872852442087464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1112492471449255948) (lf 66526963769429) (lf 66526963769429)) (node (lf 974935) (lf 990868890010189836) (lf 974935) (lf 974935))) (node (node (lf 15100797081) (lf 1116988374428614702) (lf 15100797081) (lf 15100797081)) (node (lf 68723839311925) (lf 8855473077860397006892) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424395685918) (lf 103366106218556) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841345) (lf 1071965570347876366) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 891803995751907463) (lf 3309867) (lf 792718205402873882) (lf 891803995751907463)) (node (lf 828759099802157192) (lf 9298239960631389061144) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15302557896) (lf 9298239982621621616704) (lf 15302557896) (lf 15302557896)) (node (lf 893035) (lf 8191047997842755108872) (lf 893035) (lf 893035))) (node (node (lf 117108525703317) (lf 3309933) (lf 8191201142220318539824) (lf 117108525703317)) (node (lf 35737416622121) (lf 9150359766565317345310) (lf 35737416622121) (lf 35737416622121)) (node (lf 16175079631) (lf 8855473108646722584676) (lf 16175079631) (lf 16175079631)) (node (lf 70926084186161) (lf 6936642381429482881036) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 33537051025429) (lf 1035913685531148316) (lf 120954869743704) (lf 33537051025429)) (node (lf 2023591) (lf 9150611973642008690728) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 98416625664014) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 738671705165299726) (lf 8389615675) (lf 8389615675))) (node (node (lf 11208532131) (lf 1035933476740448320) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 8486367060699206123566) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 108863664685126) (lf 1843297) (lf 1843297)) (node (lf 70926084087873) (lf 130850474541070) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 900812294652502150) (lf 3350935) (lf 1071941381092212762) (lf 900812294652502150)) (node (lf 4094009357) (lf 8855193845887406506012) (lf 4094009357) (lf 4094009357)) (node (lf 1035945575865450695) (lf 9371954905720602493000) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 110016824868412175078228012) (lf 8117360100739585015816) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5838725143) (lf 3424633) (lf 8707854091473201627184) (lf 5838725143)) (node (lf 132504104607919) (lf 7822194198753371848744) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369429) (lf 1112466082901360648) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 8781343810401557757964) (lf 2007219) (lf 2007219))) (node (node (lf 103914386186389) (lf 774711504212951080) (lf 1071986462277091436) (lf 103914386186389)) (node (lf 16711622837) (lf 7084360466799689891884) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 130853897093134) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 999883785980035086) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692565667) (lf 1008923973604081750) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401697948) (lf 9150620984139798331438) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1053968771944571042) (lf 1112519964743286878) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3227913) (lf 6936768486617095995412) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c791808520be25ac95981bb0bea244c4a752b99f4e021482f80831e4612c40d1910901463a1c2f992b0a56f1e4c2d052b5828a20c440352b39f4e020c79184b101463a1c958c49909c94abe2778524a55b1534499491382ca440a444c8891116244a436c90110d94aae063832890ef245c43b52a98812102c4d852a784520b3c1a58256a54b10ac167529da53a26b24a3c9430f8a251a951c08525430f7c903529f8e6603c294ec9990f8a26a294dc22d0c414a661048698a52f107c94a49bb8d4e1a944dd482b818620ac194529584520bec16747538e821d4a949c74123654a4625884e4a51f1cbc3478794a51b08a4167528b84520b62944c741071246ca504c70b0f31278621686c6905f20bc5048a1f0fba2782417c82f25121f644ed52898fb61f74504524d8e5e4932928c08324a149661c08423060e114a8ecd25923b14a1e25a83170e660df419d879901ba038c2cf52858e660cf2932c4090871496692c9264a50705b477c528192b61f3c4b2527f8fa22702937c7cd134d27c6214926e86530c4c194499193e2264293ec7430ec61eba93dc9530fb6258293cc085010649e470d81611c1d49e60b5815d1cb949de18b83eb06f21ccc19d527592de1f6c4bb52738d1e1e6a511ca230fa21f344f04a2394461f6c4f2527185f2495a937c08506321dbc1d1526d92ca1f344b0526b937a1f344e0526981060c14159808300460054182869104320ab2933c6930f3549964f387dd141d498e44288ff920223fa930d261141e1ee450652618f9e1f0c518525f85fe495a92ac9d50f9a27424e1c72f0f3107a64ad898704de008c01080150426270c07481e924a9497610c82b4a4b71fd4481433f862e0cfa92cc7c30f8a276a92bc6c105a5490604283192481495604280831fe641140ae8f04a4a70c5c1bc833aa4a31a4c159524f8d261e5a926c68f0f2d492e1f583f513321f744d05249a49228343e889daa4931f3c3ee89e4a48f26843e789aaa4531ba42745227885e489a4e3c963138e021492383c9076248a2923c963138e02140418021002a250c07480c31dbe49167f1816520211fde3fb8888a48724044165241883a0e6a913c085021e489a91fc065025148f63a0872d06fe1d4a415c82b024d48ee25a81930b3d20ae435882aa47317dc31051a3868e468c21c5237910621ae487886a90e31dbc3d947f98ff221c41a348559202215291ac2350d7a188a919c82d12022212479c8f511e527c603489f0a4631cdc19e522f810a389472581a31c7948b63a1842d0f661ed438682cb06c548ae3b1879505421e62417c9e30fbe282a3fac7f5105d48a6514920713a5489e2e881b4a44b1da43ca4339862e0ce219ec3170679488e0418023002a086410b83f50565488671582c31d09487e0b28e54a437020c90d827b04fa3c7a90eca29145a1efc4f1521b810642841418f02a4331f5c5145217931e01a44f75215897e0a0c32f867c914b245c45252138ec61ec216ac2d5242609f470f521384f60b560418e11050639ca169c2d306ae0b52908c18d03a5483e1c3920d820e04ea905c1df0471209e4758826a41315a40a9479f835a06ac0ab8319073a1c041b14337862e0cda3cdc79f0df21e6a903c3190ed20e82902c747020e13bc29152038e821ca48e652018e5e1e748ffc7090c2547f618c839a8eaf1d043ab51fb8e621e724c2c987131e14fc4c251f9881611041a391a3a34622028e5c741239547de3a282310bfa187a599c6f90e161452598cb33165a1f0c598475787121cac3ab51f598aa335c3ed8cdaa3e70d2c1ab825aa3e3317467887bf19e547be0c6850f0b3d47b60c88041012547ae1c3825ca3d300fc8e248d38312234a8f3c0df11a7020c01e80928fe31fc4469409581060aa401f8094a3cb0d5c2294197807a065c04951e3870a1d628f0c04108c5477e3a091daa3bb020c0208094a3b70e243ac51d9945a282c3e589e2a39f473c1ac87b4a3af19548eac8d91212233a8e9c29b012947461c3831d0202462a8e7c7430a461c2c3d7425f845a188a12cc259069a097a8e6c3890ead293608181010baa12d40134a4994922934529852b14ad472e1c58756969f2d145a88b550a562d2a5a2cb45169e14bc5a34b458a6a14fc5a24a49948e293c2978a48948f14d429f8a46a39308d42fb861ea38f1ca43a851c58106025242bc90710ad470e0518eaaa383203445ac8eb1169217e3f8885ea37f04cc07451bd8dd613a2426c8c1109946ee26982d8a3731b94331869890b3242442c4815902a21628dbc56f097146d633082bd04d146ce3938754a3630e1c12b48f7921e23da446c907111946be42391ad92121ff28d5c01f003201ea8d4c6d30cf5469e32f867aa34b1dfc58551a3922e21c28d0c24f00f5467e42b8907100d4676372919b89a6139a8c6c42f0ec64632409c907102546663078698a32f04c41b14831920e20c28cac833102b242440a519391be230440751919016212647d8848a31f12bc27248c986860d1421e451d91962322276c4ed0a3946363a185cd0f65462e3a2822d06c5082e0fd820b004d46261c381070a4a460409d84d500b201d424146278c4e33a431f8b628c4f189c3168b64a30f189c3158c90a30b08b430f518386ce0c4c0f783bb064d33168c18cc50c5e331a8c1c63b0c52332a8c0c1070a45) (ReplayFast.packedGroup 6 0x27961f187690f2d276605b802692d70c5c06e837d06751ef6042839b86320e6a3acc193031614521b0c0150042056c3ac896b06c20cb409a80e88eab068c78e436186c21ef40f489130eaa25ec09e882d13e2272c4c8c9d50fa2274a416d21d105a27943dc89e68eab25ac3ac815b002a00843a0875506661cac078436192d61d640ad81e92432487c199836106b626445118912932307a43ac815b06c2109c200896b0106486490f832f05621a44217835b0666005448991db128f1384231482d8f8a1f4451843618eb225ac0f4815b0106486490f8333065e03041d28085003612c40da80f506ba0d84087812d059e492420082b11226288c3a98a2d09c21b9424082570f6a188c4ec92a9128e0dbc21c8885120220b409189910fa2485a511c75513c7288c4f18a290faa287a92ac50b0e2949260f4815b0eb225ac0419219243e02141ed89f1004200540da812d01d60d74199832f096e006c4898753253a486c045869d1e32115c03c82571c261d2c90b5221858247e290fc085002a00841ff80e9084e04b40da521992d61d640ad81e9010a06cc90c86ff0df20ccc1d183fea4331d4c0f489130be628b695c92492432282a4b5c7bd02b612d4041896b1dba05844a28f1a938f0d3c1a581b492f725bc4bd87d112f125ae3de815b096a05940ae894520091ef60ad84b5010a020c77887bd20b225ac7f0816b20ae25de2f885a092d7056c04287bd20b2020c7788f7503d2028c72a81330be6074a3dec083010a3bc47ba875902b607a400a801b0042169c3de905702d63f840518e550266072c0748077065a0cbc12b835d06ae06d2451c8a309551ef625a89448eb3056c25a87bd128a1d623dec4b502b6020c3de89458bea16821cdc42707351ef63de816702ca3c523decf1b02c643723acc08501064b62226c997027a25a21ebc38f02c625420f4c913096a12c41eb8945089a13a40f481c3037a16846d3896b12ee25e450587590f7a026c5169257137d25de04287cf24c225cc4f89257139a26dc09e809b1ee91ffe47d87fe83d312c422684e907ae244c0428da703d206e44bb8a0b12f21ef451689f124ae274c4df809b1eea0e3c1308f9907da26a24bbc7cf24c225cc92b89b701361d2c7ce41e992260f5c22684b109d2369c4a284b50b420734210896b12ee49042298379070249a44e392d5248e1f3c0f451e380ca48824bbc08512ee415c82a857d0e96282a4bbc015004205940ae90f3200a1d2c07483e7011626a24b5d28112c51d660428f751f3e3e740b285e712b511364a283d7122602140e385f5039207044b589771aca3dd47cf877d02ca3e649368963089a1d624bbc3d7128a071c2fa81c9038225ac4898085002a006c0518da7243e1f34512926d12ee27c4211809b24aa478c935521f810a005400d839312c625e44f884230136274c4df91e3827a4a5403b8e549b4f1d048f1496b802a006c270807912d636367cf89c9814639fa4b5c015003601e448980850ef225ac7ba8e2b02ca24b4033895492d702144b592d30146487a4b5c2d30dca028c741494587ae244c25b8085010600540108ef11d8e25140e385f30bea07240e08f1d1e36068c3be877912923c5478f81611dba03a41e983e712da25a434d82610dca0b4c4b5494581063b1c0428ef107ae244c25884e9128a06e44e48f1b0326490478a877b071e3c7c4b686e501360b4c4d849c981063b1c3bc8f1f0dca0b4c79082c31b1a26da4a2c0831d8e12d42d08f1b0ef23c7c37282d31e420b0c4db857d129d0f5e48984b5010612c41eb8945141a13a44e481b90b423c6c6c6c5e71e3127260418ec7010a3bc425a84b112f6068c04d8f1d1382497c2ec494581063b1c0428ef10be6070478e81a312f50f5e6d38085002a00841eb81c7039207044b2894512f6022c4d583d507ce27544e480e9027a030c7f043d79b4e12c42748d8d25b64b741eb83ed13aa26ac14182611f46270437282d2a5bb12d44b285a102ca3e7a96dc44d1b1a244c96d92c114514b6e50684b524c2495c4e0809b12f606e40de89650b4225140b2854d21e5369e48992dd1b4e4b6c86d52dda48227541c78d8d922602146c6905525b7478c3a58a28a5b34144778816f20ad4b5e96a8951076e253296ac3b90796265a969c9490136253a968c2cf046a1b12967c01500360e0c1c08076a59b25ac4b4826112d9277e48488d893b3278c4ec863513bd4b2e93a8978a3670e2c8d952c9892e120a963c4b109d129360118015003612c40838a4ca58b0e2c9604a258f721f345124393945a1eec50f4315862a04f41c952c3862a0e4a960c7410eb14afe204840f12da27c44be4915922e245295cd24913c547363a091cca5671cac3a8528d8ac2068c0a251db8eaa4762497c0b30289244e95c8fa7010a417c0418f231b76005400d80a31d0e244c95985f521f6440c0b2892f037e10ac9468076925f17cc00a801b12920714497807700f2476c114849712f20b3c29e83590a4e25c295ec4b125614aee44688d69227020c7918fa701463a1c25892b11f4e4ae448982c3221e020c79180a31d0e021482f8dbb096e005400d84b10bea43ec8818165257625240e2807700f2476c270849712f21b1c4bb863b045a48e44ba52bb896e005400d84b1037e06ec03b8079125a476c27089630d9214f491389589227)) (q (ReplayFast.packedGroup 6 0x239c42c8891236a485e004847091f3094c03b47ad8dce135c33180590076125499e846100f6120409c8131240a485c3d682cd0d91092e02c803b092a4cf4518846100f604cc302824b0c3e23e29cbc37b0e720cea9cac2a323b94e4e023860f08cd4e462fb861ea71f12bc34c538d89de148a9c5c66327131b9c34c5387906e12aa8cbc139232d4db62ae936c91f323e424253858b7622fc44941eb8ca607ac32753838e621e629c0c88d0ff54dfe01f829b01214df627980bea6f702cc0b08144a6f30d8c9bbc109021a009a40ac0a1102a09a201ec03d01214dd625d87790dbe1a029b9c01d00f14dc60ec8268a6df180c328536d8bc2160a9b5c4d9236d4da623093678e6a184a9b2c4fb08cd4d8e02c8026a6c312ec3bc86df0cf94d7e32f81d926bb1fcc4515359a6b209a29add32f00ed4d6643088a2a6af0104049535584de47729a9c177121d4d461618268a67b016499e534f8abe051a9a6c8af2697197c3f6534582d600bc047490782ee241a999c6090c221c52977c5f70c254bae0988252a56b00ec959c05926894a06418855f2502051294dc8310abe0524940c00d0fd9474e2af91cf816605228c4c61708e1461e2388ac18d5e291e4768894924300e44904a25849e0c42490c24f00ed247e3bc89178bce2b02487c0b702a524362249332921301142878466920f02dc07549018aca159c304871491f7197c15d826a84a7092c12983628f3f02143cf47418e824aca47cc4ef231123d601792b491d713649774393944a0e4a471c743239d234604191d29197153452344ed8e7e13b23a7c73b0e9d1e9e39e87a68f531cf43d447a58e7a1e92239c45508e511b622a846c88e31154238488b8c52461a193c313064d11be22a846e90ff0c64975481f9116207a37ac9010de90d1e4808346844b21fc11247f390fe1fca430c87f10c1213e43f884e907721fc41d482990fe20a240cc87f103121d648488748fd324243f448479212211a41fc8cb107d218e47a8862903b23d440e48c1921e243241ec90f1079219648b88649083245c42048bb91822482456c8eb123d22ae47588ac8fd723ec3f548a191f6234244fc8fb1155224647d88908fdb241c3f647e7920e1f9a44ec90711c5226e48388ba8deb23e437a44ab913e12aa44cc89d095521d644d84aa90a3228425547ed913212aa1a3c875068d0896428822480231fb400847e98fd200423f9c7f300211fbe3f780108fd71fac00847e78fce00428d9c741236548e63a2929a93cf13dc4f352138e86484a91ac745246948263a29238a393021490451c78e82471a8c1c7452391097e3a2825e82ab02140aa4151810a05420abc08502ad056604281588f5f1d0c3d743a386320e8a1d0c31907411ede3a187b68f631d0c3d84153810a054a04bc083012d024604180908ea31d043a847b58e861ed205fc31d017d0cee18b833a8c431d1431046258e8a189230ec7450c391c963929182a30b1d148c2461f8e8a187a311c7450c45078e18d81e28127020c04951818e8e4602290c7470a4114a63a385288a471d1c29145278e8e149a383c70725014afe20692bea69323a445fc8eb117d4ad60ae80b3256a023a9a3c0590072093c9a2c49500f54d0e3a58654a683011c286861108cd4cfe3d18cf2a643159c990533d892a01e299dc519095611bc44d8909111d4ce6256859e91db230447653378cbe0a0c51453358f461ac2999c451265f0154997533188920b34187532f80ae0d8a964c08325914cb63bb87e0a657196435853298c2e193a993c083032200d4049480590fe2012040c74b18f501fe03f801301014b76397879691ef1dfc2c34873868e1bd447b8872843b128496e4215843a006410a53258e5e1e72991c4f10ae94c862b28714a63f217c41c4833921220ca404c90910114c761028258a637011c2315319a632059c0b68f5ca6333da40af8f7ca62f02a471d5315a62a3d240b38efaa62b058c0b79082a6271db43d94b6b8efe19f25b4cb6916ae1f0c5b553118e963d021cfc319084e0e7a987c319073d4c363bd877f1fa50e7618c839ca61710dc1e745258e8e1492984c4ef0e29210e4658842832f020c0cb53078ffa208e4848822a6034c042ce53058a1a141c97b5303808a119a980c50d25ff141c97c52fd8ba61d1c0878524a5f700bc0158e16904b23ec41248a79202229a4bbc56312ed4be697b84b8a55f1d1c95752f78cd619a438a52dda5ba0e3c42e8837028d4bd62f38580a5e712648d652f1831a167a8d6c5f509c923668d688d8a3db020c8f652ef8f5a1762976c0390272094404052eb8ed20e72974cb2b074e2c82973c49900f54b962f18586a5c7143c07552dd89464b72970c13300f14b7e24c91da90fb23ac43e481190fe2042458c90911614b761c7826aa5b7158c2ec52d98e621e5a96ac085016e4822964c19101254ae63a387430bb94a563a387430ba54a061a987110c3d49b60c981d2a4d70c7c10c483791d620da930c0592591497e14c8308a493237c45b521f863a0c6c013521da32619f290cc7770cf9485e8c583630906121411384b109aa009c27b8522a3b701142878460946300ec2314a29897e00bc04791930cf5237e46088de8bb7011c23245d78bb612b42eb4a23895e12cc2ea46bf8d7e1ae425c49e78216148a438c743085221c23d9c7430f65) (q (ReplayFast.packedGroup 6 0xd0e225824d062104ae07f84ec824b04ac1a18124a7b70dac3a7405b80b64f6a294c4cf09a214a2a80c7a30d5953fe1c78b82a9fb010423354fb820e1492a7cc02504314f769ee8076a9ef00ec23354f5898e52aaa79c5470e3a1d3aa78c5950e621e52a77c5cd29db10bc3da54eb8a462922a74d33329cf011c23354dd85023b4a59dd4dd167e18bc59d54c9850640525c0cd331aa2068c6964b7fa9923c5a5becb7d171e2e041d38b8a96fb2df45c183b316fd2df61d683bf16f9290e08181b48d03038c5214101820a040401346798cf2127c34054e5831a143c02280f083ef08fc19181f6a143012c0298e1694a73b0c0598ec0949f042c0134a438e720cf251ec2950526425a379c6f321c20a4485046f385160a1c8574419922a1cf420c94870de61fe251dca4f1476294c51e85351485294e29e853718f528ee5278c6d147615346394a4fa9ca539c527854914a5539e2a7854b196d539629985390a76295a8fcc2df044247e2a71c3490ea5538602984c70141532e8b081a31f8d2ce6a658b389e0b0a3c144828d1e09537e31b8acca9bb19243198c8aa9b718c4323864b16c553663a287430d89535e029804b1cf5535602d8482a9a7010c07454d1816a03a2a67cdab091636a2a66c4b506aa327602f921e949329244658c9b993614dc2988c9e993732742a08cb69197151c465853d1935532ea6594cd0c9618f45af54cda9962d943228ce2a997191c326864116b92ce659c94cb1906190c64854cb8c7e19246424b39967a2cfc31d8b38a9933c7428c8f18828b05942af8144a98f47042c154c580b21202a61c05308e10436086810300f153063b4946aa81f00d4a0754bfa6aa19f2a5ec283243952ee3d185bca9730664a5bc29f012d52d600b8092a967126427354b1870e096a90ec4bf243a023aa57c44f061947260be91c8a95b1464a55c05308dd52a62b781af0ba9529e997807aa6f7157c9bd54a589324672a51c50326d9087624b84e4813f027c04e821ca94320ec45c549f900e023aa4ec49900fd04d609a845103a54ef624c807891f304cc01b8449089e11449de932f016a23e2a4dc34d0275526619680e8a92f197c136549580f201ec0818252a9271574a2454918f6a1ebc1a586f90ea5523e35e82350c3d52362b78154a917009c90f822f06c552263b287670971521e20c87a4a90b004c00f821aa9070af41355481a4061d5c232547f8bea13a2a3ec75d0f491c86390836f077e4aaaa3dc42d0d82484a92dc71d0a8e049c92d874ea8f31efc207843ca8ef103421e54758d7e1ec2a39c3f712d551c629f874ea8df1ccc4b5546d81ee151c0638126a8d705341cf5469a8d22cfc59d8629167151a6a3486430c6e3202a34cc8b0c5a3212a33c40d28cb1f441b8874f24c610f2a31c6630d3551863b187b2a5cb1574972545f8ac6517626c84b8a87b1154a1e545b8c2e516632887f11129515e137808ea8ab1ddc2ce54538cae1ddc34d54518b3e16942ad87770fda235c33e4a23895e288c2e9842f0f615046a08890e90ff109c43f544f89661a62a26c17d0ad2167a9e9c4b30b3d49562899254832306449e9544b82ca157c2c154498956511e45a8580a88b05dc0d7890ea77f1a7c34c8765277d4ee62b793b8a80709ec0ec808f0fd6202a935d36d0aba500a068d26b01a1510e33386650a1a51062838714a87f0474066484f909e2382a1ed1890cb2507aa1dc1d903e550e64ef867aa86f157c43a54358bf617dc0138485090613544f354338cc61b22a0ec737283950c69c38148a85f1da498754138cbe228c41d8861282550b61268212a75313149d45413a8260512a15c56d0ad65012a14c65f04ee509e33d942591be2142a11c22f03c550862b684b8a83f224444c541d841e0ce2a0dc65f10e9506632f827704d1505e15d94158cbe09a2a09c00b04d11dbe2d0859f0e621d9438a44298ede10a43d85411884e055aa07c2a323895036367867aa81722ac449540985862052a03c5730ae25012414c82911455016302860b0e29500e45a84aaa803277c8d44185830a4d5a9ffc8911069004641b8010a7fb010446853fb821e149a8d4c65923514fe63978612a7ef13243f653f586fa0cea9f9c82911714fc627b8524a7df060405b8156a7db12e40ab877107394fae2b1859ca7d31d943cb53e78402009a9f2c56102894f8e3308268a7c3011c2b985712666119a8c4c4c523114f7e214876f073904de09b932ea7bb007c10c53db80ba0d8a288c78d0a22168a9b5c663010a4daa9d1d3a30e294e263079388a7b3183c48453d78bc616029eac03501254f4e1518096a7a3209441a53cf834623d29e6c51908d94f2e30b8c6ea79300ec03c53c78702095a3d6c0e90e7203aa125c7ad04954f1628c936d276611b29e1c37b067111b6262861708d94f0633393bf8cca1c5299fc74b267d4ef607480eb0e720ce29ddc737067d4ee60d78152a76f02cc0ae928ca76b084c10b860d06754ece44888b2a763146423753af911e21649d6c27b26a319840ec9350a7574c8438a866709714ea63308874a74f21d445e53a58e961f829d1c0b909f103ce307931a81db03cc00b80eca74309bc34c46898c0a182c22b93210b461a2425c539f8ae21c529cec42510fd4d960229364925f057449753898cc60a749c4539b80764cf29ccc6af11ca) (ReplayFast.packedGroup 6 0x80c15682b506720c0c39b87330d2d28362f981d093fb12dc94c83109253021449449db857648824bcc73901ca494a414c085105224a67bd8089002a006c05193bd1cb520a64148089002a006c0b293bd2ad120a6414850f125125be1e99240925320a439c815b011212d4042892924ee494c2d083e7089e0f4c0e0836104ea265c4b480a5027a3dea494c15b0bea074a414c15b07190cce4fe8a0d0afe27da044c083010a0ccc77b8f7b011204cc41443338666022406e80e3010612c44b78133071a06fc4948f3e92df25bc04480dd01c60594099838d2ad125be199808901ba06fcac2433381120214041813306663dec77b88298146396a199c08901c603741c68133010612c44148f3f066624a6272956f09d10cce04480831052038c06e838d1e7e24a40b38f2706663b341be85f303923d1c3a98f41034625bc4bd897925460fd43e29275259a51ec4be4929810620a4766808901ba56144a485f32af920a604480e301ba0e3409995690282157c25e81652b0a25242ef85f3105225344918e311f3a3f2c014808f101a22d42c3877d0ef23eac15094ca9247068c0518ea4905309ec13f8829065e3eac0d1911e90533e340d190c0871b12d42fa859e828302940548e30826325444a7809d884a47f2044c141010a02747f38f7b011248ec1be89db20f205acac285f303924b4c05280a32102254c82a8e5b026248b44b387c50f7e258c949896482830df42588103037e4ac409d409d811248ec04e8f6702ba56140df809d1ece48ec0ae8115063e00bc05980cb104a22cc413880d104220c4044958513b617cc0e48fc31f963f142af84bd23a64d1497281ab071a09bc3bb84011f550276044923b06fa045418f814106b204ec95e85f30bea06fc9258923129224a40d192d3013a0b34814915922c600bc059855f097a198441480ca82830df4258814102764d740df92b0a6bb0df40a0813b011248ec18b80150036276c92589492b0a24a40d192d30be6072491691651bce254c4b382530f9201ec2708960a49705740b2902693b712d42fa85a124ee073a494c08924762524ac281a3014a17cc87a4141826248ec0a0815d04cb028c7234141820604c4044923b129256140d180a30be63a92044c08d01120fa41fb81c50281098e052905482830214840923d14590236042808328dd0226ab683f307ba0fa40e281b72b0255fc0a0813f2476492c49489db13420ba404680892b06026404e826304ca4d72ac1cf9d05061bac7e3557fa49625caab6c4b1038a13a291dd57f0106021477b8ee306fa12d400a801b2b06056c0b08f3f0bea48ec2d092a324ee0fd49498f47105e4764a3d9587149a55b409d55878106021477b8ecd1e8251840d1842f2599560e04180851dee3b34ac195870be606fc7a081a31291561eac19585a496256aac1d57f0326071425884e509d2020c79f84992add560692589ccaaff020c0428ef71dc60df419d8f270df20e3c0af83a112a251be0e2946f033555f60d18f40aaf71e4c34d52b783264adaabcc2832aef12fc047556d86fa1a040119577146201d410b524ba49603741be81b728de12d425884e509324834ab485d52ad951be06e84b506fa064c19d946f0e721672abbc2092aeb115c03d557382c23bda925c4b109ca126492549fdaae615ec2be89fcaae7255c2bc8964a497492c25a837d02762934081956d039e55a493b85a0a49712d404284b106fa038c099859f2ad213a4272956f2ae638c472d80a502ca39f44ab86eb0af24b047558ea712ca258c141924b0f3555ce3668085014600a40548f7b1f3a059437589571f8e15e414195718cbe4872ab7c489010a020c70c8ecd1dee029c025855f1e321bac3748f432ad612ec266943d09263ccaab6c0832ada3d042f18f46aadb55b40518fc50bc63f2aab6cea50bc63aaa4b8c5ad0b6225c2ab5c0831e8a3aa40518fc8aad3020cab3cea31e7e028c7e154c5899e5312ab2c72b2395558e35993490b71558696291df00fd557e40c88c2a32b068c946919529c155762af838f03564c7ca41555b845a095aa92c0352a4906660cc9550aab307648da47918f221c52aabc56309a217bc2ec5551807e5542aaad2f728bd554e01f82a5238955461528090879f10dc1e754838cc2520aaa7c37d066d553633081d904f61abca9b8268aa9712a4356554980a6462294dc38f0cc24a6aaa3c5030aa55516148808eaa874b1452255418f96310aa9fc01f23ee120aa87c4c52a1d2b062628ac12a1d54f63d185e519b554ee3d18cdaaa731abca9bc86111dd49862679260aa6b133c8d655338bee1872a98c7a30e96325aa97c06b260e032a9c0d38100d554b601a91c4879f1df41e7526d889e49b2a95c1ad03951296252800d094e06ac1c78839907254a642f826c83570e3c0b38148817702ec0d58152aa4f0dec19b5525831e0242a91c32f0425548612481df0425540633095008c1b18343038714aa3f1dfc32c921ca46b11d491a551d86fa038c09d551b87de1e6aa8cc7930bea064c34e85a10c1a181c99055178cbe0a041c784ab10a220dc42f81490016525aa8ac2ab012d544e246804d0a324e1423755118926117aa87c04d08e154362f784e4aa13542481184c71edd5426a84903909963dbaa85c49308c1542626084932a0f17cc2725505a98e023aa81c7310a29)))) (q (q (ReplayFast.packedGroup 6 0x3b340428ef7011224b41608965065a3c9c1f3895307b6254420489fd10510cb604283a5071e48844a8894b13e225bc8fe87bd06e6259c4a9842512921efc4a7819f13b50b060988051010602140318ef7254607744a8838f1e4d04c6041808500c63bdc0448015004204c416083eb24ee3c9c07581670a1e3cfa160c2c10112074a160c13105820cb40988083010a018c77b8089002a00840af81671dc61f9c79f432da5460144041808500c63bdc79383f5132e04f44b4918d1e8e48f494e42c18262020c04280631dee022400a802107d649dc79380eb02ce165479f4131810602140318ef7011204c40af81671dc624e479f41318106018c793813100a2021477b82c112de0f9c0e0844c8583020c0318f27066248f41968131010a3bdc044882d13e21004938837f2552264409e897b05820dbc1b8894285831e842ef8083010a3bdc7668d451a92006c258819d29de1734913842f0d763d040da8487099615842de80f51e66230c029881901420aec16091a286ff48f441692710106018c76689b305760b0c78c86e91e890cc604180631e8d0cb604180631e8e0144041808500c63bdc91e89e312de0cb41f38f27071e27444e987cd13a90cb64d5926f135104c6041808500c63bdc25a85a11e7e05840b383331dc63c9c39c832d00c6020c0288f470ea6045c5164051810602140318ef7096a1eb4771898300a2056c0b0882f0b423cfa028c98300a204c403180830c0e3d0c13e8f09066209dc78c87ad04de022400d89211c3246441f4922d06121ba41bf8f47105a28b4216923b8be61ed2916c0630106181c7a182771e32260c028813105fa020c76686e91e8a3d1c0c982c31e7e1de44e0519192ca24b433a806512ba248c4a5498380a2018c04186071e8609f478482771e3204c4044801b25460fdc4c18951125a09844a782fd1242252c6b8c0651c31260e09883f70f5a49dc04481d3105f020c03187ad1dc602144c18ef680a3018c04181310f5a3b8c0428ef71e8e48f4417927707ee01444b6898382c225862fa8f3e905f48f403180831e8e181c7a182771e3204c422789e28c0f20bc09880630106260c78c82711e120cac19887530106018c76689831e320aec09887ad1dc6021477b860724ee0fdc3c98f471e7e05844a98963129e1f1492b89668c0f018c04189831e3209c47848ecd057604c43d6826f096e1a7449186071ae246441f489611e8d46464b1894f1296523c4afc63712bd35c6041806313063c641388f0904de12dc09887ad1dc6021477b8d4b062e0584a8c8f3e93071bac417d23d00c6020c7a381310f5a3b8c13780851dee12dc34d927707ee1e4c4b681611e7d04c63d6826f010602140318ef7096e3c9c1398281071e3c647a181310d361a6439992a312460dfc91689d08263020c03180851dee3c9c1c78ee302be3b343738f45058604c404180851306066a3d6c08300c6464478c8d711e861bac04180631ae23d0c3d6826f096e1a6c91d8f2707ee0fac4178f46a47712dc137808300c635c47a1869b25461ccc34c80851dee09e41c78f0913a208241bf922d930219244e94d71850209f46b8519184e209cc6b8cf09065e3c9a3d6c083010a018c77b87ad1e4e059c13982811e7e3c647a189838962260a3d6c0630106056c137832f1e1209f41388f431e32008400a808901d61eb404180631a960c5c258850b0dd6139c22b93be9adb46440fa4a0d84f60a0c86149fd8e3251924b0c9e3105a495c4d9927f137d045e1f383eb022d24e600a802125c524a61ae82d8924b1d843d3492386f61cdc104833c91eb09d413f90da905f254c4b087db105348f44b14051a47a20ba027c04f00a20d1a1bfc37f0ea51f9e2ca80ea83bb0fdc1fa894c82830fcc1ee8996822f491c4d44063927223d449189291052022418f81411c623e7401481171f1a076413d806307e60a844968fc700ca55e48c881f080c709ec014894d126624940c9818b00c63f0c7b384bd0166500a08bc92311ea05047ce8e31089e00a46b88d6d074a24a4414808905320cbc7b380b313fa26644a68933124a0dbc1ee819300c6045c4cb8fc3081212f49a28439100e22143f381dd068d27f647a81411f3a248c14c844f0506560c4fe8fc691eb248c05280a311ea09bc141827b127239f47538e6d089e1bac4fe496da4f6258a47ac0a3014a248c414831f096224e473e88f51cda00c44b6880f011e55e425e8ea72ad2260e375947e92db00c40ec80a3014a39f4227884d10be07c49d6823b2ad61ba4188830f05420ae4a0a8ea691eb248c05180a51cfa113c494882901120a64197894d1c8e064cab4855f097a4f3c47a8ea5033a283249cc0150112006c9de49318dd251fa491c089002a006c4918fab01464ef4745492384fe24a44148089010a005400d8931014624e49108077071e25b492092a30f7a47f41d081d106961be42f987531d56248c4bd496d8146029473e84b112a225b427482f90dd226c4161956a92db06ec2f9892312d924e649c838f132d24e604287bd23fa25a4212809b132524c64948089071e24c4910899713e2490495189ad133226ac3df8fca9263021400a801b00ee05047188f9d126201940348939126e49043de91fd03a210949164931810a260449892410f7a47f403381d1084a260c916c4e1061d488625b808306f6) (ReplayFast.packedGroup 6 0x17cc8ef8141142a0dc43ed8441110a220444388ff103a046449f956d037e25744ba809b01563e140b28fd2823326e4a79853d13f22804277852111c6148c23a8a1901ea26ec5088223083103be03489b905de102c04c82670606268c8ef8a1506e210441988441110a221c436881d01de24fc2a6854f140e13844f540efa3be28541b884b1070e03bc50384e50a6a181c03a8a01138a483416083bb01820ca2077c1bf038a25d44ae809b011602aa034c9b905de102c04c82670866020c0118015061e2624184836d0232014407789c504320ad41d28439110a221c43688ff103a0f2449f92c5142a1c7c9ed83290fba01a450343c980ca02b616180ac82332624110836d0816026413380830b7a0ad41d28439110a21b41e489c5023228543a892c50e4e1cac49f8a170e4227e208cc31310da26241b6873b0e3e0d1c19480f5023224fc0349291140e14d429f8a0113f218dc9578475142101a64c48015003617d427081c513d601ec4ae806924f10f2691e83c88b7b2624011801504320bac1e4ca150792138432689ea87934a4450385350a7e153450089f9127e041c957837d01c6125c09d42ef881602641338023002a0bbc1e485bd042d0f2604c82670791181e3038a150e5a4732303c5350a7e153450089f9127e038c03a920e8793244c1e4923d142a10463e887c50fba285c50c8a070be649f21e4c2ef03ca020c0118015138a0d9c160821b05660e9421c9237064d0bbe041921b0562268a160c7170e3e473450a426785b60b8c16989b88133020c160809905b60acc15883a503ca04c450982eb142a04fc4ee837105c60bb44dc898924e2080c50c89c5081e1f1438f8327246e10f209fc1e5074a12d4011801507da0f9c1f783d512ba271410c8a17139e1c8c1b592970ebe0c9c4dc8869082221dc961813d057625d40e08a070b421f3c2be8fd282630b9417882ef0c0d026616086a1125612c439484e928fe284c2f987550262285c1e4895d2ada071c0dd893f13ba25d495f836f0faa11044428881110e21b443b8915103a23cca3e86e3143219c44f889cf075a1d7c961813f0f4a0a641f98267138a1c8c19383290066047405780ad0132500a3d2cfb5034644ca1e4c6a1142604c450b8085079248f450a87a513ba070417b83e712de25d44dc89cf013604f41dc8f768f4b1c643e683c506e2110c4408887110621dc40e88c10c9218bc4c48a1105ea080c1bd9221045a26e41ed825b0816273c030875f015e4b0c0b287828793285c50989c5079220a44ee83670fce48dc3d248298106008c00a8301089e49723f3c7d508851e9650b89c507921c8c0ad84b7010a020c25883270652079406080c9056a27e42278b3307fe27c41d186ef884a1b22098c1312a361e6c4e789dd074a0fd41fc8409138a25741b38439110a220443689150fce0ca43778717245628643e487a48fcf030406489f90f5b2ccca784755922616f48ef8a150fb61f344ee951b142d1ca604186e905660ac448983a503ca0bac50a85bd040627141b5871f064e21ac441872912ba0d841f7813113ba49944e7472987f20fb450b87d113b916f604182b10566008c00a821924460fcc1b0895c85d7008c00a923d23be0862160c01505d61ba42de8947058119ce16e82e905ce181e4dc860713b90b064d18a07058227746d38a150b9a0b7417389b90c0f4a5c4c445cd8106244c3a58f188b7b268c0118015011625742de8a07058227746d381c3142a24fc2a6805104ea086c90d42c19346008c00a82e92436244c10b87dd058116f600a894685d7268c49584b109d2139ca3f8a130bbe17cc175837f065a244c198831123be2854226808b12ba071449f85470a7a27e450084ef0a4211d43178a10889b02140418ed71e023d547a78f590cbe157c26581a3097619cc43a9449117a14bc2dd437f85d6020c0e381c112ba25d40458373089e1e6c50b867307963cb21b9c08501063b1c3aa8ef0865b268c50982eb004600544ee832d0fb6486c50a923d04350cc60418f47050645a2196ca1313ba0c443ed82c1a3be2852133c92b010612c413782b1056a1ba422784e928fe284c4ee85f302820c3c15c82670fb61f543e48a15142e2864393922a84cf02140418f4722d23f2c8b2915f210212fc265856103460594a09414180a227141b382db23be0bd450a89b90e3e1f6c205844124c64f6a077c4b101de177c958956a81df0504042907f1f92020c7a2805100460054052956b21f2099c2f985f522d6458c8ae8561097a03bc81693cf04de09ec862824f042503be00a801b004204cc077807901d21d0427081c703764b2a133d2bd2ad505067e480831e8a0504052809b258e43e44db86eb05f2459c14189a082833f24042907f034617cc8b14131810a0f8c90340898e52472a031c27d1e1101460428083063e018c7668ef700a204c40ad8141071e022415d81dd10f20f3421b8f468113020c03180851dee05041c7813100a23c647a3923d0112099c4f892a31059099e4cb89cb13a626443e287dd0e66275c4e68599245502260418063010a3bdc0a0838f074a01440448015003625bc4cb89372442260403b8d7083bb215c418826b04ce12a40058148828304c40ad805100c6020c79383f303ba0fa40a089ab133210244fe923d135104c60988051129a020c0318d491a8a)) (q (ReplayFast.packedGroup 6 0x4724835497ba266043440a8e95224a00ec24c84610a0e46b4267911b0a4214642458aea821b205474a84991462471c892803b08c2141c8d685f5021a133c294911b1476146424581b7154d25be2fa896e92eb205474a849923b64064518821d1e62056c0ae906b0bea055c4b7c4eb0b421da492649678bde13a24aec03725c1254e099892092a300e48d0421d902a3a5424c893920d6205474a9327225a157c892821d11a6181c80c91330f4a3ed49bd84cb0bc220d44198891117a52b42dd911b0a2e53124a4c4cf0901087689288151d2a00d4049848b2236133c10e81c5273524fe30b82c317d924e60bc9356925b212442d492b81ae009a2c7c58f0971244e267849309cd2346283858d25f12226300931a903b1ba48cd4815903a44dc32f8889099e124c27284e70bbe1b3440a8f31008247749ab91e12a1609bc0ad860109f6165c89684bb0cf6237445a88d11226160a444c889225a20548f68f309227157c8354911900201aa47ac4550aba130c3f6488991124d5c40a8f309113222483588d191a23ed2479d4a32249234605181791e61222640e91370976446c02684550abe3ed405180a7098e3cc487280410312234480c90b3005602cc9af4869891e50f2417c60108bd20a62b79444903b2054798939521ca029c7da481581463ed23f3c6eb09cd1e9e01d849508c11e0e26884e88ec3014c245943c84971a846e78dcd1f6a029405190e51d2a092c01d8499223628c430384610c2e181489991250c3a1d5628c848b18de1cf627785208e5315749fb4717891e4622353c659281919ce37486718932466a303c4d12a0d173605991948b7b0f8c9ce444d871e1984a184419816e0542208c4c32761103e3da88710846100204ec75d013a51e21eac75f0f0504ae2d7812a87931ce407193f4811b03740464393896a12c40de85d887170ddca79437f810a0f6490342ef8e321d3a133c4b709624b44169413181f2049a08cc84d0fdd03be1b88719075a1d7c21e809d91121e02027c09d142a0464077804f096e020c0118015247a0e2c34b869925260ab41c48218813b0464077804f096e04c434b8a170d3a0bbc04e89cf04ce277437282d313720b844c492590702488450c8453138a1ee421083b312ea026c7da42678dca099a04ed241013a277417189b885df285c0f489dd0fa2244a098c11901de013c0988693134619cc48985cd0e9623d2098ca130262244c3ed87d90f8227745038a19084617cca30411981de013c25b82ef06fe285408c8a130d2e04c41f789130fb6277208cc2a70d26285c08c89dd0fa2244c17182ed13724a9c4c441198d26285c1d2866f03d20f541f683e7139e25744e286e506d61c6416989b902321ee43e78a19140e108c91d41198ebe1e04488886d0652030415d811886ff013c25b837f0d2e0e2e8ef8015003626241c592c500ed0e2e077804f0dca369c96282d313ba24fc4dc82ed23c50dfe91e89c505de03bc02780150036008434983f907de4a4c8d98a1312ba03a44ee8389127e01dc17880c31312019472042ef809e12dc34e878f05de1d4450a42ef934619cc077804f096e1a74489869905de27741f8895d01161732177c7c5143227c492b89cf04c226e2077c04f096e03bc17743738e3e0c9a077c04f096e03bc375869686631ccc19c432d870a4a4a077c04f0d26284c0778989027e192450a40ef85b6013c25b8085065a0c0417a8303054227744dc8a130d2e4884903840b138a273c1b383a708722204443891511e603bc50c84b7009e1a5c509866f096213a42f991df24fa285435087db0dc50cb602784b705df1bac34c42d5810a3db40ae8f8085831534111c71f27b505061278216827f1c9c3a84119810a020c7c28ed702ba3dc2077c6a70f921d84a43409d810a027204ccf5904fa3c4a034c42d0f69019e3ae87a6809f013c4ee80690be617d40e381c9038225744ba806713460464339837f0116284c183837280cf013c4ee8069038225d40e4893f038e17d42f98099002a006ca8d8a1700ce284c098875505ee0c0422488291372262403b87b5247a026c03283931c75019e49f895d0106005400d802109c20c144f5807905660ac403383e729a649e49174069809e277404c8083096213a46d38a1500d20c1415982b107de04fc0f4406980d20c1c3764069934619cc0418023002a085c08c921b038606f417f844f12ba25d44dc808b01365374764404f813212c403482d3009e281c27284e905f20bf44d1898902324b1450a8411066214d450092350c6e2842027c09900d20b4c15c8267086602140118015003617cc077893f06de050413782f505f2262403b8a1300ca088c3248a15247a52444e2821914320c4c39e87c9088238ec75c8ebf1cca39dc442804f099a068c35181e71029088e203840f0f6a28620a0c93f05a6268c08c82fd04520b648ef832d06b2285419885470a7a27e49c68a008233268c49f80830046005400d8989042e01dc03282d481df17d42f985df013201a41698433038a257407789a30116046417e84e1258a26244f5864d142904664d1892b14260c448ef832d142a113419840ef886602140418023002a0bd417c89891426192450a923d23660e2c10c8753056a1be41ff8425074501a604c82670866021425889b908160bbc03480ef09d2139ca3f8a13061a) (q (ReplayFast.packedGroup 6 0x54a288c5110b461e1c9d144a3826606342fa88f903a5128625084a32adb0524005826caad70a8434f878f277d26262b1818d131148ee0b7923b2ab955a60c5844f03a555763be92e4aa5717bc50b55238a3224862f287a3197123e6099892111f154860518e72aa3f02dca8dc17701d1546626384cb2229544e13d8f88aa0f09ec85d54bb899a15840d194ba826f00dc03d813700fd537621186c885970b2ca6e5501888a4cbaa79c3170636084aa6ec2cd06c5498e120943a90ff4a4c3a9872b0b4506064c0926310fe06029dec31727791e762cd879ca9b724b4a1d54cd82f6072aa4fd20702de527a975c4c925d5532e0c98944a57b1dec95e432b85320caa92fc44f24bd530e28c8cb8a50b100494283faa95b132c3f6401f8ef24af200cc01f003201e29fac73727e952ae45a8588a70f15849c393b6890b016424254958e161e52a47c2b929c124864868920a90f196436886769263134c4985483804a0064078547d814639daa3cc4ad09cd51ce368865928e31dec0b4921ca57b1b4495e546f8bea51fc0c69338a8db074c19685a4a8cf13ec4835413889e504aa32c1d30206073a91ac29924695116099807ea86b14644fc543182fa074a908c1332421504e14c8310a27305bc89c5271871e058c0ee949e8303060493853eb8bde4faa0eac15b0395034600581d501a150361c781dca5b717c496d526f82fa49baa01c18d0b494fde0b593ef8ef248729f3c4c324194f8e0f08026a7b7190c5634471800e11c29e7c6a30b714f0e0c985a4a77b0de41b153b1823a0584066539f871e520a9ced2490cf14d7e874861722014d763a387430bad4d161c78c2aa67b1dfc0b3858689db03e4276533587920cec39985a4a5f308a412b52eb8ac250f2971c04d08214b8632c8728a5ab196426287eca5a719642628874a59b108c3da52cb8aba506a963c77107414b0e0f085fea57f197c13b867ca57b196433e52a9862e0c6c10c52a784060dec1f98336a4cb185c93252a3806e04bc05a80ea84a30944124836282ff05fc0ab529d82060d8a94dc65f04fa4dc294cc55f02ce545a932c66124c94a5e1468b6aa34f09dc8d352918cbe50ec427867ea4ff0af4358527b8016034a93ac7a10bb149c62b485a2a4df15a40aa5265857a1aba931c56927dd496e10893e6a4970c5c18d821aa477470404752378abe05942c35235865e062c917c44f080948b60b181691c7948ae2af855d1cbd488e150957aa44307649f1521b8d2e12cc2ce520d8ac21fb2903c55d0cc24fda195c24d0655100e18b8319080547e618e831902ad478e44d85b8a3a702dc0bf8043065e03c28e5c573273d4726259869ca3471d2c2ac45dd8a4a1772195c32b0429468639b8338a3231e4c0c98976a31b132499a51858c2e1b543d18cea8ec313143b0409d8f7e02728b2c167253544e614a951e83ef00cc0fb436d86da47e289bc703286944ce0189402881f49f4207512d84e65572077c7d101dd44962619512a2371324a8050e58ac24f3a1bbc37724b50da61b4946ca1671c64a3341ab8abe06aa199c15b06650bae8e382ea894b003c252506b898e52b251ec28f14792ceea6d8b3a91970454465501986a6533247dc71d28e114ae13b88fa825714ac095437386d60dca7dac0392a41249626394c2882b10544924f31897a4d1274ac16123a525e61f489789b9f0104230468186fa1a026e6c73328e535c608392ae93cf1d1c4f34d49895e1a6a575c66104d92a9e22783109433133c3f34a1789a246f250ac4d10be646f2509c4cf1423125c2734a078ad205f42d04a018bea13aa4fcc55d0b7527ae26784970fcd278613d935893bb00dc4ae813302ee0874486952a93b727843624141807205024ebc519139f122c4e2c74b18e526ee0d68449039d26e626784972359268e2fb91849323158c4c4c5f10b3d260e02195229303060496a497b805e05a4abc4975892a28c24b7c60111e7126451848158ace5012129c6dd0cf5092e0bd8395035a054210ec21d00f24bac03d421d80ae01548cb825300fd043640a8e950932181c086912d12ea44cc2ae821d1e6212f440a8e950076126423084fb1f6a132c4bd9019005e23cc08a912526da22bc45980a5104a43940668673001a44e412587ec91e725ec80c88151d2a043489689752266087479884bd093200ec99e80792236006c479896f043a3cc4086912d097a44cc45788f50cae12e4269913904971964125913692f744cc40a8e951f6a132c086912d12ea087479884bd0076126423084fb02664cf4892911b26da146424588af111a52aa4bac8151d2a1264518803b08c21cd410e8f3102b605ac0b2901920d604cc05b807f01d208249e1496f821a44b440a8e95093228c401d84610e6a08747988dcf1b9a13c44b7815b02d6059480c906b026615cc05b807f01d24ccc9e1496f902a3a5401d849908c213c42569133021a44b42ae821d1e6212f4518873509f613947da85df0996160c8928515115e04cc446933d2236146424594aa8f4b0a4c047410d902a3a5401d849908c20434256858d09c9043640a8e950932476c80c8a31007608747988dcf1b9a25d400e810d02b6057483591ad0bea25bc27584d30b42055434781ad292a1bb2086d133102a3a5424c8a31021a25ec3d2906b02fa25bc0aa4975a26625d4086897b0f4a) (ReplayFast.packedGroup 6 0x586e7d784d3099e44c488a911f01463a3c24c8a31021a5584a9994eb8e96185c2458c8a8947128c809961b20ca53ac74793271e5605742fa849914623ebc2758601014a1b3499b90df0dd644baa75cfaf23da53aab12c4cf092646b2251c4a31f5d37162878dc3808a542a251c8d31e5637146e184a2a9d7028c795546d81463a3a951c5f5031a167c2b28133254651b4a7556238b2e373ab10c6bd2305587e34793f8ac3b11fca6a938cac373ebc0be85f51b8a370c9ab8f2b01463a3c01d84992c3626ec10e4383839a073c1c1813aac37029486f44a38146029474784a321bd31a62e4938c949731a4525854f195158661a582cea6e7005c9b94c4dac321eecb008c650a723132886c29505164432b0cc7bb2c02311ab0bc1330316072ab0ac53d1481584e0b79544948f552452396118d9e185c32c84c50d5d583e2af85e12c1b068c9c253c589164f12b05c6c1085a1ec251ec017003a01ea379ca3d0de558262158a42ac0f05acac256059f9a43f40528f48ac07107c21581d0ac0333d48f88c5f99ea58023ddc7bb23e233d462f47bb8f821f243dd8c62ac031f5467b4cf58fb61f1467a4c5f8f821ee462f4cf58fa233d2affc2f905a557f63dc87c318a557ee1aa87130a454a161a58447084a4a125cbcbb9172e18d45de52f985fa4be29a4d3490d5905fe2b9817ea26f25d424a8059226e55b2afcc29502d228a2afbc03b1462118439a95f58bf2184aaf9c4d52be3016424189a300f557be38a850b09f157b624c86069313143c4c455eb802601749c88462abd31264a8655e78cb212ec3699296aa1b1344a8655e587f21e6aaf1c6e912254c16982945eaadb25d49b387a6aaa31b942745237897a48da0c1c1832aa1526e1c781dd10f20f322fec2310bfa18829c2c4cb0a324e14a7a4173865205cc41f886ea6fb1d4496086fb069a187a779c60f11e52cbe0b181691eb92c5658a8b2f18a21f2466d4b2f8f8e1f7c6324b158fb61f643e08c54961f010c197821a90c302940548e2685bb3ca476f81611de5052e0a58b0105ba2c420a5c2e105ce2dc2084c35d29350366084814b01b24df22e5c74b1e4d170e2e585c3097106260c493d489ef13dc08580be8e571cac3a942e590c20bc41728b0e90c32c541718b2e907720ec430956cabc313ec2ed551b806e546a008cda51b5e362c1c78010aa370c5c18e81332a354d3e418934f03b9577e0ec838f0066004605984a500223a528dfc037237d57362b78319063a5732aeec7932785576e120823f1a15576618d8317007e0aa41095515831e5452606c17d1819575e331945eabab05e49ea55cf86a60d249b195cf053a0972ae9c15b237d574616c8308ab9f0c6c18b860f043157360d78158ab9709d413d8d94ab9309d46aa55c3857a570aae3c07300da009aae2c23f1b31570e15d8d7eab83011c1539362ab7f12a42c455bd909207c2addc0830082487aac9c29b23f1563e0ec81f5806607d29b1c31b062e183c10d51f9849e564a6cbc27b04fe365a615d41b111d307e18d831d26c5306639183d4981b15a48fc4c0986320c5c6068c0918560e9c60c4c0986320c5c1d683bf1811303618c8317181a307c1d98c52835720c40d5549f81d60df4078516584fe527a250d58f1e1902c6058802688cb12ec46b88af0cf6160c30084fb08c90e6641884bb050212848b2417f816e0e640bf52bd897e0a5495e55b98ed61c52adbd1c10b1511362af844cab6b097ca9991f7042d5626ac48894ab570764ad5533586fa4cd2a2ad341008e119c30086090cee4c84a2a55b380ca07c2ad8d4890e2920562b288148e2f013438b511b91da446aad7c4c50a324b8c3d195ad912622fc2dc55ab81660e3c575c7eb10b62baaad4c279071e2baa434c04d098a21a2a87c4550aba507c971401f8976007aa43c779290d516630b86cf091e090430194592a1d569e247804d04824e048c452bba3124aec33d55a582da1dfc2c555a38e660cfaa0ac74b0a3232da90bc659098a1abc47288e710b2224490b9414ab431fc4329559f909e19eaacec16b1e624704a5145bf898a1e8c2f285190b7d55160189544ab374c7c8e749e18cc207644f0553b8e9654eaaccc74b1915230e41d88c2aa734a044574c179e7a0c8c3a58c16a79b122c9e652218cc254e4910464b8c7a192ca1d558d8c065632acbc70b0f2d56163019584820f041c2934aeb83b22baa41cc56102be0e3c0ec866104f220e48e741f5864607d26b6c169064635b40474d3584fa50ea699cd351a660d8aacacf410e963d52ac9c03929e55646413884aab1f1e8c789558d97722c0c31b8bbca48b05748314e039c0638141b14a098dfa28227f4d24502c605bc7f4558b84f6367aac4c8ed0d59561e0ac815302f60e72ac2c2930cb2560e3678a288f231e2c3c855078506541a916c4ad26724b642d04e4383160cbc1fd45098a1202e4075426d9676324464486371679051e9168e5702ba390a0a1c08f24e20e3c40788070136217c4188143028e002c254826ca69f026c9a751a38bce468a559ca77156618dc55a5581a8ca04eaabfc24d048e0d8aabec1ad072a49ba4a4c059092e25220abc0bd02ad55eea45823306c5544e13f951291f30d3447c556f84fe4482a47c19d291d4e8e02c849712b912861c784a0a36746cc19681d291f30d2c16c479f8f3e))))) (q (q (q (ReplayFast.packedGroup 6 0x17942a853f18dca138a951c4931d2d21fe9ca8188870b0e1443f5263a4c642741218e6ea4c708fc1208e7ea3ff1984a0451f18abe21a28d3c6f923fd0416082805e83c717ec0f1510f8b924fea886c70f0e1215d2884c02d24c53caea5588dc95d3130c7954ae78c662d7a572c2c315d22b943528ae6a207440c8848b5d0c522d82884c6430c6e337a881c6490c5e18ec5ad50fb899e12e223ec9e7004e11f40888526a1e347f41ce80b70ae6446a806c0a70b752b063308ac09f4f20ec4704ac18dae2b02427cd35109e469a2ddc1370b76234c8064dbb8a16144c9df4add93be19e2342c685097104de7918137221257b456e4db98cc65172603c6c90d8a08d43104ae38926139209bc13721e216ec80693a311a62b8a5d6c045280a118a5d3c83b114504de2dd900d026e234c791413795ba43ec24584690b4e16ec80680370932118428585211b7636e47d38ba7220617842ae851902664e14b07819d0136417c5f38177026e107c0e54ba78b4e16ec806850f2545283e21084528b77283c24c8a0f0b76440c87d803b146211842838ba7221226e48d690f10a42134c28c910f21e254cc8574ba7abda283a2ddd0fb180e417c8868f23097a283c5d3857700760304af6849911e611848848fa70e6a157489b84cb0bc2528c28a8bad115e13cc27884ef1136054c0ce85bb0a3253148784c07a1f6443479184bd141e2e9caf69109180e5284a51510d941e575482f9327220600ecaf6849908c244247d3962d0996068c87d80590bc243c4461c51911853a1e9d994a291874dec46189f8941f3a1c87d910d141e3c8a886c02b008247b49ab8f2d2206063c82f8503021a02cc9d881ab83562082852c5ef09a2138a65fc0b302be0332603c0b3251a3e9a5d6c4bd0aee056c7d390fb294622bc41893b720be05ec0868bad05223bcc8524bada2060434886913721f52e9e0b0816b20be575479142afa6ae47740c782ae95c73c8c56ece87141f028c7d34a058baa175c2b6960a93ff0dec198444388ea188c1ae92ae887f0c5c1bd83628683110c1a0843e92fb25f40c48779223925f63bd877d22b525ce65f8cef0b5a333a1e3c3c7076e301a4b8c971141e27fc2db897292e325c450285af12f92b6e56d8ba715ba16dc5db4adb975a2b6c2d68ae2975b16bc2d88bac98170ea41e183bb181533d63dd91f119ea3182782c1891e0a1bcc78a53ed80b2125401d939b00f648144d18484a75718149d5413792ba04cc0bb8137265e0e040e553e7ab42225203ec03b092a016403e53cb848608fc7344c8d84fe32323ddc7a10f754ea63e295fca6c7011cae74c1987663062971c4d32aa14b5625d9486a26f12f4ace4c9b88aa4f9a1a1c299068503be20480ee9197232c64d513588aa4ea2898c2712ab1448605b9410a23f011c9b1496789a2259a634c10f18d1042e08593f0a23702149f651178992558a88ac02b2a5d4386262943c8edf12cc3b750678cc2507c38b50158e2e185c88d88949f631dac25c4f2d82f2024a748c7f110052446267961c8313062474889112229372624692e2831323cc01d911f1e5a020ca968189222e44dc10292b2831324448708fb1223e3cb46e49135057e4f540ad95ed094657540c490670b9a40526e4c03b0932118427d8fb12242134c95885df091604343a58dc9225f57b4251511f9f62244405290e09b931464835940b0aa1371e01695a692233ec46e38e911222447a6e3d1211b92371c01d849911e619ccaf6821d226a128c1ac83572722498488b852722531464857c48b2795244689088d326ae47748f6901502b605e4894906701663ec44888e91225e19ccaf69117226a128c1619194922302cc9fe90af0066140c08e93b10096209c2488241122144be041803b053644da893c7a712ea1cd428a49818ad20114287898123de06fc483511f81463cb288ad0e1014e3ec2832c5e12a8d3ebe2f987829e571234a874e8f88aa4b526b4cf891ad2359c9994c8d850609d487044a3991a128c74780a71f5d128e64684a30076126447984611f5e0294795952d27aa234cb16805520ca071c0e2938d021a447c599807f2706480c88a919d0d221ebc626511591e632347d780a51e5654b424c93d520ca071403f820500761184251873511a658aa832c4a3007612642308c8d1f5e0294795962d00b2445422a9519224e5754832855f2a5a09bc47986012562586c269912f226212eca12c659284a46a2b16c8d327aa54b44798735093200ec03d8079040a0714b0d962b8a2a58a638786129583185c15e8ac0ac3713ac34891e0ab6f1b144ed9312a1bf12bc34b4c8d991a437a8d7c06b235e498a856c2c3148d404e26984e8991b128c8938c8d1e56234c9fe9013215a3ebc9ab939502b605e489790650976157c08687792b6e161c2f3911eab6f22dc457885f10624a6c04d937aa8db1c3c37d8514991b3ebcadb9013223e323426984cf2262445424586172c361264a36561b808a118c08696272a665662646cfaf2c36445488f848b191a51b2b13d1c70e824c0ab0dd5b720263ebc9d1946cab6f586c01784a3224e05ac7d7911f0a06589c88a946d0946449c25e8497268e1f9c856912f021a0a4c3bc85e72b6e023ab13d11f09163ebc0518e8f2c36323623484a3224e19cc24c8a3122621f9c897879b021a54cc3bc86171919) (ReplayFast.packedGroup 6 0x3d147a190ad1e6525964b282952add2596547816f2acd17763cd810d0bba3f2c8e18f468bbb177425c88a5079618dc5a284f50a490f2e4b2853f17420f2c6534965999e0ee461348a5956614fc55e863714f11776336870b0ed61774a7d8a6f0c6e2294559853f1579229698a8adb079625ca445c73712d60df419d830514da0f243a28449277a2b9c25a80510b3e1d2c086927325ae26ac4ea83b512c913e627c86350c9a29f2429c64702821dd610883c908c113e653a8637155110fe27c87750e2905061e48141066b0384233421f8e86108c9de414186fa04ec1be833b0dee04ac18286470282077c5de412b837a070c5af82fb0c8e0bdc185820f06fa189c0fe804f087e08dc495833b0c8e0df419a813b0c8e0cd437e8b5f05f60b2c17b830b041e222c59c8627087e087c0f282db079201840e493351f32262c1ba8649048a328c65d8af7198e214c452812a93172d745a48b53168a1f642bd915e91172b1c3248a7a887f1d145de42f785960bec3238a6d06fa0bdc20f82ff1652189c39b833b12d6035c9bf843f04664ef44c586490c6e30c45df888b1599262e4c5862f14fa2c144458b24931729fc593888b160d10fe21f898b0c5e263492d498b931639e221fc6490c6e286c73c42cb85f610fc17f8b290c4e1cdc4b582ca9653107c3a2823527790b2e323937f087e0bfc20f82f705f629b41e4837d062e1cdc19d80d705962cac11993bd03922ca45e08b090c662f1a594c74716522e243198acf111630ca5c4cad3111630da594ca8116522d3c1da808b1e4d2cae5958b890c66263c92d4b89943e496a595ca1d24b50b2e3a282cb23052b7e1368b3b19d218e45b2443f85f62d7c3238a6d0792070c9bf843f06162cac56f8b891546022c55189d3184a07245dc8c290af63ca41e5828118721a3c7a54adf86fa29b45af81c3087e2cac39b833b05f60c2c1e48bbb13522a345d18b7703922ee45d9857b037a2a3420c8adf027a026c7be4bf38bee2b9c23c8620977b11249de4bbb94da191c5af81c3087e2cac17d830b26fe0f241308a99076a022c5f98a99137e07245dc8bf70af63ca2555caab150218e45674bb98b4a4ce4926868f0f36159c3b284b8887f0bec5af864703fa083c14e8305009e2b2459c862719c610fc573892b00de11e402f443f96be29b4617927719ce0ee40c486db02190bee5af864714da0bec1808209087e2cae6178bfb04c22ef221fc647048e0824180830716be29b41be8317039211240e1918b087e4dfc6628b2b0c5e1f645dc8ac501163572595cbbb185a2b1c445c08b076a34fa31ec88b0c7a322c31d8c8894e729cc5958ed902ce3b92595c15f250529ce0b48fe894df2cac5398a83076e29ba595c5d7262a2b6c1e583b516551916322946899030cec37e80be96bf18045adc6470792539a323c3c92a9e0df48d093028c8b191c31586450c822d8a323c6470c6a18e45af464796b619346704631990218c466f864719c118c631a863119c532066428c810c5e320a31ec63d0c8233a27ffcacf0c5a2a02552ca9f15461f0c5524ae784623ffa313d1030c4e338c5738ce09fff08dc4954a6d883a3ffc0de8a6c9fff3ffc4b55051852a1dfc5474a6da0a21074536890f23f92ae60518e8094db12b48784a6781162b6a532c0a31ef916be20e839c8b5b16b42d78ab70b6e2b0a2d7c5b10b5e2ae22d6ca6714ca16b453650d981463eaa84bc74b19b141461be841d06763ffe37c839c9f3311d42924f15814e387a543ca89151e15e45434e79a4b64682495c0e112552086115943c849300ac28193b080e301c473c824909463c548f6935711a643740ad81791ffe414401580b321b6047428180cd104220c49468f989e2b3c54038949b1cf13c163a58b3e91531de47824827807e024a124c24900e239e446994c484933ffc7cc84d10be6139424990d921b6122441390dd0a060922413c0711cf247b4a87424980e239e4026811d0056028c78a804126ae3cb40ad90510166033441088271046223440088a9124a01ac31b8559044f179c0864071abda1264038803b00f6016402b822721b101c624c8071049200e411390d900b2133c03c8481240a542a113c10d2942062411390e309a646b486e879b0ef2436cab0848b1e0b1d2c64a4227821a52840c486db08d21a8430b86230dda322424590da816311a430b85190916188c0838c6e80e31264038895d1ffe449c78a9097006208ec25193c9045a089c9308f9921b2115402994a103123c1401d84bf0c0643948288119010a02c29e4c49900e2095c09c93c880e3016486c807100aa128c89390db0a4e1464a5082b71e0a44be2458b928233076408c943aa24f234c01a932721b644bc86c8059224e12543d3848592ea01ec2778481090a135c4d1512f9f324c9c86e95d520a2234c7ff912f1187131c0d185e111854fb6af993ecaa5f122c9c254a1a94254baaa8c74b0ef23362360c6c105a11776259870b0ed61772335c66b0971551e2f38779246d4b963bc92e4aa5f4674871551980b6009aa87c0a31e295316a4d8f14a943185c350846911e612643059533021a436c3a8848b2b31526e0518f98a90f00fc96447278ea2471c3938696a8bb080c4ff41318a7a04c2a1ec227004d21ee2fd8026879b07641c7949b079a0b84ade887aa8231dac3d754098a32)) (q (ReplayFast.packedGroup 6 0x35c197891505ce208412a42e780a2547402d81bd089e01bc0e483e707d20fac18a85dd0842022c17387430b590b9e02d83e907ce07241f580512a3a01bc22783150bba108423a82e706fa04ec197833304f6426a199c05b07ce0df4028813b01ae03841e9844f07d207241f5951d00de0c542ee842108ea0b9c2dd923d01160cbc48a85e7114a25aa18ac05b07d60fa41f381c9089e0144a8e806f06fa04ec1978315084211d417383b8862b15ec78d42339cfe384c0b58e4080df01440e4805b07d20faca8e85a480a3072419a805b07d20fac1be813324620144119806f0b4212b48d642338b4a0844491957480a30cd41be813324620844491873700b60c5c028877508ae045e02b807a80a30c5c1be805b07a60fa40de844702660cd49188201042248f40e4844f07ce549402883b512460fac08b82330b760ccc18a8f1b200a11e423b83cb0bca43f42688a050e9610fa23cc15d20ae52340aa931314ce43f218ac5bb0842179c23b808b1dba140c3a5831488ef2abc55b852f157d0cce1be92310422248c18b8dad0665045e18b837d00b60f4c1f481bd088e04cc19a92310402084491e81c9089e0f9ca928051076a248c1f58475169e045c87943b58e8e4cbc01389e7291a13da119c33506fa04cc91882111246016c1f39525088e07241f483eb062e0b9c21082331a9e0cce99792e68467016c1f583e907ce48f40e480a52a4a0b9c210833506fa04cc9188211124611e46bb823325cd045e79f80a51f85014649183e907d6006c0f4805100f6115c1da898506660b9c08b8476922b0ed40288333122a26744d0853f13510f2e1e58ad70fa62b4a1e5c7d9079525ae5448a9f04c22a524afc6832be9256e90481409297011c230492b81362de248ac9151e1609c478d491584ea09ec84e48a5883e08cca45488b9e461de478f4775888e465c323c7050a2918f641082568bbb363405480a51c6515ee50d8e1a896f028c7cf4421950e12dc2108bb4896f15fc2be8b9e88eb12dc23a857d0af229da25bcb4d16ae15ec5414479829611dc25b87cf08f112de58482e116ed11e658582e116f111de7e980a51e9d11d64ad8a78884315ec5d24413896e009a031ca0d00c63d0a1dbc4cb270d0cd61be88f3076e0cd409d43b99c26090478143b791e6547218acc9f17462d2c656808b05ce15f478d42f785ee05940b08eec85ef3d3c0ae9034825702947be40bd8bce17847aa406d9dc655cc79f405b86fa016c8f2806c80eb104c18a407387720f52036d23d017a070c32382f700b604ac1be825723d601cc0368075041207e41db84210c82258c0134421809e009a1dbc955004d04ae53a81c305ee2294210888b00b60f240e485a5025618f421f83b714e22a0c5318a770f9e15e404d8fd2876f190c5658a9714d22ac42bc809b076d10fe55a8ad7153225ac5408579076f0b847cf421f843e3ffc564421f843e29ec3148a7c843f18dc3218ac4825702f453581c314ea0f2409581c90b4a191c17b88a508420d6c10f8a6d06fa50743ba843f08ea11e4037805f08ee177448a8a6f0c6e2a8456883b7151511e61be873706764684100892a88eb258c4af894a887f1cdc18b92090bee4e4423c84750d6e39e425a843e8eeb0df43ba91a08257070c17b83c906fa2d6c39b91a1067607240954a7587920bdc0e1837d066249dc0e48a75260604ae0708201041204ac1da892b17e6118253ac1c924ee070c1e48a75249a1a3c3b3859f0f3529d61e4930294e7080c12b491595462b5c1db8a8c882b245420a4a6b83864d5a27cc4f9155525ae535809b153102f60e188a508420d6c53683c9062e10640a881552a9e02f42b994e88c7b2afc55d864314f10bde0e482f68c6318f431845cb896a167a17dc1e10e290bde452842106b629b42e5815b2a9e209c0ad954f07920c5c17d82f68b9722940ad842106b6016c53684190266172c4b588d312e629cc038905702c63c6a539c0a91437029c76749739cba386c0b18e8c92d704cc469896b12e6286c0b280a91cad286e70a80a71d9125ce0b781671c1e029c761496b80e205bc0b38ef092b72d1c2bf8b568c1b41e43a590888bff14fc3e7915e8b97056c1e4837d062e169439983310b960784990859e8b97056c1e4933927a616942e5837d06621ccc09983c9062e1e5c94392f112561594990805f0c1a17fc23c84e4914b0df402d84528b5b4d743a385ad1aa634740548db29117016c20f82ce90a709fc9384233883e08cc9de464786fa035c64043b592c60ed402843cb8f9e2b521dac9570a7e256a17dd3e102a90bde0ad933505950b760ef8216859729cc1658fe902d64912165ca7305b9016e91e805a82832b7c1368b3b0c6a19345b0412b8256050453e862f14fd050632494de82572a045698633159d016e32383c927260f2409581410e6e25ac0e4885312ca0b2c44581bd0c8e4dfc1be833b14da0bdc18282fb062e016c10f879b076a1d2c452810d08920f2c9de86370e8e2d124b2c5a5249a172e2b3859e876b10643cd83b5021a45a48af8f472102059c82843b58832172c4be8b690c6e2b445e183b5186917762eb85ad0945172e0c4897d0b96418488e828302ca2a3a02dc1bd083212249bf830506be0d5c905801b265e016c5dc879b0dd2137430485dd0e9625f44b989651317436474549739d9a) (q (ReplayFast.packedGroup 6 0x1c3404887b100221b3437f82f906060a643cb8d3d05861dec1798c050c6e2c621f6c0a305ae0fa402383490dfe1d4c0488707026e0d4c1aa8d8307da124c02f8d6b1ade487c30b874b14390fb636680910e0e04dc32c84bf008e4c6c23086010cf6235c303888d0e2e24446b542d780221bac19a82d71afa028c6aa43e986a600441a4825b0dd61bfc38886130ea60d4438680910f621c1c09b83e90c8a01141a4871306aa138424984590a4a04ec5248de91b363454a2c8dd087d31bfc388861306a60d441aa846308ce138426e8493255e017c80c85d3243e021402781b512e237ec3018d9c866b004438886ff06a60d54add805f27fa124c8f086eb0c250b5e3758d2081af011c06b8303249504de00880910d9a1c3437f835306a20d241aa86eb0e0e380c3d887531c120b5c9308ddb1afe11542638137066a0fa418284472b260f4c14c8d570c02372c3cb865f097e12644a5877b181219ec272807f1ae2235c26887ed1bfa16a42d58cc287d30d441aa83530692380c38387110dfe47e4309958d1b410cd600882d70dd61c4437f824f05cd04de16b801106921bfc3a9835106aa0d4c04886eb1c061c1c38884e1026e0c0c12786131b42180c5cb413789be024400886eb09c20b5c1a486ff0ea61c1c3888645026e184a16bc091002238241a486ff0ea60d4438687b106aa0d4c3758e030e0e1b34388831b062e349416b84e109be0cd4322861327fa011c6ab821308c200a414c830529e2372c336865f105a1dec25c921d0b1a05bc6fb43358122004437582d709c21c341a9834906320c5c183830304b6252ca7883fd16fa372a16bc0911a4a00441a4835305ae096c9fe8d57014635fa16bc091002238241a8835506a60d243758e030d9a0c6c18b831d05ae09046d093fd1aae00a402382130532372c32f94710ef648746c4816f29ca37da16bc091002238241a486ff0ea60d4438687b10dd60b5c1828b01161a1f0c58442d79c120d4438687b106aa0d4c1a48e030dfe2cc415287770f2e1e54a5c8d57097e00a416b82991b42180c94842d796021f7458442a596622da43df87d10fae336a0ccc8d7113a5842037c603109d00460378d63033236d40488db705ae342c0518d39009613344698d8700560cd48f4803f054a209c79692c91b4a056c6c580111b5e02cc00784bb08990cd638886ff06a60d54add805f0c260c5216bc09108420244037819905ae358a179c6590d5e300c5ff88e50f722b7216bcdb71b6a1c1c9308da9299e291a0ccc06f1ac602446db84cd07fe0d4c1a882d70d9a1bfc1a487070ea6108420181991b2a025469c80a31a1600e41e9869129e506666db9221092610fa037c3ff06a60d4404882d70dfe0d241aa95c308ee01bc70187531c1237b41f4874b2bb22c5c11f8da080df11dc04883ff08ea0664930806f2b860d4c1a882d705e60cd437f83490c2e2c4c5b9846b0d221d4c5fc864317fd0bce04883ff08ea0664ae1835306a20b5c1a493d52a5a0bcc30b8b1305da2f7c1f6845285e711dc23a819924c20ffc1a880910e1a3764aec87b11bbe3664ae282f280df11d40cc926107fe0d4c1a8809105ae35acae180911afe185c3668319062e2c4c5ec8bd316e608fc6b083d30c021a446be961111ca277c8d48679097e12ec1d9806f1a59066623a83ff06a60d4404882d70e1a1bfc1a48477033235f468082430f621d4c6c184211636100c58b84e10f862c420ccc0a708ee0ffc1a880910e1a349469087b11a520664aec80e105e6342223bc0910cde1bb223ac0910e0d11ae0528d54888f1c4437f82e687631c3437f8319062e2f445eb83b307622f943ce8a92887f36dc30b8da88843570c6db82c31ac50ffe1a4835304ba095c77983fe8807100c2108b6f17de1a443148bea884318ac31a8b770d222fea201cbed16e62ffc348864117f10ffe04886ec87d3355c0528d7e87a700e495443cb862e0c748df43b586462c82199c319062e4ba418c8317075a0efc58e42f381221b341a98351057a44c41688afd1636215c349886716321efc17943158926478209bc0390dfe1c4c24c8461235a01fc099851481af011c954409181ae1b9437480911aaa36d40528d7c81231ba426986e501ae024436686ff0e260c5c18e83150cbe0ccc01c88f3093211842728601076a04dc69c84bf0cf62374af691ad116a36c46d785152ba64b921dac70d0072126423094f111e60d4c1a882cf0e220d241da8621066a0f2c03f820507a6114c0e3840287a70c6418b83fd16fa34f40528d66879700e437f831b0e260c6418b831d1ae207241e595c704260acc3ac83fe879700e400d807b040a267c4cd846b13490ed6479803925664e6c60f82050392264c1718998866b35040528d6a866734dc6b080a51b290c5637f86e501221c440f282e78c2623ca06bc6e50122134c06b952d0e221bfc38988f30932184c1028dcf00fe479c28a40d7a7aa4ac424c96228123024406b8199833233ec0528d008333029c0548d2c81c3090c11f8d0881af234c1a986ff0e260d5406b40918dfe0d4c389835501221ba46b180a31a72234c06bd5bb008247b402f85152a1502463748d0a80df35846ba81991acd016e0c7935680a30cd402d83e707d20df4028955301220384918405180b6113c0378051039248f41f383e907d60df4a8e813b01c2) (ReplayFast.packedGroup 6 0x12ec9ba87790bc6100ea2388dc87ff197c1408b6a87fb165c2c9859b26010fb632c86cf09164aea1f4c50d11a10f9647985f72ad90f4e33d88db109244221e5c8491122192caa443b18c2e00c40298455275a0b0c330827b03b2216caa691ff26b2212444885b50c9611ba1cdc4990fcd0d461b89476869303142a387d113fa0d141bb433588464c4a199c42b26f10c76215929c86371c8c1df832685e700dc03c412386de21bc43587f51106232409142e78866580408642d7829a0e6a088c111149d0b461f2942e84db504493e869a84d71a8436a87a324fa324c67586350c7233cc8e68b668417179410542458cc2131445140d78daa4052048c0910022038406b803b04d619cc24c891309ce476c23084c109a213ec38683510f6e004427585df06aa1c4c29283530e22189437f8349079604cc0ad818b038e1d4c3cc807f049e365c13682d11bc637dc6ea8245215d0b4625e855d0b0622bc45c8811011e001401887ed0cc23682136c0111bca3134700426b80761264230801109d61bfc38985f50a29082e24695ae81af024407080110e221bfc1a9834906aa0c743a989130c42017c06b848909ce050431884b10416096a06bc35306aa0044489805f0e221884386835106360c7406b921f082612c4042947f09d2177c2f987b30d8a09ac6bf8d011ad6357c6bc8d751b0635bc2af95ae84d7028c6888d191a2a346cb078d04848b378c28c8df281af1c441a986210dfe0d243a98011008e096c06b826c836b18bc63940e181c2091406b84931a820d546a38349093212241a983511a5a017c0da8d4d243e0214699960f04d6354206bc49906a60d24023845b04b6035a135c0111f5d06d60708245092635041aa87130a4a351c38883530c420044386835112ce354428c8931181a355c3db81b517022bc457986a515dd0916070801109ce13446a883550e2614a448983530e2220743128d571a8244a46a340e18dfe1c4c02095bb01c24e5446993fd0126091413585970a2909ae008835306aa13ac24c805e848b1c4437f861308cd03860088912812302446ca80110e221c341a98355008e0384685936304d61c1c33682451a72020cadd805f099e124ca85847f21f6138c2e0938c84d7134c0488d9501c20d4c023801106a20b3c48980110e220d4c18d8355063a188402f84130d8d09160518d6281c302446ca8ef31b6a1264008919b06a60d4416780111b6e1c1c21086cf24c210fc5fe4091848a0384048870724c102461228db71b521314070809104de004418c831d1ac6014c24c84e728f213446d881d923fe06740d181591b15091607080110ce104de3dd960118cd03861a981e50692095404880110e221bfc38983552bb6038430986950d1604dc249920908ae36ac3a985251b522d3c26d85bb0e96263c5b18b51087e146436285c31b6104de37f87110c2619bc1a9834904aa342c0088319062e04dc0a087070d4236ac2488b1f16462cf45a08b3f0e461d7c1d987cd0dc61e0446088f0826f1bfca7140e186a607941a4825500221bfc06b87531671035e00887110dfe0d4c1a484930ea602b6310862681230d240f2835304ae024405680110dfe0d2424c8753028102b6008871106a61c1c31084d3142102460f291dd1a72572c1a4835304ae004438895db01222c1448986208123004458386ff069218bc3a98b088023035c04880ad002209bc88f95ca81af02b4048801101ae0a0c6da40d7815a021c008828f2b9102b605680d7026e0244008826f06a60d2413b8d3901c2365209bc091002209bc1a983491b3e3554070c26b2a5a097206bc0ad002204dc13980e101ae34f209bc0911a7202546ca40e1815a035cae08d3681af0d2437f875306a21b94048801104de0d4c168952d04ba02546d08da301c20af458b874b1b3502b60568091002209c413c8da4815b02b4a8a8091002209c469c40ad8122004405682711b6902b613e8010812300443758137012202b413e8d54815b0044375809103ca0a4cac54091826e1bac008826f015a355413f8091031102b606b80ad002209bc375809081af04dc008826f06320c5c122826b060e0ff414180d684d70c6c18b80470425091609b8011050634da09bd35500210246227809081af0a0469e40ad8e1a1bfc375879681231c3437f8319062e0ff41fd81930f29004600887110dfe035c375809123f20b9a048c0d701220044383926106921bfc3a983510e1a1ec4375813705f20c140568d7d1c0e376430b82c317be300c3e28bfe815b004406b86ff0dd61c44173826b026e0044181830501ae024438383490dfe1d4c375806105b61c340f2829907a61e5c24c82d7048a1dec0568c4518c618d462c42458e1a1c4c1618d68815b0ccc21a8221015a091442a881a85af0b0c6c1426b826e19640088303060a0be406b80910e0e498438686eb0d9a1bfc18b84472b2600e414c83d30f2e180424c82f308c212fc33d88d710ae2274b088ddf1b7a1dec13583b1074e2f5206bc335026e0044048870d0dfe0d441a48319062e1bac3d8875307d2011c16b80d70c020bcc1f68d011a520ffc17c83050532343c3cb877b05862f945ea83a717b90ffe09b83ff00210bce1a486ff0ea60d4438680910f621c1c09b80111a5a356c17983ffa9e60bf418382c316da2dec3e28b7685e704dc2668d5b06a2)))) (q (q (ReplayFast.packedGroup 6 0x398414186cd1cb60114230950b260612242708e590c02469c3c7867911ae14c4044872f0f2914c62f38e648113223472d8ca1011253d471340898a5e14c466c808914b11e3e3bc8e648c37341c68285f50c36394c3c886cd0a1e37144c4878f1cb2397c7308455098612fc149865f28a11e46287946e8f1f17d4484850f23de182c1c693390aca4eaa30dcd051a0e17d4306c90923de4d0448045a58a1e500a17dc7890f1e4e4c307850b05f6186a05acd071a0a113c14c92351c8602d43b485130f290ec66698cd50fa2313a0aec74b2812031443f4147a38e1d04233412b8f3a05740b580c1010e056c0a382cb1cba04ac82b844f0b4a074c09c849909d61ba4960860d2bda0ec22d2c16b028e057409590570f3a39742f984992ac2183433983b1a10641e46c98d9111e600ec10e862b06b241bc29382638a32122c639412b82d6051c0ae812a828f05740a38263014a3dea131c14704c605743ce816902b6024472d9055137212fc4988d8f20c23dec836907f099a57b424c907b0f220ec4824414782ba1e74060815b0b4a051c71380c111a225dc47885f5089e49b40e79465138e04ea468c5f50f1623440528e55089e49b40e79465027658941a589c70f62158c26889911ae2174a468c93111e116960ae89b904c617d40b495e90b4a1a8446889111eee3dfc7bc926d0a32122c30b88f30932041c48ad53318dd24464b795e913723de425f8f7f1eea4f341479401111d2346479860102b60574af485a50bea12648d684ad128a26e4350956124fa234413184bf011615aa468d071129641da2d2c15d02d2056c2d289b90bea24c48349075211a49b42458519093204e408392c118e61d2c84a45a5893217d427591ad095a134c4a2884f20d1098e0ae816902b6234413189150b4a06244b59091126224424b5c9b920e617d435080a520b649b447995ed093254cc8458107225116962fa92e30b4a1e4c8d99069021a1d2c05286d500e21baca958cd30bca128a2d2c5f525c625dc4a285a5095a159c8de87410f5e25ac052905c92d725ac4a580a520bd25ae0529058922b098c0ae85f50f3a03040ad8d05028e341c7308793232225149e18e5f095a12d42598567122a1b9473287410f5e398c4a5c5e52a75245627186890d2d2446052905a84c723440ae816902b6098a478c8611ca9098e83e85f504c612b44a2879320c1098e8de826291a305a40ae879d1eee056c7138f810f26251425692f2914b1d2ca04479d82ba1e740518f7a91471e8c26488678c2e562438b4791a682011c98d84610c12141c99087908f3b028c3ce47918f22251242ac7470e8a11fa40ac81523911e76054811d0f3a05740b480c102b6219c42a487f8e9617942ab48678bea01847bb8f75089e24c40e981cf28ca3e0c09d8dc7138e3dcc303899108ae0caa42ad6251ef1213e3c986ec905f15942b394050d2d1e760ae816b14c91dd666d8cdd0fa231523b3c6e728c51d9699092fe8e23409c0b28fe68e1b032419447078d1e1cbca4494f10f2a163c4a5895e8dc71d9c3b286c789be12e2352c6a5171e1ee45c646a58f8a1efc5e5464b979e2e443e88bcc85cb08fc1724645a85636e231ac4690c2e54cc674462b899e125caf8461b854e2c3a2eec55d0ef24f5a2e1c733067516d6a4492d88b5b157426494488b53198c37287268b4322c443a94530b0d164e2ae94ac844f089c08c456b80a60fb2113d1ed2156089c4698ff30a0615ac734940f27aa57547c4818902b6411425d855f0166160c45788312bda4a34251456b90fe47b485588d31fe6140c25d804126ae3cb40ad90450abe092441288b3044e160a124c0b3049108ae25d8779273a4b9208cc1191d1623cc01d84990ce63eac2309123088a133488880530ad60624779939521523c9c018822b0c2e09bc16193ad2442216c42488910c9646222b5c1191d163eac24c88f30ce600ec23084452222448c2b58f2727fa4714854826f05864d4442c88e52c2115ae08c8e8b0ce6448c32c866f093223cc01d8461088a444422a8fab099a13ec6e08dbf097e0874af68449094604343d1859309d615aca9991a70c2e1ebc9268cd118b61f5c67745938bbe17d488e897d292504667d5804b0b42448c2c98f270082234c9fe9395238a403caf1809321520624137802b222211541208603023202cc0bc90608b43028c793804127fa4e548e290a9031209bc9a8885711ae47b488e801f0219164e339898a8af713ec417456b91e64d1c8888601099a0b0c2b58a4703120a74115456b8cc2185c244810d01e61b540c486af097e0a0c1e5d43911c908ae37584cd0d420b0c0518e8b0456284c8549111006209ec9d6861710b60f2c910422b8dd64d1c01c824f06220c2c888841f04560b641a6822f276908ae09984c708d215ac24c88f323b657b4179911d094608ac25e92090af603cc8ce90a90762448a2bdd5ed094623cc0528071049e19cc8d39201224604343d786170f4625f4677456b82665272222c03b27d90e5e3af807484ab08a412a40b5865e0114a4180f1161e260c05c80b5266655fc222839707f514a659994fc89b713442b584b888f3124c07944778e96324223ac5e5282911ae678948929e111366e493b326d9017602e861b0905111e37286c8887f185c15e9220886b185c15e9216884354dc8da44138aba) (q (ReplayFast.packedGroup 6 0x101418d946d0a2a477422e870509de13cc2788c7502a601b407f8161034a508c5f8809b1d9d06961c381012b8e04ea07fc0ff173a2ab404589f3034e069428c809b1dea2fc494294232a31018e8ef8c97188e0bd45ce831305e20d94442886d06ce220c41e924311fe0dec8d089230182062c556808b02ea05c404c8c6b0afe32641ef8c23027a2bb40df8a4507161f6c031868f1925026662383710d0229140e58131012f31a463a4063973a0c4c1b2892306f6221443683672342062c556808b012e2e741898365110a21b41b3809900c609f43a58f5881333c243a5809886cf0794104837318250c6e2bb85990b2a2ab4635808b0e3a05d4386831a86cb0d043e88c990e5e17d41b8834108721f6c3e8840919263264611868f24490c4e1e1831319310c6e60980c112450b463b48c22829b0ea41e08c23155a053421382d086270e941dd8c13041227fa17ac2f1188e0c6c64982f5192e13ac1c483650faa0c4a1b2d28919320d941a0888510da48f460983750e460d9c390841686cb0e241d283bf0e5a304a17ac31b19260bc427582f50c76321c31782050e5e1a549778c8e85eb311c64987db06e2326438c85bb05ea2fc4229863b110a321c43688ff040a18bc64785f7045a187c90484d72866184c39a873718d6304c1df874886370bc46238303063631fc1b28c970fba16ea1b2c31b18fe0c0c1788c47251232643eb85ba8637311c18d836706e2304c91e8c9686370c0c1788c470636304c23d8c99247a325c3e885ba86370c6c391871f19324a2464b431b86060bc4623831b06ca32623a4c38b082f1c34522836f838a2ab21b2c5bb0fa2477c64b431b8d260c6c1d283f907c62ab46118409082d0c6e3cd80710b320ef455642f1988e0bb417182f105d22d0c5f88c93173a0d9418d891118fe0dbc1c48c970fa2326434987490bea1e6a3a4cc4705d22e741768b4305c62fc41788c9306ca0c6c21b891118fe0dbc1bd8c13070e29141c48c970e3e1f4464c86930e9221bc3fa82db07f22ab40e580c3026231d46348c6b01da151c092806101520964aa98ee28e934aac1948c6b01861654af28aac88f70fd4a2e436f988e0bc464982ed16860b8c5f882e9173a0d9418d822905b6095c1028c8723be325c3e88c990d261bb435e8629191d0d961b2874886370dbc442886d188e0b8c5f882ed168608a41748b9d05b65864114825703ca080c609847b0636308c2de8c9888f70e9c23d8c972512326412b81e506351d5e1d283f307ea2ab41cb8c9888f70dcc0f2825686df311c1718bf105da2d0c11482e9173a0bc464982db06de0e1c23d874986ce304c10192f886df311c1718bf105da2d0c11482e9173a0b6c522836f08f711ec6118425059d11ee204843d074a0e9c1d68c1328ba326216bc3e105ad114e171840b08810dd63ab8c6a86274a4c64c41ed8406549a07ec3810602114a07dcb9d06ea1d24324894b19260c146238637191e03ec07e87d10fba32640f38c7e81fb321c2fb8745192600444f9822301fa1cbc0f38c7f11f6153429a8c6b148a31d42778d7108f656c20f3cc870e5e2e74649869113e60b2207ecb9d19260c146238c99077e043207dc74905b6252c6438375173a19246498305188e0be45f8840b0c6e323c2fb86910e3e0c4c39d89f5074a0a64309961f0dfa1cd464c8c6b0fa223ec1c5822312d631fc522852f110a22044418c7510da0d1c41588c10a460c9c19485c903da079c2818aed07aa03f407d44178872221443683290e1a030463585950f590b26371879681f7219420b809b0ff20b2407d8aea905703d4081882b0ff125c629e896f8a2a13bc63a496b881610ea4a5c643192d1cb63968203067120ae20b8aec8e233ec4a3a406d80da04ac38843e78e3e20aa1bcc37907ce114a4a3c12d00a124463eb87dd05da326464b9289168508d636282350d9124062fe802691e3013408e806a918b536c898479d9eae02948854415882a23123c7c03b08c1192e05291048c371a94325431d895a1392044c7a3192d013e0ad812b1c7a186c02780891cca398472d8e5d097a1de42f396270e961b6c669865f242a28842f988d72456397ca568e26816b08a418e4089809e056c0958e3d0c3639740b78e571a0e3414044860f05f60a9c34f4089825638f40278e5b02b6186c72e816f1cae394c044878f1caa3994b13874b01691e3e50a844f2ad20a841869609039d0226729812b1c7a013c72d815b0c3639740b78e570be63994b138e5f0e9602242498e590a3202d472a844f05421e3c0458ba88f1f041c88781ca816b0b6c370823f04b22d92044c0451a0e341423084630a26142c9e094050f121a6c15088f0809f04ac71e8e5b008a056c30d8e5d02de395c02786eb1caa3994b1385e70e9602247298259050e08fc5848b550d22251a044ce5b1cca1d2cb1386eb1caa03cc15384e104ea2eca027c12b1c7a056c30d8e5d02de395c0278e5311e2186c05a404f82b604ac71e861b1cba398414186cd008a12f404484fb009e17cc2708e651cbe118c3bc85dd0c024e72027ce6102b604ac71e861b1cba1e3c0958e3d0112144c0f2815b0c3639747308e5b008a1e7423184dd0c06013c2988cc911a352243ca479d9cb6115c71380a51caa1ba43038e63234e1d047328e5f0f5e252a044c1e502b604ac71e861b1cba) (ReplayFast.packedGroup 6 0x16640368dcd18260e9c611876900ea321c933863b192501d634a932480db325c62383a5007a018c64c8599013229140368c23074e304c399847b168606ec57680f700ea0304072837718d501d619f820f00f501b61d280631932166404c83190ed25304576806d182611ec03a8b4281331f6c3cd8693192501b60318c99074a01b41c5822318d614f48fd873118ea25c43a384ef175901b648187f506d24e0c6354063874a0dc43e883c5077e0eb45568c131846018c522807516860dec0f6820301ca0ce463586f9071651ac4818aed0fea01b203ac3a506e2190c6438737041e0cfc0728c6b0716240c48287f50fee01d45f880db15da01b607b806c80eb102c16f844080c70df406e941d03da038c643403d992e311c04c8c1300c60df403a8b9d007a0e94a0e8c8701ce32641e28aad01ba4a9c07140e786fa0e94a0e8c8708f6038e3218b42807b01d45ce80991826018c1be8c97007a11ec1fa8b43283a01ee3218c86807b01d45ce8c970132304c01e88fd1182311c63f87dd19321c6408683db07e6308c556857d07a901d60318c970132304c01e89050fee311c63f87dd00f60f0c1e08c991b9a2ab2031c063168631fc6238a45192e153404c8c13007a24143fb89030fea1f741b882ed00e9036e2de82d719320f14556407588820d1491f406398fe311c5228c970132304c01e89050fee240c3fa87dd06f601d41018b9d00c601ee174834080c70dc41d283c30782018c64c8aad15da1ccc07b806d067501d604c8c1306f631fc6238a45192e153401e89050fee240c3fa87dd06e201d41d2833706720cc439c8c9918d615e4a0185fe80eb10f41a088c908160b6c0948bf100c2095201ecc4718fe1f741b889f311f631ac01e8a450a9a1d3c38c871b1932321c03a8b4312460dec10480c101b6039c1988821074a096c12b806105b60494919834080eb0dc43a7871b190e1c6464c86f10e720c5c39d86490c6e324c64787452c4217dc5f8961f06da083c07c8b9d18ea13bc13082d10e2900f6623837118fe1f7447d8c6b13e60df434083c901c600f45a1864300f6321c5ce82010422040403a8643190e0dc43a786490e3218dc6498c99191e0f7cb108c2304c22fc204ccc97188e31fc3ee837101fe026447d8c6a8133325c63f8c470fba03fc111853518ea1d1c0778a45013213bc9028d7109aa0bc4093814d807a2d0a093cc970e3e0dc44f9894b0c9218dc6438c93191e1cd42fb80112c421c545f8856d12d62214436832703ca257c25c40ff992e311c63f80990fba24143fb82f1068103be04c871f0fba0dc42a682c111fa240c482886b0fea1fdc19383411192079416d812900c208f412c8b4281331f741b883bb077a0efc1d38b9d155a326461185bd17e2026448287f708a5037e2cd91fa81330b0447d8223148a31ac29a80df0b361cc44b7407b91f6190c6358c87041e1a0203ac535027631d403d80591ae100f61788091188e27cc17a8b9d23be325c1b8803d18fe1f7404c8c1300ea2ab40e981cf07820d0444288ff11f631ac34080e3041207e41038c870e361d3c29a8629034a31d464791d10366279a04cc7dd06e227cc38f83bb0682221443688ff0e4a0ca447d82c10e9e321c0608c6b148a14d439a8c750e8e13bc90792051ae21454aaa844480eb477c64b8c47007a31fc3ee82f5173a01d46e680dd1932248c1e18c87021a19d41ee80ef184501d68ef8c97188e00f463f87dd06e20bd45ce82f1148a07442a680630682043444283f711fe0bbc64c40638786053464c403da3be325c17a8b9d05e2311c0318c87007a07140dd8a4515da01d41d283bb07520f0c6098c2319320dec399833b02ee4a8203ac0f7081a0dc421c888510da490c3928c1306f601b403a90b319320fdc2e140758a8e31ac39c859712e101b606080e5024e151c635403d807a018c62391df192e0dc417a8b9d05e2024455683c1011601b41a084390fb61f441a2840b081a10246498c9917e22bb461182fd037e01c452283df18261d2c1f3406d8782079464389f3110a2204443886d10ee218c3928297182619bc33a837b03f2081c64c85db29e21c043ad87691846098403a8bf115da08a4199403da3be325c0318c870e360bd45ce82f1188e00f4609806d0e721ccc6358c990fa20f0c33a8341110a220c47f88c107161e14522857f06dd01b601e8c1306f6477c64b82f5173a0bc46238339067a0e94060818b155a022c0368c2307be32643e88341110a220c921883d013205d42bf8c6a80db0bd45ce803d18260dec19c833d03162ab404580c1074a477c64b8063190e311c1b882f1081210e44428883248620f404c817118d604f457681bf148a151c092862900c2323c116825a807b018c6438c4723be325c1b882f5173a0bc41dd872503de21ac441834108721f6c205840d19262fc457682fd037606fc5568a450116030c781803d1fe1018e62391df192e0dc417a8b9d05e20c4c1b2888510da23fc1b3806318261c7c19480c100da07140dd8a4515da4aac63587350b2e51b44b8874f21661f6c64c961f192501b662391df192e0bc417a8b9d062601b403881190e960432036cc4700c6304c8ef8c970e3e0dc417882f5173a0c4c1b2888510da0ca455680c3148a06fc576840d070e03246358735011603041b38883107a2204420809113e6))) (q (ReplayFast.packedGroup 6 0x13d4290445d8e9627ba229c045120d111e40a85a2888302cc0af80d2887b0a84a574145828a06742eb443b93be22c43bf81f902da56fa21cc16f2ab91076b0a8c90882f158c26c92952609103630b83c6881743fc04a909c8813014c20284078fde12a4a94440582be02cc0ec838f0fd620d48e743ff82f24ee2094c4d902510fde3bf810c81a3000c06843f3867e2a6a111c03304450566085815887cf089c03843e389f60bb21f0c0b72242446a1efc2bd28310f4614283230efa0f421edc6e707b50f764049578878f014c1e343db85421e24a3142fb854e0bec34e43d9a91215d21ead1d50ca10f362e7836e878f0b0c330806c878b09cc15e866127310146028935a878709e49a843c18c060fb21dfc8f511ad07ce2b0960c801f003c253959f03e50ef63b983a08777129494c43ab80660c8c0ba43a98c0244221ccc2792b1d0e5e211946087174c7c17743898c1e1a7a097c16f11ed01460978050845b08b49044387904a49ea1bed36914610dde39c925286eb234c79f43738e6a4c2203ec94924c223cc12a89a3240a01f206accb70f8a32e2067c0cf01aa31442998c4a81ab152429c8c48819f310c61e85351875000606a8001019d08de21495d710e108c61188237004d0dc6216957a86df4c4c7d887b286db256c59c4369805e04ac047436788aa157499d419983320d421b2c8f300f6095211cc05704710d4625f86a68693133c24984812bd611fa1a2c55d21c10d061a090ff0dae45ca1a0c6dd0d9e440219cc3f924cd0cde0528e7c866702a40518f9c8663029c78c43278152028c7b0431b8ed210741ec839c86331a3c376425d869e0d7412e43178a4a043c2ec4313835e1762110c033044108460b3821085eb12cc511420f852a083a178c42d0d810bbe139939e85db12ec2ee42e789760ffa122c45504890b7e2478ac085af12ec97242d189324a8a164c3c3078d080e3e4820283fb00bc0fe42c182563fa214bc4d327e1098608c90da84ab12643c7405d89ae0172128c4232425088e13c95aa84430a446b6421190ae0e62107c02f28e1083625e9164840f00bc9fb42038d9a317a100d61b23b907f614a947283f312ec94b41f788aa4b4a0f7d51b13b907b614281f683cf107ca6e41dd8ec649320dfc42f2425069e1a691e4834b002c0f841958abe27820bac38f03b20f3417682e303e207744224171831e024a0a6c0a90b7504c69db93ff20d504a62b6866a824f09f4948412583fa08340134123a816154a081c251294d03fe5ca8b930a6a2e6a07dc1692a8903e637e959681ef06c495740ef8cc6134c22340e79c4203960538f2081c71c5c79b40dd814e3c6a06dc4d3019308d490486c481873d9438b8f6e816b02d40618bb70f822eca061c7c70fb22f3205acbc717921f0c5d84099814a4c5a04bc43729fd01d605484b680e70c0403f406d898a461a031cc9700da304c38f807300c609bc623837100ea0f841fc8c2319321d7c3e8814d1296192431b8c871926323c06e9621110a220c5f8886d11fe2304110832718321e0407d85770cde079430182b1190e06546e7807ba8da4d9a03acc9700e6018c01e8c4700f6311c03a859924cd01ee03d8c9680db01cc031803d188e325c1f9806d00f7324c04c82e680db0fcc036807599321f44086407380c600f464b8c4700ea326404b8c1300e6324c17386490c7618bc5a18c87191e0dec1048737045a17dc12b82a10c2501ce3e88719155a0dc405a874f00e629141a4853d18d631d46348aed06a2220443b839718460f6c08640738e320df40618c870e6e083c34880732342184c340890b07b61c3c6358877184601ec3ab8aec8187190c3148b43191e0c0c1168a72816b1f445568371120a1fdca3b8aed01921f441b889050fee51dc57689030fea0d2421e834118d610246348c2318ea0f6c09880c103da0bb45a14073841e0df434091a118d60f6c2bf80731845025e64b803d00c62ab403a8c9901c6324c0088c470fa21c641b880c315da025c64380b510d6220c06e8b430606081406d80e5263a2914030812281cb0e1c97c8bf105c625aa06ec3710c6e323cb108bf105be25aa05ac70d064e0ca463581e50182039204bcc97188e1f4438c803d06e2252c3148b43191e1d14116809701ba088a04bc7d10e320dc406d832910d6220c05a8a45069214f404b8c6a816b040c1c38363016a101c5f882e30875030e64b803d00c62ab403a8c9901c6324c62387d10e320dc41a8888510da1c34193832918d6079406080c3148a0394643894b0c522d0c6478303070e556a072c9f30e6a1a444af861328da163436340e38c92053206ec8fd10d60ca406dc0c3019306fc5224075992e01d464980998c7602643978c868133192431d862f1686321c64782050d2a4bba03ac03d13e61a4c03a8c6b0dc653c203acc97188e00f4031806d18261c7c55683710e1a21ac441807507c6308c204869306e227cc21c82db05c61bb45f884df0d7a1c1c6478629190d01ee2a3852f148a31d42e4918080eb325c623803d00c601b4609871f06e21c34437883f01921a4c366826f24ce079c2bb894b16860c0c0ba8087056501b634989f30e660fd41644063988e325c1d28063193201b455683ab077a308c60987690e6601d49278c9280eb0ef4609847b0c922d0a036cc97188e00f40318c99074a) (q (ReplayFast.packedGroup 6 0x29c68f9928a94df028c7a84a6d8ef20fda52ccf0723ba24e402d826f14b2411a535d3c10d79298e531907481bf522406f920129f929a611d925e94cf0d6c1d14a6584824dba531c3bb223129661dd90a694ab4e4c3078dba94a3157c33095a904f2217c2528850949f0a041dd4a45898a09c2518c23f0c0600cc9b8892d1a69288e9a588072af11b9e3be86e6943b02cc50dd06b27fe4a320f6c0b303d928463bd877d21fd283e8f188ae941b13bc2ce4a05864605a40654403893a566a0fcc77f080607e24ffc55f1df527f6143913693ef467c79849f389160f1a3c4c7890d3527863a58f4293bb0ba43f24883a58a48f48ef91c727b914ee3a5860319c501be11f806e8a73220c29d853893b3180c9ba49a58ef21dec7d6498b82d61de47988207101a12a4a5547d3a696235c95f417f8f3605fc3ca44f79ef60eec7d54481890254fc27b472188aa131c3e941ed89161b7430181ed047e1c844228847111a233ca7a852f0ca9261689a888e93071b5c4bec48b081925d615f89738916291a4b8c1af02f6073a485c133121525be2af855d20e125ae059912c8f4f16844049456890b00ec24a87a712ea016430584850a29257ea99861d28da119a4adc6170a3232f24a5c031050e023a49ec89712472064a704911852644da485c18b03a5241614191369207130c029865f06cd23fe367913891fb130ca0f8dc886a70d541a98c9c91f70454a3346478dee191a47bcea1021a399422a87d291e3180c71448eb8c061a9a464cc7914aa153c66948c180be009a34fc69f04910e5601d8dcf28da0df20d6c6fd2c5105560d6839502a901763d3897523ba4ad402e84448a7314e452e405d840a0172443d45b27992216904822d022d20ee41d8896844305a4110488398e229442a78cc091031804af048778bee4d9a436cb3306e521ae9f9858890cf04cc2ed486385b6024414e934110c51fd625e87f490cb510c90d48638c1e15e49df484192ea11143d3483f8c161a5a41ec60f234120ae66b92cd24fa52441d847ef90561fbc775482b82563d340b08efe8edb50443d7876d097120869a485b8902b22c448e46b18cc21ac489847f991f20c3a3fbc66105864eb4358d5370d611fd6018829124751f6626681a32976557c050463f962a18fc3ec87dd0f9633ca3ecc63f162a31843e18c5c8f8f04248f5415782f6055a0aac17b02a91f166208c910f8a324a1d7c3af0fb21f1c56c47efa06605947f645a38b3a071c2d14389853a0e223b9c77323fa021425c47998e824e4a3c7c78f0f3204ac80e46efa58e1bba1e6c4ad07991fae25695b68b930a342e44613810e184a3eac6d724c904be25d812e877712ec1dd47d389764a6221fc4c510cd10d613b843484e309c421f47d1898a1f4a10ad1c7042910e625e84388afb12ec2be42fbab820bea1b9c74706e509ce24687d0846f27c411b40b18d4202c20bac27302e918d6350863484d7169c13544358da610d221fc6d7087d1f4e22a90668fa300ac478444588ae11121f2c3e524c11f3626691fe8f5b071403f47998f1e05940958fe48f1b1bec384879889ab1eb426a878c8f7f068c77a47ad89aa534a3c7cf351dc2058477a478d82a20b2a01ec03d0f1a4ea4aa0478d98fe31f43dc8c7a859f227c2a841e783ce0b3a10ad23d23be08523baccd30eea335217bc2f71e0204ac7f747758f72335a27bc4f7004d1bbe9ef86ef23f90ec61d8877519b21f6c62947758faa1f4c3e68c50839b073450781d28d9327dc5058547127919ae3ba93a919b21efc62842cf846a0b3c364442f885e10ac364463f962a47d466987c5189d0b26164866a875f2afc3e08ac285930b2432493da85932b4c31f8ac884071e345be82c9181e0ebc61041378f7604dc67a82030f9a31923c6c43318162df23b9c77307391e162dd874b21e51e069ef86ef07390eb63eb83ad02191d5e3ab8b2c8ebf01c41918f608eb710bca30475796ae1efc5ac474f9136145c2dc47498062140c1104745982e3c92145c27b1f120a2c7c3473b8c2a194a0d2c32302d2069202ec49527364ad402e91b0879f0aec197c38f079d04b6021832f031604b4a684737859a1124186414382c609fc0a143cf84e6059c1e7940d10f10eae0af83aa8e5b05bcaa291c126d91c9613d8b9a8deb05bc0b28f768a03271c0e844fd8a0213f437a4387867e1ce430594f684430c8c07d8221070e202a391c12b165e3d8a390c033064607b4ac880d28e371d2c38d471d891604c238dc51918e5101e25e855f02ca54121d5c271075506960d280d2880b00cc0ec838f04f2101405984068e330e3c9a74409806602cc1c781d904f2102238ac33f0e721e342d142eb85d627ba386c1110a4d1c1e0d988ea8e0b122cb0746f19d0e41aa373c5e7246d02e605c80b70ae91b8e3b187988d8302144ec46bd810a501c25c469fa7a24dea33ad3cb00e119ae53f8a7b0c762a02328c3572412276a31bc663054e46622e1c085016e0b6c048804705320cbc2e193e30c125212309c04f02ca25ca2ffc165009d1776127925e8bb70cbc0c594d28b9f08c431245c98ef64c2a2e1c17f24aa474a17dd3930a26142c9e0860f05f516667068dc91dcd165e0858a488b2b157c778457fa682011c23392c3288115f62af933c8af3141c9c944d5802e53e225bc6672841129e330927e88f7) (ReplayFast.packedGroup 6 0x10b63d185ba8817259c163c6cd078d09a6aa493cd1da107960f28269058e43a49ca8f34858f19bc22a82c7272a3e7c802840b00a60104a8a8f2d00e2088c82b42c78d423c6c7678ee51e7e014c50a8617091646247a488930a3222ac1e18e1b023a21fc7a7426983ca09a48f68f331a863b847658f170bea1bac2758863091212647838a9f1c2e4bec025811d048201ac3fe88590e3109a68f681e501221a8430b82c71e323b1c76e8d3b09165524447889710462164402842d1c260474139823b0772011c9c9860f09f6510c068866105860f1c13486cd274110b6af68b7f07850b1e0f286eb058e122450043c384aa1264479873d12290b1e0f286eb2a5617d4a3f84eb095e1bac163831b853a4662163c4990dd612bc91185f507860b1c7608edb1dbe0c6c2cc43c39c323b347848f270e2e0c6e447885907850b1e1638e0b15123b12163d549111e2164163826f26a2552444b8819100a224c455889511da185c2628e111e1a047413985190cc20b0c1e386490d6a146ca7042c7aa9222543f884af0d421a6430084572a66513499c815b058e0c6c36a8a891c450c6e30b9329194a14fc66542c79dde287478641e583ca0b1c18d8639085a3e7c87990ff155e43a2216d3fd085a3a6489d8fb9203a42dc025811d092224e402d824120de20dc889442da7fa01048ee829f1e5a2a04216848f09163a8a31cc6390b6243a231cc0350d4216c49af90f321fa095424c895f0ea916c69fe839589320e5218dcecf1e963cfc79a8f49279a225444988ed117e16c47a742c783ca0b1c8f6831b1c2e3ccc79c8ecb1e6e012c36785f505863cf43d185e50e9620d43ec88e91dea22b49968a068bdb0904301806b1d2219522d8c6590da216fc04d918c86370c6c2aac48f0916386218dc31b1e8642b4766431b8c2e131418d8ed31dd23d4470f9549023a146433083c705862254449889711da22ac40288190d6a09cca7086490a3716c42ab431ba15a382c76880d71dad0bfe71194591e250b1e0f29327058b1a8424c88f32a660b147998f171e6e17d4ab08f3d0f4617943a58c7b199a336c31c87af16aa093c8d342c580c202bc40f88cd103617d416284990bea13ac36684c500760244245861714f2352c7668f191e82196410e84491e8e1e8c35688ef10320b0ca70819d034624b40e742c58d4223cca9982550e7a126430b8c6f18ee1cfcab08c8b0a6a29e42f68ecd1a8a17a43a68a47058a0b1c28d834683cb0bfcaf6831b008247749ab826f02b6079474c90e9228e40749fe829f1e5a00ac85b9113109241ba0f2cfaf0c0e1b34244855503ca4ff420590ad1f3d155630b842d078e3f3a216d0ad1c6651647c7431babda1a8470d8f4b1e6a123c31642ff8d4257a44b3831b05fe57fc8ee42ff8636543424489670bde13442b186a10dda0bfc2aa8f3d156e23e4a3d842d258228b438845558aaa2ac218dcab323da259c35086ed2a1a122436685551c2e3ccc79c8ee11d96012c97d811d0e96133455b831b0f4210a41618ef52656239447388590ffe4a6c0358f070476011c92f81471e4a0e3c5ed45558d9a17bc2688563156e1e8455e86590aaa10fc70c4abd9c3e2aee330843e956f17bc26885632aae174c0d892af0a4a279c07c93ea8aab196430b874b156e42b47058ec10e2e10fc08e889511261e843f888ab0ba6193c32985170aa92ade8568e0b156b51647624ab3a3da3cf4a86848915633d648568ed6955f0b0c4b94aa1907201c253ccf43264e456a508c071142216ea24ac495062124b60be8ef692530b5c086484d8a065692316cecf1e9a42b479a444b8532093c1a6834b08965742238c3591251034e28180d28523140c53c422191761f920d2c45521aa3f7481f84092125034e07d880b104a201c446880f109a05a41918291006208840d280d30c5a11c23a2cf071e661d14770471995423b2a1ccc3c3125a0e620b3c1670e312a8679283c31e0d29468398a51217512562259500888b12548f084451b9d013e0b2816b1542013a556cb330a2a19b427884b895570fbc1594aa985b60aba0f8d59103e12a8e30a91169537226c54d4aa19052391254fc19305421e4c917926d0d02577254dc55d279e1ca254cc2d906b204ecb0144338866072a54bc1b307450dc63a18370950345b484290cb031220e481842dd848e0b724f3c19313210c6e0be85f1035e52344bb831b039d0a0613e8281044d216ea21944c906b198454040cb816600cc191815f251a20d441280d30a8a032a288c605107a4c844f3851090930c8c0ec80b3071e525c42d8825109256cc0654a95848220da549c02d00563fe2547c12b266d2a363a58bf695173b9c7868f41151304746e346439b921464091444785421e4c0c984468aab180432194e709f61552543c1af24dd2a0e149829521611ed68f987b4906f02cc0af8323222912960b2855f094912ae46b921488db0a4c798414588aa157c32c84ab106e07dc472888f0c2e438423686ad000e145c3d0814495030b0c8c646139cc2157c3094a7f84f644da309c5771c3e06247308613094b198413f838f094a2e9a53ec77724290eee2518eb50776397a53dc3c3094529e6141898a94ef22dc46f82e694d7026c359483d808a4c0ca4f883d01e11dce13783fa8ee3182c535439d873a1dc43b94a758a16148a539d1cb26a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4264821871d213d1ace15b86f307ca1a8424c88f32a66192405290988bf717ec43d86b305b602442b4815512cd2456149860306a2235c42b935090f724d42fdc577026a245435982db012217ea1e0c053097e0a4c1e045fb8326113c1f2803b0bf617d424c88f304aa57a44b3926d039e51948d6837d09d618040d68357084e1a0405f84b10d9a0fec43d826f009226d4058d021016240da4dac4bf06a20fb446b901f204a227441a45fb8326113c1f2803b0d4204ac2fa849911e649b4a3291ad06fa54cc0d692c5017e12c42fd95c709f1245648a82db012215dc09a89b90bea1a8424c88f304aa57a4496956109d613ec39e859b02b628ec37581c312ce469c1ab87af019e043408a89b5207602c481249b580625614849815f22f5245616d80910aee04d448a8569126a05542fa8a9f12cf00ec24c837d0e06087248ac915089e064c2fa8a9f24da51940e789b90076126447995e9235a0df444281ad238e290c25885fb017e0d5cae384f902563fd40588ffa927b1cf4894493582fa24b21e3c6d5078d245648a892d8bea1264479831d09d6251492687092c3d24564dc85f50d4200ec24c88f304aa57a427595610a0e166c29086eb14760df48d381c30e061ebc10e80cf06ae434c05890be91df0a54abb48e99cf62abc7414223a042088c83948e7955e39aa241c93d0e31004e26784832c3a004ca8546398916185c31c474589161d1438c48cd9c3a1a8413682150902388a291c4cf09264c6c02383492a161824277852306ba187ca6a4203a5ba04dc101810c915b26d44db8537126921b645d87e28c6b1b543a5863486630cc470c48498586538241bc4932a1905662148158903f122c2488e16858b00b416247cd9c3e388c8c486030e961d123aac6cf1c3d1d3663884df18d91d1644a87f126511c6624595488d671bac15087931a920e6a324c61709162e62316d1291e1914ce5498ff92192089c825811d02bd033e01e866b019e14cc3eb87cb198517567228e5910723a222dfce711cda39aca918e768aab07643e6437586ea175228dc5f5128a06fc12881ce82bf02cc0af8cbf27a24a3224bc5f10ac605f405d81af070511f608e8a9488bb17943d1882a84d33c5c0538e16826b04d413484970d42234c79f93a31c3612442678349008a124ca8586072a7e3d3cb13961d08ba11f224bc1351b8a09a2240c6d5267d10d666d8a0b0ed9102e78a8f1e878b19247814269826a1a84b128269073f244c008838680b3020c267803500b2125caea848087170c44538830c870f0c541a480412a1609c6a36886c84d304d4b128ee51e7e1a841a484930c0e3d2403e88e31e9e1e8c70d874b09220474aa18c96839b02142b48685140d05d6214839f25b504d609a8175039a234c1e241cd85b61a840cb818d0bea09c41348f331d963cf4053874b1c2e04cc9088da7039a3cdc966953c839b17d42b184d112ce46444bb81cd259e1a12134c26904e10dd60df85d284d313140cb86d70c2e0dd47668ed709161d2c1c582691da222543d185e511da22ec3f182e30d650dd630b86d7032e4b7c21a4271832e09c476580a725be385a138c5f5032e1a8430b82711a5a34c43a6860d0e3109c60cb92df0e7d04d609a817506ea234c78d8ecf1e6a09c450a8f491e9e0d0624580532312224c45f889511da185c26686d50f4629ac2df4271826a05d44698f3506ea122c350862d1e9504d60ba8135032e4b7c3c886eb1e323b1c70985bb1e2e1bac262848b0c2e249420588951e3a23b428d84a904150796256947e826b05d40cb82711e721b3c0c685f51e2e04d47658d431e6602440f291db0a1e2624484860d1c2e12240d68f0700964b04290802d1e7a232c162c74b0bd909c60ba809103ca17d40cb82711da634c4705860d156909c60cb85550c2e143c163946e83cb05d40cb95e9058905d60f28341070e1d1404a82711f72407485b9515014e00cc8898e9906464f54aea815b02ea41ba138c4c5012a1d541388f8e8eab029c15f84c5012a0b6c3aa82711cdd1d5630b86a127aa00d4aea815b106e0b4c245849912be2fb23a2c1e506820e1c1e2c2db0d423b3c79f8f35014e185c2458e1b2bda18e4b024387a3da0e1a1c5c4c523220f14764438787163ccc76580a70bea385caf48ef3093223cc79b84eb063a1a3c4a28f3d2ac2064c2f283870e890e2e350838b1d9a3b0424586170e9a207c705474d9d9a122caf483c30a323b4231cc51907850e2e36b8617071610d62aa83c6871717d415f838b0912122c30384eb063a3b8c7a088f30d1e1d321c5c6170dae0afc2629549112a225c47687f110321acca7087a1033a555c30b86a111e60f0c30085b72b2a4ca21a0c1e50c721d541a08fb9203a01049ab805b014e3cb40ad91131d3241bcaf680b3071645121a0c3411f9e3f0c245843486830b6c3508341014e0afc4248eaf12e63a8a424c61727aa57540ad89f3106f409c83c95ed016646548ac47559d9e3d2c79f89751e6918e60f2875523da18e21c5c38b251918e616d86a11d96029c2fa86391c2d1d568f681e50eaa155439f8e0b1d9a3b0440fc717009a00ac08e824327011d562fa82db0d4218e23a6c945140e056c2e68ef68e331c6439f8e0b28b23b4a39fc0a7057e387c4b98e188e333b14324c0a71c2118e624c85998dda13aa28dc6cd0d5a) (ReplayFast.packedGroup 6 0x1a8c245875506411a8e2458441203d0c9624590b90eaa42fa04ec34b24621a843d784bd1092027406983210f461f1464b87db188d0c86220902481a71334029851906ce31c43518c74813b1a843d7866f0bf6454425e84cd0bf61c6430b903b111e323c6088c3f02d6034c4588325064202742414849897a17ec7fe90bf21a620ce0b586f0900312442458e988f6b028c3da88010dd6244c3f9811f823e3a62400c6a10782244c24983490d9a181c471801326fa20ac40080a3099a3ab407d8eb29057028c75695311d6520062488e6e87831fcc0518e9907823aba3f9c0a31cdd1f3674c8a471d5d1ed63508365108257b424c88f304aa00ec375956112be182c3238b330e7a08743d7844904be1c743aac26b026d1c76894914a84bf45148b8848b0bf5022616d80910196097c0444313899a1c6428c95ac84bf097c3758913026a1c7440f8a1506261a843aa82412c4e038c3e686d50e961e8c5b287b519e51f360228f3d1aba1f346e3960f095a12cc08a8f010d7a241c2b985710d2e55ac9c147cd8bc2157479e91252c1e06749a98f0081c73cdc7aa80e30c2e1b543a593e68eab28542668e171c3a1c642ae85e10a32224c45f85b90f46388a38ec0450dd6244c50a8133093223cc12a9561110a1cf435585390daa1aca355c6b30ad71b5423b425f84be04d2296c55d11ae237444d88b50b7214b417643cd8d9e1d2c355425f808a1c7412f84932a16181c23193670bee004a12fc25f06250bfe2b592d485fb15746e4820b111e3d6425d81f684bf428440f825f05fa15741e6824105fe1b543a5820b1e72180c355d1d725a90f3670f8e170976438217ece1d1e6e51647a8425fa1421a842f984d11f5e1b34b13875504820bfc3a585e716aa282c8f9825f05fa33345fb86ab0136336c57a83cd0e210bfe7ac82ff1e791d5640f87cd1c2d1c7602286a102664e8caf6849911e60954afb896705e60df4ab08601234e221439a873d06b6112400d87af147607bc88684b909be1c72044c13501121d543758313122628543f9855d0bc220042818ee11dda082c7064801903e42844158e171dc23cf40168241023a1d2c035855911562002415c7190a32224c44b88ab100a15443a58e231dda206612082728fe738745458f368eab022406582db01221bac5098a150d42126447982550076257c300860b238e191c599873d043a1ebc224871d8d661b543a581370e8a09ac79b46b39e7a44a47aa45fb8daa1f12044c0cb011117b62ae820a89433cf45748f5482b352a40ac85d8811304d418983650d421284267891309260d24366860709ca238c2ef80130c2a4df404484911c1a387c7118e1d0a0612ec32c858b8e961de43d18a2f0b5902262c5804b0bda3d447ac89e1011117b6120802d0c06299446788d513be201496a806b023a3bb22c5ce232a623872250c81f2142128470b8f391dc24bec367811d0bda1d2c79e44a1a142207c38c8897100a12843aa87cc89430904a2c82731dd10c4e1898a151e1a1bac2508e110b1615741058f128b7f1c642b2c519112622ac83244a19e1a1a8450986391e0d0c4e78785651c221284189458b92263c1a250c4910b163c1c02284a109f6542a2c5c65909761d84574858a86273b6c28185651c223c3c24883131e0e1286267865909761a8424983490c0e13944718f131e1a12842ef89f50ef216b2189c6cf0cb212ec3b0843f15d2156c2af87a115163bbc2f984d10625162e2af8f0d10523bba2b5d24905d9159678783e50cb212ec2668f0700a6122c1b395ed1e19141625e961289ff4684078449da382120e2c5849d0b09110613d89f7275907ae36a874b03d50b1e30b82c687e7029474140cb819615dc09a85f5031a1a84287890925be37144c485a523de0e3499c946f0c025224347855b0aca1b343d78521014616fc26683910e961d1407d8e9a87233af475084bf0ec1076e91e874101d9075e36a80fb8f461fda065c577026a028c2bb8135019603ec0eb80a52c4a047c73d41d7814a399a0d0c0a302931a8472581491ca103ee07d80cb0aee04d405186b30aee04d437585f5142a589408f819f8d423a6c75081498f46179436a882a823f4ebc38c40fb81961acc07d8577026a028c7269625097e0a4c301856b1c8903ee06586b30aee04d42fa9625014603ec0c9844f039e067448a8e9d0586120a07dc5fb03123a746918d1f02d20c8c22a80530e32223c44b8809104620cc07d849d023e39842b4817d0176125ca2685271d6a143428c83f2823f0c8c0b48031016624bc22081490fe61c740d0819f09fe14141c881d703b6047c43945fb8526180cac2835102d2235c2fd8e888e3b00c450246b38aee04d4b1286b30de7028c73546b38e32223c44b880910321c74359952b0683028c73883411ced1ace35986f28e3b17d40c9844f039e067442446f3814638fa359c0a31ce625ec73445fb911a1c62065c577026a17ec06586b281ff4ebcaa440cb8d4217d424c831d09d6032c0c986f2819709ec12a89b92bd21cf435088f32a6612642fa84eb00761c74348868f0c92281c0a380ff014a01c48299001019643aa38ec27b093226e435088f32a66180415b8649014a01c41cc90008d671acc35081930bea126418e84eb0de7213c4a246b38d661bcc2fa849911e6281c34784ea8de726e4af480a51fe2)) (q (ReplayFast.packedGroup 6 0x22bc45987ed019b209400680cc819712f4396407983b6165c075404f8196013c1a08079014a03ea0ebc11114e903ee065804f068201e417f81d7085a2ae41e284cd12261b3407d85ba885b2ae4216853b814639ea216c5e1099a146438c855d112622fc21685b8878b028c73341d780f213343508841093223cc12a803b110a1cf439a87510b760f140eb94eb21d50f1684f912921310bfe17f8313a1fa1a84420849911e6095401d8885127a43a20a5c0a71c3901e609a80790296029c12c814b0d420ee478e84910aba16ec10587a31e2e124c1a488e31685052e3508e1d1c2615742f082bf0dae388c3d183131c2e124c1a480130a2e2a8a007c005001d01e61e284cd0d42210424c88f304aa54cc39e853b057e1acc36c80791e6e1e8c35840798d42210424c88f32a66095439e853b026a00ec101814b0d661d0430287350c5a1a0cb0f84df00f204cc12f407980762ccc28a87af09e212e400d882d039201e2316c48b0d55052e39a84eb09ca471c34884b1147604cc09c851509e618f405e82d30295080e01d88f309320d948d3813312ba4dcc03f801b00ae18f490193c706960dec3db80e92a3e062c98786ed056e080a29dcf1716fe42ba1e2c3c50d42210424c88f304aa1cf478386a12a6618b2271c55f04924fcc2c04341abda013c1a084e301460294af68faf0c0e1b342448493081a39ea271d5ed04b214ec1e284e3014e57b412c853b0be60f1427183b909221a8c78b84930de72cdc2f385ba8d47124438c8617112a3ebc3f886cd0ca61d2c2dd44e389a257b42f98e13057e08fc3518e170926138c71185e70e962d544c38b11027e369c25b960b0ead1a8e36b848b0e32185c44a87f10ca61d2c711453b8a76029caf683c50a763c7ca2c83c71e2d14eeaf68e131c3e0afc4b98e17078f124c3034341819604d417fc0a3023f029473f409d82d6528a044c7790a76180c09f8ce4809f022416d80910196013c04e40d39d3a3a8417f8e9a809f047c069804f06821bac4899627078e1bac05186a11d4239ac74d874b0daa1e8c3fa8cf31d120a8413643c78146122c30b83c70e32223c42c93ad1ced0f06305851326050d0602780450682589c19283c1014617de25e84cd033e0bcc74e8e9b0bbe1d2c36a86590ef215743d18a2108cb21d448e87e08783028cb1380450d420f04270846108c6144c9b391a70bee1ebc3ca801305e63a7474d874b0ef21e8c67b43c18d420e4423184e5234e133c3d782f31d36179ca9d43918d42124c26e82f31d36179c3a587a308690d06027804508ca589c23486a10c2e122c1a083c10146021405b82f30e961b541c88ce888cb013c02286cd2c4e119423186010c4711a43a2874b0ad7028c1794465891213841a084690d42185c1e08085016e028c17985e70e9633341c8c2310c450bce75c855d0721013e4148a150be63ebc30386cd0912124c17986f300621f6c051804f08ca3a72179c3c105e5119632c829327dd0f0601884bd0e32185c447889510121fc405185ff011e0a4c0f58ebc85e712f426680a31ce6051472940d382664e8caf6849904aa0bcc39e87410092034c37583c10ad6193c2328de103de41dc2aac1a304f61552327c46522a115ae85f84658e961b5429c8c9087831264af693a304aa1cf40998741008a23cc442825f8c2e122c8578c8b0a7a28fa069c4992bda4e8c12a873d02661d0451d85df05e6006c285804511e612f426686a112ce57dc8d3835b08921ebca7881ef0aea12e426f813701a645544b790bf22a241dc32c82930d9e05940d1928108c9034e25e81490916034a0a4d08f22f6157c3b0411f8292097c1e086eb1226047a296c0a308db3a6475691851d65047e3f980a3023d0f0602283c1064b133c249950b08c621dcb0e425f942a181c24983c08293011409993a32bda12644798255110a471c39e81490dd6097c38e83250daa14e2192c8f3238e12642b5425fa28a45c424586170daa32220a4c49911e6471c09995ed2746095439e8a3b05e6006c2858513008a221435089672bee469c1ad84490f5e1e540f785750972137c12f81370e39027616d80910f6a027419280a30dd62854489846d088239140a48e511c96177c3d1855d062511b637980a3091612f471f88331ce10c9619284890c0e11b424484cd0d42122c248864f099e0d2427285170bbe1a8c3aa8e4d1c960a4c3d1852d003d1d5625e816b0a06561475a855d0f46283c9b646a39ca2581c75e464f8fb61b543aa446d892251f4a908e3f1ce2179c3a586d50ef205ac3d182d7102a1f82192c6a1064a244c24983490d9a181c47180130c2a4df435180a3097a212414986030d4e236c47088a11022193c3a5846c90933af4a988eb48d4751f43a58c9701461e8c7384325864a3ebc42486a310e61b543ed43258d9a0c9442488738d461f6c05187559d3a1d54722484986821bca192c5f30c0e0c9435180a31d3a013cac28e448fb7028c75047558cb20a4c10346a38e32185c44788951012277c3f880a308da07ac798801f1c9911b6728846d1d790c9635083250c2e1bca192d47d0e96179c190813f26fa333c3bc95208643333430e86230e1e51b41ae81091f32292204ec2db01221ed43508365108257b424c88f304aa00ec375956109d6182c44284fb0c8e2ccc39e85df043a1ebc224809d064a) (q (ReplayFast.packedGroup 6 0x1a84a9984570e7a0c743a08269038606f40a9812b09f1068647c8a9881b302c406c82c70d42148c98d85f503421224375819f814639348568e4481b34c6c24494e70d42148c0588047033e0364599895f01c61ebc375852c81b3539c29180470bea4d042838321042e086ca3f84b105fa09341238301020607440e9937701b2230217ec21906760ddc3fc421b86060c1410c83c92862086a0cfc6a10a4602c48fb819f053a1bac136938f28fe14b20cfc6a10a464c6c24480e30bea0bf4051819f215a25f436a8ebc85fb539c2fa93410a0e0c84350852305f90c86227832b0eb2560493642fd8d9a028c4be8e9d1d1207f4750421b87920cec1bb8500824b02c450a86070912124c092845701c607869f58ab713ce1d8c96e41258c0e124c2448faf142a13442f980470d42539c092821f26822adc2b181e10a36064c17e8217842e4e5c10d42fd86060c1417c821907920cec0e8834b0ba20bf4388421fa06242b480e4125a9ce181c2498489142a02c402386a1024a038c55b856303c2146c10b821b03264e5a071c2c301c504967d7860729ce1d042498a150be602c4023829906060c1417c821f04321ce41e4833b03a2074c1a7834d01b24abc02f812505fb0b0c456421f8d4213442f981590256539c8fb81e10336087a0f0c1e1004613449a08ab70a0e158c3a195b909710b1e0518e4884d31a8451d85f5166620043d7882a8207040409d40e381461f32058c0470d422104af6849911e63bcc20780b1005e038a058c88312a2015c02486a12a661804127807f01620a0c081415f84de02c4081cb3b1369038e127849900fe011c441895100ae095427d86a1108223cca9986110c024bb4af691ab147a103c77980e30532177455382d90d9a092c095933709f225f40c9914681c70454023833b042609bc071818902d213e459d897d228e45340be815f20e5038e32c84bf0586038c08684a30da20f2c8c640e38cb205a4ac1409d897a0272070c04f01c2038c77980f3092609a435080e101c63bcc169939309f603cc24984890c1e04d4163873d099a1c6444a889311da22ac08180a71e3a2dfc20685e10aa20b0c31d8bf4858f038c0798489058d05ee3668fae82071f5470940e381c204d4350810301c605ec2918f171e723cdc36986590aba178413484bb0932095409984fb26e607e44338f2482f757b4081813501c2038c1e3826881c71a8423480e3068a038c19040fb90ce00744ae40e3905257b420580e3097603ec3b0410381c204d42bb8047099a1a842c282fd08ca148c6a08f391e6e350c25d865904d21264479825525da184428a84f10b1605ec0aa80bb0205162e77085030aee1e3c77a936d034654e217ec0e105f9161607081350aee1a8417e84650a463c5c79c8ee11e6e3c9436984bb0cb2140c2ae85e103f1119635095ed04d2112e02384930692542c98d851f0c22145217ec1350d4211a417e8321068b3c7c7a8848b0c2e14641e1873e8643014c25d89751e3a122c1a242fd8be61344af6840b0916014c09a84bb0cb2038c87086cf05fa156c21f81af24e90bf609a84bb00a6438407dc0a70b29038e39f8e1281c304d42bb84cd0d42038407d860f1de60a740799393142a1bac244849309f60e248cc944f271e42843bb8667237a177c4669383089e0caca09843d0476091c15c847105b20d6c0aa842b14aa04ec07181cb0aba056c2c288af1026223405087190f7d03ee07081350aee03ec17e82ff8532113c91a8e430ed21e5437b86fd0e6253a217ec13501f615dc26686a105fa0bfc2918f371e723c942ae85e109761964367877f2c4e1e6c79e87a30e9628ac23242ff8aee17cc30384932c4e1e6c79e8f390bce554217ec13505fe0c8422582fd1ea1112e24690ac864304d417f848d058f0b1c7d742ff81f6103c35082ff1c3e148c1908e16881f12641279444864312ec190840f0aba1d82207cd531c3a12640f743218cb212ec02984cd09161d841b389fe85ff20a4af686071c1e387c249855f09761d8470b40fb8d420bfc03080fb0642148c40f844b00c2207c14c86a1097619648568f371dc217840ed85031dea05ec10a84a1081e162a190c0fb089e0a6417f80610aee1a842f9860712e2124c10a85971e720c847ac45978976165c7708ef51e7a140c271c5e70ef2138a2cbc4bb0e321d844b988970abe0ae44028ed924be0f1611d827281f70bfc03086a1078a148c40f80fb08973d447748f39023a16fa07dc061099a19648568f371dc23c9497d855d0a06047407d43c58aee011c35085f309a2181c24484930f36257c1e281891e723d64216c6170efa179c66743c58d42056426690ad06833c945278ef482b306bc2b7815885ff15dc35082ff05320d0429183c5008e1a84291895f089e0a64070849911e609541278951089617745128611238e191c599873d265e582c21286b30f2a10043d680ce868315dc35085f32bda181c2498e23042a385c190c5e70e96185c19042ff8aee011c35082ff0a460d041e2ce1d1c3e385c2ae84bb0ec10d0602386a10a46257c070849911e609544a886110c12471c3238b330e7a006c48686b30f361ebc556813709be033a17fc5770d4217ccaf686071c3e3854249877f1c461e6c70b895f0bce185c66740cda94622bc45980cd240d076e0d1869e81f712ec3bf816d0b12) (ReplayFast.packedGroup 6 0x4960068faf11a617cc04381350aee57b426686a123ba24e41cf82f911ce23dc30187790bce04948e38cc885ef014c87040df8106037a0fcc4bb03f10bce245888685bb115447e42c9805650fa163c4bb10990b0625e84a484d300e4441424d891214e210bc4c32869085626687f6828b05ac0a24113886e044a007c49b001d004e2498012841312cc3f541c1898a1f52069c6ff01a5055e2b8815683431b9431b419f89a650ca0bdc50d0ec905262618366828b12f43a4411f897610ea089c16d07a1040e4148299089e48d40c58e430ed22a5c0e740e18bce2a32058c3411e71003602786a101c2003405881030a46044c77980a501e612249ec80a329ae133473d8e811cfe198425e836682271a8416980a50d42148c04880d3023e00762918047093223cc12a895d25be04cc976873d003a01fc3a988670412081451d8c8d01d206ec508879b12562b82081c0b10206029407984932bda028c0894103878e20a44c495ed0be602940818491091639ea081c53b099a028c7418e7f1caa12fc080c6cf028902c635080b10a46040477980a5014602fc36a85ba82031a8429182d30206040208fc0a311d1040e3508523093223cca99811f029202940bd848b020505ee87590ed120a4002081c103127e43ac48290ec82930294189411f8d4212642fa859881631a84af680b10aee112c05180a5022705ec05f410181460402081d009215a4002080c0a511d102c6af685f30162028c08f80f309264d8c9c9860f09a21a849a085630af24a549e081010d2e1e1c1ba84430afd040636680a5017f25f473d40b18d4200963768fae801b038402780470d420b6c04880b10aee0034012860f053a4e4c37583892332295416e866706b64e0c16c843c804b589c012840f014602fa069c6f70dfa1be428994e8817f1a84291804701a61a8429182f30daa02fc270897d0bed02fe350852305e61b543a585e7008e02fc66995b50bce1d2c1c880d98c2e333205fc5e70aee1a8414c879b017e0ec496686d50ee902fe26e830501b228b43b64025881e17cc50a8faf0c0e12242499627099a028c3668829097a02fc2f380250e9617fc25e8abf1766062c1418612804b179c2bb829924ce5544309400d816212f42bb8047099a1a84081852302920094307829d27261bac1c49199271e0b7427d8b330eee540c9c18657237a13cc2278343087a177c23882d9027610ac12581cb02b6028c241922b115e51244188455001a3a6c9468e58804b1a84058810301c605240238523004a034e98d84610c0213ec06940e38e82471ca7340258162040c3508523029215ac01284570202028c30080e30d9a0932012c0b102061a8429181490ad6011c2bb895f29ce2ccc323873d0f5e085416e819f29e2138409b844f089211440e081c906ee085c1b19485004a044a0cfc6a10342067a10ac6a10aee2ccc3d7856b053208543cd84e1026e07040e381c906ee0c042d784d5059108562bb82990f3615ac06c83050602189a0a4c0470aee1a84291895f097a133424c88f304aa093c7798a3d2356254403f86110c12471c27d8b330c8e1cf400d8049121a04543d78795043a2ab410a8213144a0c2418f83c909be0ae412580cf05ee05249b688af1166204c41280a10002068c7f741498292454210ac24f04de0a6410d80cf042a122c812913722a1086e26f8140842b13ac06786cd043e04340179137227245ea081c5770d4217cc26895ed142a3ebc303844b0d9a12240ac8103042a086c30084570146133405f824d8bce1d2c64f8745048f140c722421b842a011c35082dd0342028c10d421fa07e42b4812421b8912133405f819f8bce04963a582c317ed040e36684bd0aee133414c926703360b0405180bf123e184a080c4e10146038e17986350bed034e05180d30c461b5417940d98bce19aa05fc4bd1d7a3a840a28e648163011c35080b1017e03642918103020211849c9848901c6539c2fa818d1302500c092860d071a4ce4a44844f14ce390a080c6a10a46040c058850f1002040430780e282031a84291850f1002142c28980472b6a4c6c08084e101c609b49df846d1bea37e406b8dd682030404375815fa71e46f2081c6a10a4602c4023829d0532040ca7384610912038c092c5f5031a25943c84103853a1a8429180b10a1e040206cc0bf0162285430389890912124c07140bf81621a84092852301b2183c05f81031002087a081c0bf0c1e1a84291804702061184244819e8207011c35085f5028e148c05f81df0c1e115c39e91ad147612c408481a102be040c18492cd037a091c92f821a848f2b6c0518e4a843709fca644103849a07ec081415f8d4254cc300820502bd077e029804b1c8902fe30786a10a4602fc080c80101c502fe30786010d42148c02385f503be02fc230944d091204ac0a3821b020251fc25893390e1a064c524810327ea50b2080c6cd0256040210dc5f50c021a84102821b28fe12c499c870d149204240e181a1061d086e3668101a66e028c2068e9c817f077c2fa86a10a4654cc02384570e7a141c8d68741096209a408481010206068402f824d24be009c05f817d0436124450086cd09f225f40b48e8884370b0c5f78be70a6a2fa20efc5f50c1e1a84291802503f607fc0ef81a124be0c2410d830b1b4e25940e18a490a4213d407c85a28437)))) (q (q (ReplayFast.packedGroup 6 0x57628c815c8a3f134c37486731262139c7a48e1b2bc613a42448f4f0996012c79a85df03e61d2c6e48ef906c6224c08a811d11563b94225804528cd1436042944d0a1310b4334817a8103179404040ed943e33c43cd94890f2a062ca7880ec8a03134c8d644f58a0a47040974477995604fc65442cd8db611da096c44f053204b416644dd814e3c7a26ac77925e91296269947f0ac61afc55b4471831652621e4c74b0ef211c218ac011062a124c6e787350082020c269851500a213c41e4847e89371b740fc4495916e237c9b0434f8ef20d3a238c6db19e111be3cd85e7212d11b636d820688cb197c0a4445d8166122c50d44518dd21e0a188c31126ad112e24588a4830f00442b184d90bde4a54042930526021afc4c88391030e03e2221c6db041d10ee08a84fb0a821b22216c0850ad212e2133c29709260f0433184d30dca5364484850f0c0a4c8420f859c833f099c0cf442b92ae2564297896287f31b9433191b907f21a5a1ecc041294a198c269808309721b94a6c856307a253f4a8590190c890f4627883d08623198c269808309721644971430d87b212e2166c30d06220b34abf440d8972163c2b3840d0d2d107e064865128c1103606487b304120d5c9044409808a133c2498dc310aa0d24231850b2bf61dc21e8d503107e14521e6c8f304aa182c28a43cb8dba1b8475e43c98d6e43ea1ddc0a51c350ec629081070a1103b639980ec8733244c35b8012872317bc2b192fd2aad0e2613b8a3087070a6424a43778e9630e21b3c45508110d8e28c834086bf180c13e9108858b124436d82c480f7010418a807b2a150d3e36d8676869b170c3cd40898db602221a2ccf1143e23421a1c49109163a721a0c46f112622ac2ab433fa31e0c22089c11306910cae0208315070e542c30587130a290c860438134861754b44798255093208148f3807e861313448db4271897646a2089c4930a3e044a117d19306a1076e150878880a3124ca85827108c5010e021824f00a106ee9248482824b4eec19f873929f9044e999931a80a30c44185841f11f20b641af80511f6902fe14e8a5480b3112c291404f94ee0b1a006c125001a1a841848125009e54544698059009608bc2bb80bf008247741cf8f2d04de029c03881130aba17840dd8fe12002068c89241bb83b604748218dc720a5044e84f90072bbe416202cc125001a044c02c86a1024a0c24027951511a608bc2bb8041073e3cb40dd8321148a1752190c9831cd506ee7338e411542395202cc6a10612013c16981252baa1a8446980592a5a4f5401a9515045e15dc05f88f304aa12644af86010d221a2c34a8b3304021c9c3d781c7037604dc0868ae503463fbc1cc904e82270494027951511a60c2411780bf09460c847388e4b1d0229ec42e887d02263ae2190c309024a013c05f822f0aee1a8446980592a5a4f54479825509321a44345869516661cf41008727038e07143d781370c9e434c52285ba801b0254006430986124ff40064309824a4e5402741cd839a51fa111c29d0dd6093c5538a2506161144224822312a6015c16c422f826a021c0064223849e0a7401c822f2769087e05290ec824b087c0068087026a234c09280bf00823cb411185770d420e7c180c3090642029c18090ec8643029c8824223801a4ff410f805b031201047968087026a15dc4698125017e1334350839f0612012c111848d034a17b481b90cf08fa422a184ce9d1cc23ad44618e4c848f063ca5b421f801a4774137935702b60104796805b010e04d42bb88d3024a02fc350839f043e091c05380710d9e0c22123c4bb2456091c3b08e7a843f1a8400688d3010e04d42bb839f23ba09bc0208f2d00b6049405f93fd06421244367821e864312ec266922b0776239c3b085d48117022c00f43138d421172180d0091186416a092c00d2a5a4f5499388d30b621a84479849906ca08143d68598817f1a84af6800d010e04d409285f311a6181c1808a15012a545412c80bf057e0b4c19080a7012a0c4c7298493148a3962190c10d0cea179c5884313a25a0cbc0598e50817f00340438135024a2854a8a80710b761df42f38faf0d9a181c24495ed017e0c4c281811d02da120c18fc8b3113e468a189d5ed001a04943038a151f5e1b3405f809511a63fc424982410d46400217ec50304924fcc24140bf892602fa17cc16d059108be11782d8824b57b409286071f5e1b3417e8493014e0be2187c4bb2bce1dfc79542fd801a021c09a86072bda0c04469805b26ae124c0ad80a7048f0afc12389731d11091eaf3877f11ae237444688b5048e157c38c8e58848f12ec74782470b11049600695ed024a17cc3038faf09120c0402d86cd11a6021c09a85770d420bf48f493fd04de01c41cf830912fa43b2184c65909761dfc33e88d711b62234412871920020924829430191a617cc0d7856f02f202ec1c142fd810e04d42bb879b0d9a234c02584cd0d4201041cf893912be087c0c48223085a0692111d0bb14a2126c111421fa3ba09bc49c804b010e04d417e860328b209041e6800f021a087c202907685fb021c09a84cd12fa2962093c603005a09040934125801a021c09a85772bda234c17e805b02490bf635093fd089623a2092c00d2bda021c09a8faf0d9a234c2bb86a1055e0e7c8ee93570672049417cc97d1d39) (ReplayFast.packedGroup 6 0x1b2a119c22b0292017c085821f0466095c0538f171e363bc436d84c71116179c2af84bb1e2e115432f934b024e512446b8f0309f619dc30094e684af08cc02f821f201908ce02f95ed04560524085821f1c26386c7078e170dba12ec2af8455098e1194711422b878e017a0f0c7790bce17fc66c8abf06722eca0a4c05f0292028c2b189890216087caf680a50b76390436d865f050600bc095820f243a01c43bb94ca82930524053814900be57b4b12881f21422adc3d584d90be6158c94a8989043e024476e802b023a147c7818faf0c0e1ae435d857f08ae07820a4c05f2c4a262410f95ed1c263834711865f05761d2c1c48e1101c62adc3d58faf094a582c4df410b8be613640428829035e57342b794a902524ae438395870292005c028810a843f1ba47d7412f82d6140c24e8f3081db1bf4a4a40c5871e24da05ec77f052a23bc90e880d095222d4097405f80be02f453780bd014602f402f80c50922018479c840b017a372444988ab0a32017c4988f4b1eb2583c43f844b1dfa045408e84fb08a63ba2062c0bd00be578c05184dc817b017c05e8f511d6a19cc32540bd80be02f406280ed043e0fcc28c88f3093209548e3873d014a273c2dd40ed825a0fca062ce1f11e6126412a812d238e1cf479c89d71eb102f626584d30dd219cc49884e709d2387c75795e31d7a12242ef855d1d3a1d2c83581f32a5e014c1b1888f1cc2067408a88b10872062422794cc80bf031405e805f01da0294875848b1572134c24c92f3029643f42dd874b0ef21062076c0bd014a03b20a5c03b09324bcc1b295f706fa04cc4ae807f0036015c12b84b906f6547c88640ed818a02f402f80a30122132c2dd85e501da535c73d8d0d0a321b6c3a5848b29ea0d8c0f9888f112a224c08a8e55116222ec45f81491cfe1de416b82170fca056c0ce84328293134c2fa850c81db16ec269849904aa4bccab084e709f61cf436681490ef203b20a4c78504c643a2062c05f017a0314052812d1571031605e80a5017a028c02f85bb018a04b405e86db0aee052473383250526180c0228233045505263bc80472a1613ec076c0ed05d9031602f80bd014a16ec05185e50122135c2498855025a12fc73f85f51b8a1d2c1f08e41018a39542968e66825b26e406e40bd817a017c0968f1d02923cdc245814b0aee134c47984992ac2139c7aa93110ef210641f1c5391929052602f812d1e3a02f42bb80dd029504b602f80bd025a05241f186dd014e157426584bb1c2e388c22a84658ef21f4a1f1d0a1103e17842658e130b763c5c27e874b20d607cc76e8363111e3bc40228115116205dc05b83e301d5052609680bd0bc2017c479849904aa558430084fb0e7a0524232877905da104c45b88bb09a6126427386cd0e962772232c4d30932139c36688f30c02157426584bb1e7a1154a1441498b763c5c5bf89ce825b02f42bb84d300be124c06e812d014e15dc2dd888b09221d2c20c825902922d0409f8b3e8833038c98d82eb192a1844468412d8bc2157425d8e131c461b743bc812d0b020ee645b88df257d077e14489d8825b13ec2818dc31c1903765098011015d02f6269805f017a3d2478e92f3029502f602f80bd025a077c06e881f09a6017c2fa80a707710f86606850c8773024469d85bb1e2e14342f281f31de1077e05e812d2c4a03720bdc741238e54420a4c243077104b62698e1b19fe33ec2fa850d1c1e04b440f8e1703e61794711412d8bea384c67d8cff1c4617943a580c51c220964301823f16aa471c5a940c58926134c023931b01c61824a858a0b02f502f6269849904aa55848d68f4f1a9a1d2c0578f350e7a098a057c03b274601444a4405f818a02bc26986e90ce6139caf184e900be028c25d85771d363ae422a84c70ef21d2c36d865f050602f433e8e4b11ae0114b13934b19e20524915405f8912028c25d81df008a589c02f812d0bfe240c7358ea12a0e180c1e4c6db045504b625d85770292240c1e48ea080bf132c25d857700be240c16d80911a2639640968a4f1d11017e0428177016e052491a83e1096615cc10487810bfa2404118841926ee017a0efc4bb120a077c2328e4488ef11542f0855d099612ec32f941b03b222f49ac809b042d0d3624586f081db22dc058c8df242902be062857705b6024426986e90ce6139caf184e90912428405780b11aa63d5498887790db602f4773962701da33c408a879b058a04b47864149810a05dc05b817f291253c494f40bd8aee0304281847716661d04a788cf08163578c37484d309ce122406280bd0ce60b6c05784fd2142132c1a685510976024432f81490942350c0588779025a049c52c45519dc207cc76c434d810a13f42a896270699155e8f99330869b12ec29d84bb0aee350c79e87790e961b6c0938cf1069a3c1a2a8c0bd09763b847768ae91b921d2c36d8657112a0d8c25c87f100ca1cec10444fd817a140c08e831f0c863cf2057d0a10976387467c8cfd1c46385c8358149111e196c32e80af1162206c27e82ec8a77197c5744539a34e4a3a18fc31f05d9147e301824104fa46ba062c51f09a61ba4339893109ce578c27484890bbe028c7568eb31d32132c3a580530a3241ac0f98341111e224c72e8115101222ac22584fb018a114c72440c5805e0314abc452f891607ca296c29321c9)) (q (ReplayFast.packedGroup 6 0x23cc300844f0326073c4a287770412259c340957d084e0fec137867911b6238444f8811046a3cec7a9844b1eb508d625f83688463002c0068f3b20d63d4a104d2f3095a064c4a2878b093217d4275801104aa141c47989512666177402b835b2375079e3bc812e839740cca849017149e3fb20d2c0a5220d054605290ee824b122c16640278016003405280a31d09002e00586630dca009c0418faf035a0a9a082c0b90d2d009e00585a90016009c97140eb89261b9433184d329b2116c1a98644807f1c243b18c06804f002c8ce800b004e005c00a85f30bea134c37286630926107c233873100f60fe401f407b8dc603aa01fc00b0cc61b9426980270bea17cc00b8493093203c40f38489010a00fc03d896d034a04140538e171c3a583c70741059de23c5cb078f1c802f005c8ce40b989a61b9433182a2802f1b942f9866309a612e410485f50926107c00b83f90f1a301c310835728c1005e33186e509a617d42f984b90926107c8dc8105041217f424c94890172005a082c33507de03aa05cc3d127064c8c22c80b907ea1b04118810501d1005e07885f309a61b942498663083e46e40e584990bea4c0c2338125002e03bc11a8c07221a4a940a840f189a61b942f984930cc6107c8dc84990bea4e242ab82a128c203ae3c68c06804f002c971800b233a009c15d8085001617cc2fa85df0cc61b9434b84d30912124c24c8457019219443d9870b0a4203ac0e389e3059616ea075c085002a0084215836105f203c4075894713c60b2e05282ca85f3029405392791c19009e15d80850042002c2f985f50bbe1b9433186970c1e518c269839b2bc620742ab82a10192122422b87b30e161484013883d038e278c16580a31d423ae40f98e6485973cf47aa81f31e01009e0428023002a006c01382cb08550aee00585f30dca198c153c69709a6244c151c0c90ca20dba0d6d5150dca134ca3f8faf11a6020c33194891412270c3c0830d23723cb40bc95d50546005c0f38151024a10bc0d641ed8d9207b44fd854d127507b621d853f1285079e1cb81e6839716f443880ee83771b947d741ada5a203ba0d2c0a30bfd01ee2dd80a500f5053e1538e42824b51843ad812480c7018c3e287c90f82310a092c359069604ec0e5407b814e388a02fc74b0dc22d92013c19b010a12e40a7802680bb134c37286630d8a276ca30403f807e029c1dd403f93923c6a005c05f0106002c269804123da016c79680ad00ba17cc10f803f0312098c03d80a70f3606242dd8a1120b6179c9a2407b9d063af41e78e6080bb017c26980ad0112234c8f6804f00160104796805d00f60c02056d1ed11a60d948ee935711e6126495882050f5901ee8f6805b0f3606240208f2d26ae134c469808327fa1ba4339807b09d2155c0e3836f026d02263a091c729f901ee0d2915480bb45b48ba9085228e1794297404f862a244a01fd0ff014e3aba005c05f001600fc10f82ae807f00fc02f800b11a6016c09291ed00f64d5c26980df06ca0104796804f29fa478415782db0dd213a43a0873d09f612ec0ad88d30bbe07140e384e100ba02b40448e512076113481240ad815a1dfc1918c1d147214f460a40ad8112043202ec74109f60f9c3bf8483116e22ec056805d1ff902b63dd86db2749017673b82fd209d013e25d91dd04de4d5c26991ed00b6037c469836500823cb40418601035a469c8e3857509720abc32b86e90aae13a41b785df038e04dc086877f0cfe237445a82c70afa3fba01fc05f26ae056c469800b23da01ec02d836500823cb401f80a71cde3a347248e9903da397201fc05f0016234c02d812526ae134c8f680df06ca00fc10f8259142201c493180ad213900fe02f800b11a6016c09291ed00f64d5c26980df06ca0104796804f29fa478429484fb28da1d0402e803f09d21ba412c8a1100e2498c056c3b5200900fe40085df038e138401f81370f660d5c8f980ac80bb39bc299909c809f017c8f6800b11a60d9403d880126ae134c02d80df00823cb404191c7055e1ba42ab84e906de177c0e38137007f45c484481f32295002e02f84d311a6020c9fe803f23d2209caa98f2d259209bc0ad826301c6017415d81bb013e234c19c8faf2bda1b3417388d710ae505c005804f014e38f2027c2e711b62094281804f05f214c219cc65f09760ce47f58fef092a557219cc65f0a060ce436f83628673423c2ae85e1093506ee25d810d0ef21b7c2f381bb0abe0ee42c341bb89763f8c95f850303750aee46985bb00e2027c2f38fe10db6013a02ec79b02b6234c19c805d057657b41bb822b014e3aca1bbc0a71cb90aee0ad82bb06ee08ae1c7822b10f217221bbd171206a068c059838f27ca4c7c29542bba112420c3bd84370bca1d2c63181c719b10176469901120c60aec059805d094657b40538e8c80bb4654053911300ba3a3219cc79b00e228443c2833918710d8e2f3804e86730e3c82b4263a58e0ef425c4257871e0dda119c50310d60922115c2bb2819027e04f8a4e82931dfc093405f8456028c02f95ed0292087c205422b80be57b40a4821f1d06029470f41498466028c119822b0292017c085821f0be657b405284bf09b216ec72a8e7b1cfe1b6c3a595470abe1154263848b0ef2179c45b88af0fda22ec409888d0cae1f84a7a89250f42145c30a85d7291e) (q (ReplayFast.packedGroup 6 0x40a073c00b001a039200ec3c11312143c484818d088e1442008c00b001a0044020801d11a605c479691ed207a062484891730166039c75d81ab0491039e005801d001a00448f6917300823cb484888d3207a2104af69153118645e200ec0110082002c00688d302e23cb48f681cb01ce012c008801d0c0e1224020809302b647b479681710016003409c819b0a0612ec08e81d70abe092441288b309aa0fdc2c441d7a09a0b1484a419b802201040b88f2d003a181c24480e723da04e405391c504de024c0ad93fd0016003482e809f00e104e608e804b00160034843912b152a43349fe8103814e4402073c01d0022181c24980410126056c8f68f2d02e257b4005800d1d26398c7588e9f0abe12ec22a84c72a2d007600880411e5a234c006800b003a4b24073903920463fb4382903281cf004402091c504de024c0ad8f2d02e2002c00e92c900b2002c00680e7229e128c390908c81cf12ec005800d09960d345314059801600348b7914908ba421a00ec04102490046005800d002200747ab80a31d75007600e8011004e0074051800b00b2134430384930be63ebc0ac801d0022003475f874b01ce393c4c496271d6207842ff85e7052a2afc0c58e9281cf3afc7d786cd097e039c1488eb081cf3afc30384930ac62adc28d865f0326110c7494059803a028c008801d00b212fc005800d1d6e393c2658045024a3a7c22a848b20d6223c4ef80e725963ac2073cd2705b602442fa89090f22169430686010d9a1ddc73a82930cf1016605184bf0016003475b80591d3e122c8358519111e224c40488ab12f63a4c07388331d61039e2fa926d022a21fc75f40598182589402c8eb1122239d200ec011003a002c00680e680ab011424984cf1b860d24a9f81d6803b002c00680111c42012c00e8eeb00aa3d3425d81031e5e1dfc09c85f32c4e11bc7ad4139801600440068e21092201146ab8d591ea604942ae85e11e7608c489281f3111e067477f88b126a602dc0bb858109f64c0c9f0949f09fd040e005800d003a3bac0088e21009604e42f995691eb6045416281031e2104e60058011001a3884025801d1dd601547a684bb008a3d4c092853b1e750496291832480ab01147108d571ab258942fa850f031a26241d885a50c1a04fc7888f5b11960b1200ec00b0022003471080e50016003400e8f2f0022388408e80c1009612440928f4d0efe05b402a8f5309a2181c2f9849302b23d6c3cd819b122d0156281800b001a0152092ce2109223cbc08e80c12c4a3cec07d8f530ac6134424b8eff1eb62adc54a874b0ef610a4788838f2682038c4e98c3927d212e207dc491023a372428c8893115621fc7ad401d8022113c060800b001a388400e8f4d0976140c07d8f530be625c477f84e31eb503ee281800b001a3884248811d00ab0c7c7ad401d889e3884b1285f503263cec0e981cf28ca04ec00e8f530ac62644268851b0a0e0e4200ec5f50b4e37244e38893289a3d6c45584fb08950046005800d00aa1e7402a80fb001a002caf688f304aa13ec008812502721cd4101821305a6029400e41398c023d4c7978f211e9a0a342098f5a81f70034005801100aa049409c812500aa004400595ed0932080c07d8213801600341654139893257b4775813326e6176c101412580aa002c006879d00220154af6800b040623cc00880550c0257b4005884102720954479873509324bb43a984fb2bda002c420800d0dda139c26081a5097e002c00682bb08aa04940b5865f24d5049609291768273002c0068f3b1ea63c847a68455098e1574067c4bb0dba50a202ac011093257b40058841001a04e402a8e0522e6454c8bc903d03de1784297909080ab0034005801102720b6c0488499108257b412a873d11e601543cd80cf06ca04cc4ae95f72ac2259c8d3801b14760d6c22487af0bbe07bc99184b909be04dc7ad917722fa435c086855d09e9033e24c879b05b6024442095ed04aa1cf44798735081e093c4a8860904d2191c59990412a66006c48687af019e086c5564055801a002c008813905b6024424c825511e657b4420844f00aa0d94099818b2c2e242cab08967234e01fca77842729e210041378303026e45dc8be90d708ee455a02ac44f05b6024424c825511e600ec207824f12a24bb413494130bba0a645998eeb208228f400d8055251e0dc4141861a82730b6c0488499108257b412a873d11e61cd4300803b0182191ca368b330a2a0d9410e87950f5e13c4127895104d20d5c224953300362ab410994130272137c067917e8427093c8d5826925da030419d821304de0be418080cf22ee44dc8be430189be0db217cc21b054d04e6060941302aa1b3426f87ef266e0a9a008c00b108257b424c800d25be0044811813920710b2e052900a827317d4ab082352081004600588412bda1264006801122a645e42fa9561046a45fa008c01102710aee0058151801a054209cc4990bea13ac00586ec802317d400588412bda095439e849911e60034ab08a3b00220a9c25f8139125a469c541817d0b36070c3d780cf22fa439484a41398932002c42095ed04aa1cf42fa9561147604e427586cd25e612b44798601049e254451e8057151e05f43cf42a79e763d4c7ad823589160202008c499108257b412a873d0bea558451d84eb00221b3497984ad09f6) (ReplayFast.packedGroup 6 0x439a115d5ed21e9027e005950d013e46b426985f509d608ac005800d137212fc32c822f014a002c873905508aa0eda117c4bf0d9a17d40058a070eee029447986010cee2384408897b109e0982115c00b0407029487c41cb8912002c10181cb0427016432c80a5099a17d40058a010c0e139418e86cd099e3aac7528e970f4607f430b82610d5a064c472894513be29f2101c48902ef002c0bb8ea2839701640498ea882ef05dc02c809300c63afa0bbc00b1d4e1a84101860702d612f4017800b039619647558e6d02ee148c22a8e968407181c0058ea483e7002c75441e18062072a0ebc893117e27e20e5c2930c0608bc04741b58ac220ec6e441ab91de47042be41a5823a12342b28dc8819b0474066419ba262467c4a54131897a512a003c0070591037e75393951c31024e04981310022066c0988093025a23cc24c95ed0c02466c36684bf00160a0c32f80df0cf6235c05290e711ea43ca0cdc13102fe024c008c0a3002105fe26992f2826324c433980932bc6087c051800b1d463a5c7528eab08aa131c2ae812281bf002c04fc0a521e902762858460812719bc005817f09a60274041804102e23cb404991ed055e477408c80df02b6022410f86730dd209bc2ab84e906de071c09b915f013e420204ec17f0cde002c784865f013a3c64098814b89a657b40a5409d80160b6c10f95e3013a3d047998f4709761154301808082ff011c0bf819b02e23cb404993fd23ba056c13781a523ba09bc33784d3015a002c0538e8b013e396a0d2c00b04c2027c82a419b82fe002c32f819b1e3209dc09888f304aa57b430084fb1e82104c7a3419b8016134c25d821f2bc61ba47a08f3309d23d1c265855d08aa177c3bc80812892180427d94e682ff002c269817f1e7e0274979813082ff011c00581711e5a024c9fe9487238a41e40ad90f3223a09bc115915e82ef178c3bc855d09960204440944882a3197ca134143897e11542638a228273198ca6c86bc8263029c70c4123897a1b6c9a587790955040e20a85ea817705dc05d40fb8e5e05fa040c5930101039e4f5940f1e65039625d81268197029c87b409d9e3224c479f408191ae0d3a031c65f050611b202cc00b1d4d009e005800c8023002c19b400d814a43da005c059014601640408027013a00440408063008a0164005800d09320954af6813312ba13ec03f9373003618f423880a5220e428c88080cb00e10276040806300b24b7c01340118102004402c800b001a3bcc0528e8481030204072809d00c6004404086eb0f220b6c04880e5142a0f0402c800b001a349c74f8eb71cea3ac424585e10aba583c9c28ebf1cc606743fa817714e6243c74986050542513a04ec06300221bac3c882db0122285402c800b001a0e6c4798255095e1814073812309160272073c49900c6004437584eb0bbe589c50a82550e7a23cc302839b095e1e4416d809100b2002c00680e7097a0274081803101f637fc0f79255211a076c0a184a281f7002c03180110dd6126450a962709d6177c07d839a8207434407dc5190205027627d8ddd229e42f492a80cb03b64462040c0590022002c24984cf10821f9c013406380b2028c0318059004e0204245800b1082054402c4081abda002c02c800d034a0034005805900223bcc42095ed0932095439e95610102039c04e84bd1066084a04ed0ef204642f44fe914e81031264ab095ed0016016400685f5014a441c04085ba80c7039400886eb1226285402c800b001a018c7278eb71d3e146424594f50262223c73188b101f6027475840fb9cea393c37585f5153e05f42b48a071d26146c38a813f02d20c8c75f83af1539018e00886eb1226285402c800b001a126450080630246122c07d412389164522031c49900760b6c04880110dd6280412a8647043a112450a800b16661ebc27585df2ac2244c39e8059001a039c07d839b09321bac081851900c5040e12a873d09320f0c0da874c80c743448be874b00c61c9207dd023217a29fc8a740e7a2de452438d917681cb00443758913142a002c0068ef301e64e4c75b8e9f091213ec75f906b2816112a02cc00b001a016407d88d301ca0164005800d01f6234c0088491008a039c3758a1512263d4c1188f3b0a32583c4498f5b1dfe22ac43f88fb089503ee02c804b0022002c00680fb272a010404a805b1e5a1244053900b214601c423e905c81f7039c006800b1dd6140c02c811d002203943758a1512263d4c79d85e10a323724246812281cf0044005800d01ce234c6ac8d571e9a17d428791db1212063499c85cb0d11039e02c801101ce4e548f6810281cf0164008800b001a3d3477596250bea3cec07d8f53142e039a07dc0590016003407d40598016003402c88d31c42210424c82552bda1cf43a0813880b301642bb800d001600440cd81ab1a4a38847278e750082016c1c38f2d1d263a7c1b38e62835701642bb800d0016004442088f309320954af6873d0e822ccc3d7813900b64d5caea91dd04024e0c0e38691026e45f482091571186425209ccf3b02723d4a02cc00d001601644698e2125be3d3202cc00b001a0164af68e2123da3ac202cc00d001606ac0e58eb11e9a40cc9ab95d502b601620e5c5f523da388424c82550e820a9a0d5c8412c4a3ac20cdc0951de6388209cc519139e3d6a081c00b001a))))) (q (q (q (ReplayFast.packedGroup 6 0x133c025c8691e65012630385f309a2012c006800b003e009c7a28f43097612242498f3321c2157c0ac8ef6804f003400580931e85007e01394a50016003400f8330804f002c00680491e12007c78c80270aee29140538f3301ba3862024c00d0016007c78c80271de611e470c82df1e65009e006800b1e89007e006866f0016007c7a2867301be4e247848241001a19bc005801f1e8a19cc06f93891e1200b433184d31a8e1bac16d91bd103a03c43b3869704de0a8430081392876098477b81671089007e005800d003e386450a800b001a3d0437589131e66035c7a3401f801a002c07389eb142a3d0400f86610586133435086eb0c2e3bcc479839b09323c24a99860b004e11cc024885f10b2205c47280a10b6e1ad2024c00d00164d441378d4904d63d1a013c66105861334006800b112a23b435786d51e8d007e006800b0096014c0738e18802305e4a5a83fe801b0034013801f142a0042006c00d0092009c4c4801e801b009c006800b04c90126013800b0092028c7514049814612f40248027003e00340058e471d4e20a472d855f0c0e122417b82d08093009c02c4011804e0042021c045013a2eb2013c00b00d2009c339800d205a4e8c8a084550086459c25f865f11e64b7caf6860122ba458c040916a8087002c03480270ce6003481682db01221bac02490c5053a010a024c02700d21bac0058673001a40b4018827b1bde095424c92df09f607bc275915d20fe177c203402783324e8c03482c3099a002c207849925be57b40e5895d03de01240528027218e155484040a5a27a41ec8ac90c108aa12f40ca4027833212644ae804900d2002c9d1840f039607bc96f82c3001a1e8c0d187d9014a177c2f184bf09d6009c0bb41a38016072482440a58586002c0d187d90ac2178c052913a83971a8447995332bda0b6c048835b0e86379c6f88dd312ce1bac8c24199801600340cc8ff7275a216447295ed205240bc36a883483330034005803b0d4223cc315901b0c023bcc81582c305060662052c2c312460912034c069001602941154069801a002c2d380a52006126447992df0c0243cc2ae812d0266439c03f822d039643e40f990f7004e13ac03485ba83e7002c0e590f9097a3a3c46b92d50b75072e0058093294a43da0bbd02b25be456a00fc00d0016028c723804500b21a840e581251d2e028c00581cb1d4e0a0c02c8ea502ee3a8c2ae84bd1d1e235c00f8eaa8397004400580a31a2e34540068e471d4a016437580bf1cda3aac3d181c98daa08520bbc00b1a2e34540068e4723b6122416880a51cfa42b400e8ea682870a843758aa72516027a02cc0a300b1017602280852606370c1a9940680b305dc02c805d03e504662fa826680bb1b940058011233a0174078811928c60a840a14177812607ca04dc6cf266d01a636a8617230a53bc0348af901362ff2006c0a3001904de49484a281ff157c83d40738cb21b3c451405d89a648a2006c05d093203fc006805d294a181c0bb8a1309d6177c2fa807311e63bcc12a860b2a6613ec3bb800b0cc204dc135914322be115425e85ac826f002c8ac8441218101ce0bb800d00ba139c257869b00160304a52860709d617d407f81cb09625584779825500760f342798073026e457c22090c680e7072403f8073070218f20e5c7af0e160f320bbc05d001a03fc013c6eb0d9a002c77980a50456426c01385ba81ff002c02e800d294a126412a84fb2bda458c77990c504f6029487c86eb140213ac8ae85df097a05ac798855d298d0176006805d01fe002c0a18011023328547528ea9271224c47368ea30fea3aaa07fc05d001a00bc008800b0dd628544898ea51d2e345c08c8455041a3a8c4318a011cda122407f414380163a2a04fc6eb0879017600680c10016345468b809f00220a843758a15154e244c21e822901da51b40a191990d3648e48f9805d05b1050e005800d1a2a345c04f80110dd603b475184bd12263a5c22a843d05422a9c1148a151d4a195c2598663076e0b640aa8e5a81db510c911409f801a4e4c00882a10dd6285421e8913154e08a48f9825b11f246eca31938b0cc6107a013c7a3042900360138093001a002c75484990286080a013c00d001601648b38673004d0036005809f1d4e1264076800c813f072c005809f02ee42b41684177842605da04fc4bf0d42002c1048499013e2104052822b21e6439c2ae82f68413126410441cb8912072c117814301da082632c82db0122030400588f304aa00ec300873504120d9428a864712a213cc10e821b02321b3cafc421b849e0b6c048838304961b34547420984aa23cc39a860105b6024400585f514021b34afc82610412259c224834b01820cf410d81932afa073c09584270ee628a210dd5f9023103b60a1800b0d42210489f95ed22c2030416180ed0256173483e40ed9bd60b6c048803b043a03b42fa817d137503b604282551bd60b6c048803b043a0d2c395844906ae57b48b088f30e6a45a41b2851528da2ccc8ad824f01da187c55687af0bc6086c33541438016050c339916682870b6c048800b012637bc479803b0c0208740a185f514021b3499b815b137604aa0a8c4bf050605420a1c00b012621048a095ed22c600bc8ae816b0aba050a117c4890396027c005800d005e002c05290f3045605ac06e855d0286) (ReplayFast.packedGroup 6 0x1d2c3bc83e3190910be12c82f9092605ec782830c87cb4e8c1f289b9090910ae98f8e9485cf197c173855f1f4d002e00595128853002c4d24421801613da20ec00b11e11066005875e882b002c37a441180161c8a145c00b0515030e00580c285ab002c16a440b8016294a202c00b26311006005930c87ff002c6be43fb801634ba1fcc00b1d810fde0058d7887eb002c7bd43f380163e121f3c00b1c6d0f860058e3887b3002c7e743d180163df2055c00b01550f3e0058fbc879b002c7d143bd801638aa1ddc00b1f390ee60058d64876f002c7b843b580163db21d8c00b1ed10ebe0058f6a872f002c7ae438980163d821c1c00b1ec50e060058fbe86f7002c7d9437780163dda1b8c00b1f050dbe0058f7486db002c713436780163de21b0c00b1abd0d760058f7286b7002c7bf435780163b221a9c00b1f590d3e0058eca869b002c7b2433d801635aa19dc00b1c5d0ce60058fb6866f002c7dc433580163e1a198c00b1c590cae0058d02864b002c7c44323801638a218fc00b1f190c5e0058f5e862b002c76a43118016382a186c00b1dad0c060058ec685f3002c76642f7801634c217ac00b1f010b660058fc285a3002c7e942cb80163dba164c00b1ecd0b0e0058ed2857f002c76842bb80163f5a157c00b1f490a9e0058fde8547002c7e4429580163f42148c00b1f550a360058fa884d7002c7e2426780163eea132c00b1f4109860058e3484b7002c7e6424d80163f52125c00b1fb109160058f9a8463002c7e0422f80163f6a116c00b1c4908ae0058ec48437002c7ca421580163e4a109c00b1f2d08260058f8a8407002c7c741fb80163f1a0f9c00b1fb9078e0058e3a8397002c71841c980163e420d6c00b1acd06a60058fca8347002c6804199801635da0cac00b1b0106460058d7a82ef002c6b94171801636120a8c00b1ae905060058d2a8223002c696410f801635fa07fc00b1add031e52e8c1b018e32a2037c6dd00dd03d622a84c302a1019e08b8167255e1cf41ae810f028203d407f88c900ce05c42a78a1f02220db20b8c167022e4abc087814101ea1cf407f88c900ce29744a0864d146e04461ae84ef214a1454022811108c607ec0f140ff8a92152c52e40f595f6153c5194067822e059c39e85c701fe1cc439a86fb0282169c957835d01ea106c03381770a9e33c43ae81710f521a84312863082e3002c0b8417794be1ee452e406780ce29743208a5a80cf002c20d854f19e2019c0b8c919108606a20a0c11702ce3244520854d1192050437d8735190618a464492391671050639e85c50b8227b4957835d06aa1cf42778747214a145402284b90222118c97b85f903c607ec312814082cf093420e8c70822f292c08b8c910a8e290208bc5430a8a297207fccf31926153c53040e781265434350807d00163e747d086a10c723e6a06fc48b0c2e0f0a065c00b1f3d029e0058fb911e6126412a86a10c2e54cc0058fd30e825662052c00b1c65028e62b87d719d9024e00580931c65028628c95ad0821027613a84210381024e00586a11aea3f0c12a849911e602bcaf695331f7224f47e6406980163b3a025c6251346045a009c4d12965003602584b88017002c8f6809c801701a40498013001a002c050409d80d2024c009800d001604d47a240698026003409a80a7013a0294051800b01963aa40c880688197027405283110145029e04e93270145028609a915c813b004c00580a122ba028c469809d014b002c051801323da456a051c00d00163d0c009800d001604d47a292e3001a002c00989608143004c006813481031964367843e80970bd402585d280a71c2c2b6804b062e174a025c56d1f610126387866d09b5004e024804b0026131c04080530912181c32c84bb001601048ee84631e5a09bc30086a711ae3a3c47a80fe8103004c049800b0082016c796808080a7004c02984bb00164624523888f057e277c050877f00b60982050c6cf0cb252fa040d07f149e448a025c0490026010404985770016234c7968171073e45048369111099a293a024c0130aee002c024804b010244fc8b388d3009d02060258049002615dc00588d301020276027805881030cac8a04069814e43e2025c0490096014c22a84690026010400588d3012a3cb40b88059205a431483f8405224501664698083035a134c372866307b20a8c34b404b80a6115402480130016459c46984d32056010402d80ad1e5a062483e805900163a9c00993fd01950126009800b00921154029804b11a640ac020805b1e5a062483e80b300d24ff489690f680d3002c00980411e5a41f402d818911a640ac02cc4052185012e30b805308aa11a4009939500821a842bb800b11a60254796817112be4774169804b0dae0afc0538bfd0d221a4c4798c011d161df4755404b80e2400c84d840520a9012635080130aee002c0248041272a234c04a8f2d02e20cac83690b52222406c1d590e680931a840098577001644fc6f488d3070d009e36c843717c1007e45788d725aa15ec1764013801a002c00f80271e8a3d0c32c84bb00263864af6807d11e63d04799860111ea235c96a8f468027002c006801f1e8612ec0138f4500923d042ae801300b2124c0254013801600347a08f45099a19642ef8f470da21e8c0398f330692004c28b861510410166006800b09ca)) (q (ReplayFast.packedGroup 6 0x602c8001012a54541bd4095800202549ca82ae812b000404a821b01ca0eac49c837081cb000402c808391a60b2a02cc6e512260162000d395000100ce116831707060e5c1d782c9069a09e4330838f036900b604180188003477415582a911a600b419a8071071200041de95d5264e032c1b7838f085656a2000c2a9005a0cd4469838900660764155841900e209bc04383bb026a140c08e816d048207c4000402d810e04d415482ab01ca24e401640e585520aac08a804109263cb408880e4822b045435082d305524d5c8f0820104b21a440e382e4805b00b41924115abaa1a8422282a90556039408a802d805a25ac1ae411585560aa4350844501ca5754088c111057a2914197836681cb039419241118426291411840e5948a0a32055c3bd27fa0c8a01ac939006a0c8405580af0222016c038833127fa089c072877902190446190877f097619648ee826f02221b3c33e41118642084446b40af89760db41b793fd048e0d740a4837681570c842bb80350d4202ac1b6836111a6016c1bb95e711ae223438b838706cd02ae05580b3064200d4057805b225a0cc2057c32102c2234c2af84bb0aee1a84434805b015e0c3c27d85030082542c19c40af835a0e1c14640ab91a60c842af84bb0aee00d4350822d10d20e7c1a6406991a60e5a01ac087006a04d4469952d053619bc2bb8364806b02ac24c91e10c02373c27d93d502b654b413780610cb2020c01a80e700e212ec3bf867f11ba22d42c484830abe15742ef836f067e099201ac6a105a612648f086012a5a09bc034832104e2235c44e8577006a08143508445110a07fc11c807f0c120c2c36980ab1b9e1cd49ea866f01062ccc28a864703862ab438995d5232e06dc26083a108621e8425340ab831e4f52034c0350cde234c9648394805b234c18b401985f202ac18a802d069e131401c82c3003201a418685e7015e0afc2ae85190f46082c2dc83111136126400f40af89a20c3401c82c301560c5436880ae805b02ac01684930c0e148a077c455098630ac6e440ab89a600e416180ab06021b74057c2f9061a1d2c00c80690bce00e41618779005a038c0688611015e0d1407788d113de138450540ef99b2138464a40af85f20064088849109160c44057834e81a3539c98d80ef09c2282c0688cd881df287c2358cd281570be4269803905860064034802d0dd202ac18687790db61d2c07194e7143e33c4068c73111a102ae37482f909a600e4161801900d20c348e387790db61d2c50f8cf10e5e234201cc039062a198c37284d3003200b423c93930c1e068401fc697007e4e0a01cc02d015611e4779834f00720c42055c0ab005a1bac14e860f02bd02ae05584890d42044417b802d0dd6088c188829d05f2177c23c8047017e4e4c307834f2b6a0fe427d8717023a224c44b88ab100a1564139823b220502ae079802c80730b7c18040198aee10bc075802d05f2038c280830d0e96006418886e90602090c37286cd01560d3c026848f08aa00b408882f7008e00e42f282bf030e26241fc840b005609cc08e87fd1006208c3f487f10caa1804a7384fb260a03443e38942807313841888301048600b408882f716aa18341fc87c7023a295a00cc0ab069e00b401c82f9091657b415f8519061a1d2c134849913de31cc08380190e1903ae269947e815702ac4dc831081570be41868837057e134c016811105ee17943a58491008e124c071950b18f60bac1f440798e8204fc9f5405f8b3e0fc42ce402d847a0c54269805f00d200b49798310805b08ac0558301047e017c03482cd069e0be424580eb057e01340168dc9112e20140358273022a0fe42fa80450a1e063403c40ab80be01a411e89310629017e11e8315059a0d3c17c848b01d60afc28c84c3045605041fd85e10aba017c18086730622013401682411b9244944478893112e211c45f88050b7201ac3d0841b02360484055881b03b20d7c1a382c30c3203bc15c822480bf0b341a782f9091603ac15f8519045608fc02f8255093200ec39e8b35290231cc3a5830c80bf08ac11f82db047a0c5407582bf05f20b341a7831104b2372444789df061a017c219423d859a0d3c17c848b01d60afc28c86a1026a185c1e1855d0622082c18640eb88760c04166834f045603ac522831481d703acaf6831081d710ec180822b047e03ac08882f700c200b412c805f05860a2411e806913ce4c14158897e847b08ac25d806e81d7134417c82cd069e03ac03481350bde0c54245922904560d5c268856304f217bc08882f706020ab411f823d0586180c142945f2602105c334825527f209645814285933625fc24c8258847b575c37283e5134d03ae1ab82f9059a0d3c115823d09f6140c12a83f9062201149818461048210ec1808259050a0adc1568a4512fe03ac18a42b784560d5c18082850aee0b0c15b9201234908f617c822b06ae10ec1808285059a0d3caf685f30c0e3ebc18886cd04b208f421e82c325c60c5418687170bce10dc3be874b0442225221ec66f0c060adc581845715fd10ee50a82c3059a0d3c115821f2bda0c54a2c83108867077c161405f85f21b9418685a900bd10be09a831487cb1b8418642cdac4a0f94188822b04820be424882cd085e0f8e2498a18859b0f9418882f9092201a4249822b0586180c0bd830d059a) (q (ReplayFast.packedGroup 6 0x158caeb82a7055e0dec13a8371071e058c05a8211070a2a9202ec4d1046e0e742139556804f464426885f1237a1a8416981e9096e0174013823702ea06bcaab405d89a2158c0f484b9232217c48de8071021a1b6413a82bd00ba2dd45b8868512ee2de403c82110f9e1f5c5f1405d835a158c26892950d0e1a2c3468864804f2a1c26885f1237a1a84169802707e616ec1c78163057a01740ed8a90804f09fc54384d10ac617c48de86a105a607a425c8027071e058c05a8211128a1a34542421189a2158c0dc947f2aae108c38840b58ac617c426880b5170a2e0c3ef87d7170e1a145c540b589a2158c25c86871f5d009e13f84d10ac612e435085f1237a0dbc15e8437016a009c3438b6c816b13442b184b90be2084434282510d1a0cb405a421186c2158c2f884d1252a510c9f541e9a32213442f891bd0ac60214108822104fe089c0f4836f0db20af421b8225137a264c4d992510b4625dc4e08979076626ba0f4c27f237a0e3c1128997139a08ac4e581e90d2651fa115c7df0fae274492889d4844f1ef44f89556844b0af421b89b1248226ca110c07105220af403c874b137d084604283f3021a16ec0b182bd00ba253c0edc18d076d075e05483cc839b14941c883590f61070604992e30529068607c8a0c82db179c17e416983c609843d183e082ab16ec15787a304c903b6000818907b205b446983b481c306a41188ae90495037e37581da8177133c11881a909a2092c28c86a101bd02de04e803507c1027600083e680731154261926a802f005c04e8261142a0ef401c80a5097a02dc2b7936b10520f8411680ed02d63cc40cd880f064623b423c81c1067502de01c80a5002e098450a85f3016e072c1f0809d0bfe12f41de81e305a60af40cd80e10f320c8a05bc0170376098201cc01704c228541de84d1013a0cac0d189890ac64644116833100720db41c7805d07c236e437286ef044a274202ec38f02d200bc15e82ef0806214a01cc08501760c2200bc5a70072005c26984cf07c20cec02e80a50bea281ca2681cb24fa1cf428c892103c501760e5809d097a005c267833b09a60f8402e822d02d6140c9e2405d802e133c19d85190292134c1f084ad098200e49a9819d03ae4f3200bc09d0656068c01c80850b4e02dc259855b0ad2501c05284bd02aa1b948dc869704de072c3bb8017226e178414b822d0912124c02e833b0e7a13ec28c8581196a32c4459863b059d055601c80b70ad20cac0d194070ae212cc0428155045a0f84052809d0b4e072c89b850304de1a740f1876d027e540c3d1874b195d05561f0809d0ad2029425e855b010a169c02a81cb067626149e640bb8bea216a05bc039010a12e433180ed0cca199c04e832b0346169c0e580b7045a44dc05285f5039902de20483c1017602dc29395ee81db027413a827f077a0cc40aa81428073068405285f506da00e419880ed077a15840e581e3086e17943a586e104220f8426487a30fc6246c446889b279a16e419d85170691084637285a919a5068604e803906620db407683bd039617840f1877d087210dc3a586e1044222da076c09d0dd6244c19d84c301da02940d082c107c1068604e938906461fd40f140ed8dd60cac0d1893110c600741f08323107208b201cc039012206841de832b014a1bac0768446834300e42d381a1077a0f84af186e907b60a8439b938b0cc61ecc06d41a18aba00e426483bd013a0a8437584bd0bfe244c0e5833b0bc211542d0888f279900e60d08211044600e402c42238bea4ada01cc1a10396000401c83e10b4e12f42ff822306464e4c29184fb278a0cea111c001007212f40cd83e0842306841f0821103c61e8c25685a7096a1db436680010072072c3a585e50446024c2fa95dd0e8210d2111c1e303961d2c2ff8223045a062cb138ad8844712f42f2913729460ba443688b684230cac25981a10b4e088c2bb910d095a072c1f085a70dae139c249847b067618744ad41a18422068433186e509a60b6c25c832304b208fc4c682258dc2078a111c1a3014a1e4c4174211896a169c082c6630dca4b8c489801702090276000831080db1de436d874b0ea20d12004c09d001201b2100d3a70b7107fe2ae84bb1d1e007a0c3c1490bbe48a40a485df237a07fc0c3801883ff05242ef81ff15c60ce20ffc1490bbe46f40d485e3097a11a422a82a304d607ec262865902b20fd4a1b95ed111e1c5c0e5415f800202a400c41498292057c2f081a883e302a415741e58666072a0dac0a907cd061e0fd80350545058625e802910d223fc146415f89a205241254157800200d4126414989a2178c2f3826a828302a41324121871e0b9a08ac21b1d1e0822072c4bf032624c4b12811501ca235c090867f0cf61ddc36681e51289048630088f30839039625f80e511c220441b4811b88aa046c1b6822d19362624130411ba5e657a496f84c1075e48341cb4115897e0e04104833b03c24b7c095834c82230e04475820881cb03941b883e1193657a415d40e583263a3c2ad89450d9e486206ac5a70bea281ca26817d01ca11a408882af06f626ec1f7926d0f16141c3d894fb2aca0a9c15185e50a32035462441118bea281ca268731010a134c498842d0b6a27941dc815725ed039605084d3126210b41cc8244814358941c040958986028202cc0931d61) (ReplayFast.packedGroup 6 0x17cc0068049048a11e424983bb066a096424882410de50126013802f00920abcaf680170be6134400684690e2e123c44788951162208c3f88faf0d9a16ec1dd81590bce1d2c1b781312652092427d860126060e22024c1bb005f00bcaf68027001a042c024816510c20dba024c02f021601242f995ed004e003402e83bd06de00a41dd84bd0b761de42f3874b004a06ac1c480712c4e014a02ec02f02160124af684d1001a15dc14780a910c23ebc0e586cd01321de4aa385e70e9622dc09788df045a077c9ba9627064618040684049abda009c0da83cc805f009c01781d7005e009c0f8802f01520034013804910520e240b585f30ade13440d785d90f420214184876b252a573425e81e101020cd4089824480930f1c054800d097a009c1b791f1048900beaf683e707c257b401383bd0da60a3c00684bd039600bc414822d0a06262c0f1402fabda009c1de800d078e0db42af85ff0cb20a3c25e833b08aa13147478851100e217c04780032369009e2f984d1001a2854013821f09ca1224af6849307ce0f8405b833b02b212ec00c84c502020db2013c02700c2285416d85f3001a00bc00c88d308a2004402480af05e901262bb8049006a03b40f981fb03120ed43be816c809315dc11782a306f60b2c25d8401080a0092017c027142a17cc268800d0052087c7d784e50d9a124c0ac8415005e012411782a306f60a9c2f380bc8093157c0b081f303f60f3c0c486e727661c5a017c2f506e223fc1bb4027848e0064014800d097a17cc2278971142a134410f8faf09ca1b342448493004e07cc17a81fb045e0f3c3a587170c2e157c0b285e7111e225440488b10fe2023c2c1932903d613ec30094e70429009e26885f309ca124c7d786cd043e091c00c8029001a12f42278971005e0a6402380e32b6a01242af8165004e1de402e86592979017615185e7004a1d2c165805383162afa024c3f507e60dc41b385e70e960362017c02f06e20d9ca2c835c805f00a425e855f02ca009c3bc802f246e551c0c3402f915e22e408a88110f49009e1538869046100962af8232801b003426885f3004a009c8de80750381009e006802507b20a0c25f85f309a257b405284e5004e124c05482d9096a0cdc065804d043e0a54040945907da1e8410186010bb2174c07b94e6804f0034af680a5004a0f6425f85f309a206640a884e509260cdc02980a90196087c14a8049010251643e887a10406156c2ec85d301ee53a2012c00d09a20b44016801900020f6400883d100b610a41a9879b04c60b640448256801b0034011d1ed003100360138025001a00bc011828300b9008e2f8950d043e1344a3f800d004e021c2b1830300ca01dc1ba8023071a58946b84023804600540c981b7011a0ad4aab81dd043101de011801512ee4fac0c9808d08ae4972032c4d128fe0c1418185f1043e01e40068085002a006c936807703a60744113818d00ca28b41f981a9021a078c1db811d018901962cd81bf03da47640d4405d8be2087c03c805d135224cc4d0854d012e06a202ec5f11342087ca868a4d00ba1d044d48065012f1f743e19247133209444d64065835214d424992af133d017626885f10ac616744f380f906ea5894a7d402f89a251fc0068025004e021c2f88283005e064c11382b31342265c0328999075a26ac2cd899d00ba06dc0469557132a495c1d3899305c601c202ec9991342169c0e889330a8217a446388a709da267c2e8805d135901960c984d128fe005400d81b90386069caab893305e249644c9807712fe019417083bc805f009414184d1001a021400a8021004e158c2f89295010e169c4a2838d0e621d040178aab134225344d4812b012e10443cb81a70ec6555c1c981b103664ef4074409786fe265c4a683a507d626541b5871f065205cc437813d0a3a25a42f481bd255900be268947f001a158c4a28777004a0a0c3668085012e00bc0959570812f00341c685f1039e1344a3f87410ac625143bb80250d9a021400d84bf012e476428d92270d76121c4c48389069a197c95f80a90236235a04bc5bb013248441db405d8f96040a006c607001a13442f8856300ba174c35f8fae80bb17c40068079092657b42688563097219a40948931004e4a5402e81a10722149435f86c304ba025c1aa9300812f4b74313405d8be2064c4f3805d06aa4aba006c0270be2181c24984d10ac6003402980490399009601380b501fa0f3413a84d10ac612e40f983ff010e17c40128707025219a47d786b92aae174c0d782f5074601740c9821103120acc04b405d8ac6134494a805c81fb13442b184b90cae17c410f822f28fe1b34af6962507ce0f3c029843f00921e841c840b5804e07cc2688015016a0f3410f822f28fe198436695ed131258940a383e703f60ed416a83cf0e96047421f896312861e840db9556816b009caf681b480bb2644277876e804f464402e8a8709a217c48de802702c603f4aeb84b7054e0abc1bd827506e21ec41c78423016903f601391910be203f4971837a81fb17c426891bd23220174543802702c64b8c13f82a7055e0dc421b838f1396265c21180fd06f249a4a3f4163804e464402e8a8709a217c48de95570366058c0cf817506f5067e372819e82eb0a9c1578371086e0f5c1c781b91395058e013919100ba2a1c26885f1237a)))) (q (q (ReplayFast.packedGroup 6 0x169c249834908f2238c12c814d0f4602a419a83bb048212445a1406980ee000c00b8027003212f402c805d0aba01a43e8807105421bac01484930672050c04f844f084a0e2c0a79393018613ec0b580cc80ef000c00b8027003212f402c805d0aba01a403882a10dd613242d388910cc2226403b849301c101de2d387a30daa09b4513407180b201a40018017004e006402e84bd0aba1f440388a19067101c625e855d0fa2169c24882a10dd609b415086eb089e2a9c3f391df099e17ec118406980ba157402c8027003212f40018029002e1f44034816f04fe023c40688b5087208c4013801900b2017400b8003015212f4014806902de09fc047880d116a10e41f185ba80d312f42ae87d1015201c41f1828c80cb481c457405d80b2009c00c801700060174032800d03220fdc13580a90e2e099444b86eb100a01a414e860f017e011c9c995b5075e1d041e2862680d3000c00b802700320174032800d0152099438b888f10121bac0e4850509460a84227838a80cb0034133405d804e006400183e3001a050202cc01700060034126855d03f6124402c83cf0692124c0fd824d03e605ec471953080b3082c0f94053804e01260048018804f4d5c0008017006a05e417a88d3076a00340ab818f0312009c02983cc804f00d400093fd1072085200bc003002e006401382950546012402c805d031e0dea02ec15b000208bc25d877f004a05e41b84059802e4d5c00c4049802e020c00c4027802e008a00ec1970031005e00b829500120abc0018027001a0aec15185f5237a133c1c08dc9112e20143758195021e007443182cb1032086a013c017052a17d400682a3032a043c001822f014258940268027059647bc2d2850f0c1a11ec09f821b11960b141534027801a0aec00182a30012005c14a82af0142372444b8805111e202411785f5021e0304139897b04760dec227926d032604240e7946502760d2c4e380d52ba1005e1518003097a005c117800d0576009c29d8380804f0a8c00682bb0bc208bc0928523008a0a9c10d82cb0526079a00bc2a300120abc001801706f605bc37584bd0052003415d89130aba17841c08455098637243d3888e802f002415782a10dd612f41518003001a027c2278aa70576244c114855d0bc20e0416e912508aa130c6e48657033a223c8cc85a129620752004c0a90007009c00c801707ce01741de828f001a098432f80490662000c05281e3092a10e2001c0490662005c1f3865f004e006402e83bd000608b40f186df041d000e024800d04c2000c0c0836d0ac20022024c01707ce197c013801900ba0ef414784bf0006078c36f8059014a17d40c9944d2786167c3bb855b0cfa238440883690091016600b83e700ba0ef40f186df0cbe009c00c828f001a09842ae8207009308b4004c05d077a003413080270032005c1f380031b864c0c19d86010dba03d2001c065002e000c00486611d75002600180650cb20f82001c06507c201640018489009201a436b8008800700341308077001a016423480030e7a17d40e5851918da17940f1407780b2122c0e540598676124ca9a8003804e00640328059001a005c25e8079000617fc042807704c2072c2ae805506764f3444781f707cd01de03b8058800701e40328059097a01a427d800d002e000c75a8ea726da22bc45c888d1022252c7398523279a3a72001c069051e019402c84bd09f6000c047880d116a021c9b681ca810f0034130400380f2019402c84bd001a000c00282610cb201a42ae84c910a2217c1ef407980ca0f8203bc027003205ac116406980ba0ef2032c05d077a0124006832b034609840e584d300ca02942fa81e30e8217943a58a0b07fa14242878abf025608b2032c4d30092005c1f3800d04c2019427d81e30dbe104c300801707ce078c3bc800d04c2072c2f085770e8210743a580d080cb017400b828304ea3a0a02ec01707ce072c0f1800d04c2017405287790db6009c00c84bf00ca22dc17684fb0a0608b46e1865f242a0efc19d406583c6017405287790db6009c058801880bb078c0138019097e0034130805d06da15840e585e5126258941f081690676196426484550a32080202ec1cb001a078c02e86e903c609842f281690ad217d4b12817d289a0cec39e851b2985017636d800d04c224c42fa83e10626072a004c2bd0c2e0022024c027003100be0b3873d022d009e01380ab077a02dc0ec800107ce09f426986e909d2177c469822d27fa477414f81cb083a0cc40fa88451096215c45a9497058e0e3c052818506d9009e000809d1552521c0528aa923d209bcaa981cb104e05e40ad88d3001a48ac25d8a6d07964afc46e88b50b1204dc28181211c79004613d8208801b0034af6802f003200047d7801100b64d5c8ee86cd02b609bc01383e706da04841984027805e00649ab815b00b600444698001004e003402483cd07120dbc03883bb09761dfc0124049805e006430384930022234c000800d0486017425d804880bb0ed417a83cf03f60924983827280a7000401a83b505ea25ac0c44049805e00648ee826f26ae056c7d786cd00b60044469800d000201240c48291021a0ddc1c1877900490126000804903f604841fa40498002012417a806906c60fca024c121076a07cc3be8024805f57b40178017015257b40178017004e) (q (ReplayFast.packedGroup 6 0x5402e805f00060b24015802305b2157426986e9233613a422b845900ca12f40b58a2303f6198c078869680cb00b400c810500b63cb49fe81fb0502108202fc02300ba130c22a88f30c0219cc1dd849905b215740d4919d0dc207ec25d942880bb005427d845500460b6415182c9001e157424c805d03f6000400c84bd02d6017c2c185e30351017e0008019097a019202ec55d097600d400c816b25c222bc2c1803d8bbe0524272402786420a5200ac02304aa005400782d8802b0b24011801500320004a7e91dd26ae1804137815b03520b641e481fa802b0954001802b09861154011802708ce005401e40278046009c12a80030056130c22a803d85b215740b58105097a288c0fd402784aa000c015804d09861154042812b05b20fd42ae84bd0166288c89981fb0c1e0c7a011c027004605fc0014023804600b4013803d12620c9a01ec023005a00f400680270bea24c402f40238bea01744798003007a008c0138931001a0c9c02fc4d30152139413283bb048a16ec24484c30a320474026874b0bca0d0202ec5f5007a003401384d300e61ba48e384e50932115c22d800300ba041c3e392c900320ccc5a7824304ca091423a85ba80bb009c26984e508ae12640068073238e1ba402e803d00f22924290847b27f6068402f81d080f3000c1dd80a9004501ce809802680bb00f4013800d00ba126403b86e50cc6134c206405d89a6198c25c82970172163422f403d804e124c2804027807a009c00bc01710820e02013c03d00ba589410480270aee04d42fa800b09323bcc2cc405dac4a00f40138245047e15dc09a8245050e00c400588f30c02231201ec05d007a009c0068577026a185c23485f500e602a4001825511e61cf4a998079091642bc63b85370a6a28fcab28c8a80f317d418e88f3140215dc09a86ed1de61a3c11186912ac206a41458bc1175e1f3c5e1407380e6002a02ec03d0aee12640058134807b11a4006801705760954151873d0916005c24c8a010d9a0a8c28c92f30e9a179415340278bea003403c84990076051c013803d05760a9c11a82a2807b009cb12807911e654cc00682550e7a1264040803d049a44a40fd403d810201e4013805d23da006425f803b0932051c500962511e654cc97982550bea185c041815b0b36078401e81c3060e01fa01ec6590d9a1304300803d0f421ab447289df05060d4201ec03d049e0c0c14182130d4a2f1201ec0bb007a19ac152864d0145020e01d8499028e4bcc47991ed00320b6c04885f5245a1c048d3821d049e26ec20884f880bb47b400c84bf0cb2126450086cd0bea0c74479860100c20b6c0488193128a1ddc33b88d7113a584415c85dd12ce55f414180e4804f02048f680192c4a17d400683cf0672099c1c0823100ba17943a587a3004d01e68f68078810347b400c86eb1402126400540798016006203bc00100324b8c005404980020122039c06101ce0aba038c65f051e28a2034c8112af100ce0498294803f0064030800b80a6589400180a9001a005c0058265048a0eec2648dc9112a23b42dd81550c2e082c36a954a8017007c3758053001a005c0058267067217d4a3f8a01095e01a4118872724fa1202005c01f0dd6014ca3f84af0636014c00f86eb0bea51fc5008069095e1c9c256822309121e44005803280d312b42ce845721bd00ce0068017000649f4ad180690b3e51340ad80330e2e223c4048369093e01c436a863f087e070c3d180c70e9609aa038c1a91512084a034c4fb00d206a41098a89076d01a638b8893115622543f886170daa01a406b826a80d3112c3a580550482194a029c00f00a60cdc007800d0006005c12d80d705a1014e00f80030152003c1f180ca803f000c006800f002e007cb12825b05b21244249834911c60b440bd9530803f000c006800f002e007c12d83d9066e01cc168401f800602a400680170bea007c1e78267048a0ce436782310f461794189874b004e01740c6850f12ca2422013d26d0326113c96281cf29da336a00fc017003e009c36a81f2804f003400b8003157609343d181f2803f000c00b80a9001a02040aa801700061c5c44a88ed2c220ae425f848f009a43842ad808128b21b3c32c889311561fc444789df0c2e17d40548091001a007c03985ab0b6605c40d4821323de51541db84fb023a154a00fc6cf04d60154125874b257a194c534801e801f003c02c8003004e006400b807100a600340e4802911fe128c1fb866f0aee0bfc1d7816b0052148c133871707ba223a029c00f00a601a2038c0270032016414980170cb212f400186cf0c060f4a034c00d04c9015600681c8803f0034251400f802e01640138019000612f4034801f063e0a4c36786030482003c1a8401f8d9e19642ae84bd05ba178403484c900aa1e8c038849306921d3c00f405580d219642ae84bd05ba01c424985a7092201dc394892700aa084c1db816b03c101de03b8293042501de46b85a70cde44dc1a88603024a011418b4071897a0824149860304820444007c00f25c2235a034c55d0b4e196425e852300e20b74118855d097a01c4367806880e321a419c40698f46178c3bc874b0fc2247445889df01160b5a02ec28d069a07f4118405980d2000c00b8027003201742ae8059029a02a41dd820b0489016602c80690006005c013801900ba) (ReplayFast.packedGroup 6 0x7e4698018801f007c01181fb001e19cc151812d06721264006826b03fe06a2007c02303f6007c00780272bc60ce2013c455001a09ac0d4855d0986048a011c4bd004e008c001800f003e578c00680290cbe049c3bc80e08053009c32f84bd004e008c001800f09a6007c37495e3001a00a42bb800515d2038402a80d300d900a62bb800504621de4036812701a60822011c005274604cc00f8037004e00342bb849904aa103c339803d12ba13ec39e837d2bee006cb138703147607bc886802309721b3c26f802e804f007c0068577000a0114013849904aa23cc06e867302661cf444283cf045e589c12f4027801a09342f0855d003e12f40028003001e134c37495e303e60d0c1e7804d1b920b7404a88930cae1e8445580c926ca112a011c21b06e200c41498406803f001400f8023001a09340138003093209544798133274601fc1e7873d0a3200cc0148205225d00a6011802700061264002813300fe08ec00f81f327460f3c4798601001a09341e6814b045e1b64179402783ae008e141801f0046000c25e80a9001a09940028045004e542c01540278046000c00f84bd015200a400682650bc21244002804509f6101c1b7802708c6124c015c53b0489009e2bb800508ae16ecb1380fb1151008e00f802304aa13ec4798499000a003409993a300fe009c132824505da22cc44f844a804f08ec300828f26ea1b7c20988db04ce22842459342804723cc300800504aa144c24c801f097a15dc2dd828f001a04cc9d1895d049601fc9b982310e7a006c2ae845509861464a1282a709a6052c46885db040a29b45d5401f83f60eec006828f04d6079412a88f309f6180420981a8802b09540f240118ab615742af84b9010a0d6a002c00d0046001400f8023000a0ec400a8011004e0064015804f066d00ae12d802d0006372444b880504e6090c12080cb27fa080a013c023000a00441ec825b02a20ec400a8027000619cc12a88f301962ccca36860106e6252419b865f051e12fc36e825309164cdc46d889f02ba0b42013c023000a096c1d88015023a009c19b848d0a32372444988ab10fe0b42013c023000a0096af180748023008c00280010032004406594a5001100460118005002a096c1d886732712000c1018241004a19cc00182730021009633980030ff622346e48011abc60cda003c913066d001600a80050022000c0138001003200a40158503023a05ac0129389006a44dc79881c91016124412087ff104a001c0354035804e0054008800300560094372866309a609bca3186992bc6107a012c001003205ac25e86e50cc6134c01a826f28c6466434c87772b96009409c80a906dd00d689b81408057009c00a8011075e000c0248389092217842ae86e50cc6244c1a6804d012a01dc3d0919d01e2036c34b40278022000c00a8027075e0ed42ae84bb005603bc1a6402b804e0044001849300560064054881d071100ae011804e804f0044001802b002a047428180270912124c01a8267049a013428f81c9007200649fe826504861b7413987fd1046047c12484a303060d6a01cc063049500d6001802b0a0615742f081a5079e00d44828018806b197c25d8003006a091436e806f03f20824aa9828c806b12ec9fe91dd04120a7c093877f0519009e00a8011000600d440e80390032373c01180150022000c01a881d007200648f0946d004e0474269803b23ba4d5c2729367040a07142488243146900ee40e8023009e091201cc0a9226e0a0c1e64035802a004400180270056134c133824d0976010400a84910cbe0fdc011827700de090c36e81c9008e4c6c028860108fe094c30a83d4804f20740d2824d0cbe0134246802b023a147c01388890391009e126826509761b7413b82430cf623641394011802a008c339825511e6126439a86010a2a13bc27889490022009c01a8265233a00b412680190dba01c201ac499233a19cc0168019226e00ce1418275079900b626980ac8023134c00a83af069a0e242ae84550986146424589e90972198c06783b4800b008c007807d0076257c00282bb001e0ebc013807d04ce0054008824d02ae00641d788f30c02026a008c157003212f401388f30c02126407981c9028a128c0ab8019033609ec13282a10c910016007807d002a095439e803b0932008c0198005069a14644af90ae800b00cc0028015001e095401188f30e6a145427984f100fa1cf4a36803b0932004401680190b9e000489483ce8023003c01388f300fa095439e84fb0076126425e9137009600d41e780f3002100d69b688af113613242f0855d08aa146401c8a9b0b72195c3548cbd1966280c3634033800a00540078499059608bc00080f3003229fc10d40058aba003c12a801500fa13ec25d800505960e0422a84c3004e4d349b6402782b605ac9ea8018800b12ec00a85e10aba003c12a802311e61cd428a84f309e201f401a8019000a056c0b58165069a0e5c0fb8153117a067410b4005806a006432c84c90976003c12a801509f64db493588b9000a01a200fc033004e007a00ac01504d5010640e8264802b005419c80150082016c02e95e300460eec054804f00310176001812d0671016e00788410671010601182d8802b130c01182d900be000c00a83bb01520064000804100b63cb48ee81fb04de108200ac4550986))) (q (ReplayFast.packedGroup 5 0x1c234801b00090046004866309a6001c2348005002e0a84008801b807e4c0a008c009002e0a84269866300220b6c04880070ce2000c026848f08d2000400c800501b604e434a87a1082a16a405c80210036255422b883c8037001c00491bd038e177c4f181a9012a092a00bc4d30012198c003846928c6107c8dc40138ce2000c00982590012000400c80a907760cd4120800d020a16a42dd874b131d004e00480050782134c33194d9000e11a417d860f00f61a5a005c015000e11a400480010032004ca9988f30015004e00380090cde004c16c82a300b23bcc18f8017148a0eea00bc00900020064779831f006200140bb80ff0932010c333800708aa0e6c06f84d1052208341354013800e11a400480010032122c0098295014e002a009c007091600140228469001219bc02c849904aa004c2d385190e7a0f0c63886330c5e2cd4a408c72802700243378059000e122c00b80130575005e24c80070c2e322436a86d70b7600241cd84d104950056004801509c2126403b4015800a0024b1380450dd61b94003846901e6118ca998691002a0a8c1dd8a45063d005600486eb0dca001c00080190916005415782a704361d2c1438b9a802b001c24580090dd6000400c86170c92322c3a585bb050e084a003c005002a001c00b8dc50701005e003800d001200146e2833d0231001e00480170dca001c004801709a6000400c801b0006003400e849304ce007c12291bd271203c411882090ece1fd4150828c803f057c004401da33a002200dd4a50011005e00b80158d4200240008019002a04b40054015803a003400a86a10012000400c866f000a0cdc19c824500b21b5c24c825511e604cc77996270462257403f873d0412019c51d801b00ae4f1c14384df06321a443b6861a803b005435080090cde00143758913066e0ce402c84990266589c11886d500cd0056350800f8012000400c800525be002a004c005003a003c96f800b000a003c00492df0006007449881d68013003c00292df0006007400a84bf0012007c22a800d00463724261888f0bea47bc2ad941a804724c4132401f8012003c0028dc512620912004c01d000a003c96f8008801f0054007800d04b6008c19b8519003e000c12a873d11e6126424591c7138a0b42011c01f025a000a00fc01f00c2014c00e401f801e003412d801d07b212fc0a88015000a007c19b8dc9111e277c42380a901960b44141865f06be1b6c33e820305fe10a200fc00f004a007600f8004802b003c00282d9003a003c16c81fb097e0014287801525be000c6e28339009a476c244800d130224c413583f525d60a8a007c005001e) (q (ReplayFast.packedGroup 1 0x5400580070012000400c86710006004416c800d04b6372444788470152032c9c48017040609bc15083a900350046009800d0021006e004866309a6) (ReplayFast.packedGroup 0 0x240028001000624248ed93d90c0a587c27085a48007000400780eb0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37846 : (runProg 6 (evenMask 217) (s37846,get4 s37846 0) p37846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h80 h85 h98 h102 h104 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37846 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z7229,(R u1 Z5 1)⟩,⟨Z918,Z4626,Z918,Z918⟩,⟨Z1550,Z5579,Z1550,Z1550⟩,⟨Z2541,(R Z6686 u128 128),Z2541,Z2541⟩⟩,⟨⟨(R Z193 u72 72),Z3614,(R (R Z7382 u108 108) u128 128),(R Z193 u72 72)⟩,⟨(R u21 Z1104 21),Z5085,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1813 u97 97),Z5774,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2779,Z6824,Z2779,Z2779⟩⟩,⟨⟨(R u91 Z541 91),Z3861,Z7676,(R u91 Z541 91)⟩,⟨Z1238,Z5320,Z1238,Z1238⟩,⟨Z2129,(R Z5958 u71 71),Z2129,Z2129⟩,⟨(R u121 Z2935 121),(R Z6931 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z704,Z4266,Z704,Z704⟩,⟨(R u91 Z1425 91),Z5441,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2350,(R Z6164 u71 71),Z2350,Z2350⟩,⟨Z3180,(R Z7065 u71 71),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7262,(R u65 Z28 65)⟩,⟨(R u27 Z941 27),Z4711,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1585 91),Z5661,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2644 u116 116),Z6729,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3668,Z7509,(R Z326 u5 5)⟩,⟨Z1136,Z5133,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z5800,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,(R Z6855 u128 128),Z2806,Z2806⟩⟩,⟨⟨Z585,Z3891,(R Z7715 u108 108),Z585⟩,⟨Z1321,Z5350,Z1321,Z1321⟩,⟨(R Z2217 u108 108),Z6018,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2952 57),Z6980,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z738,Z4342,Z738,Z738⟩,⟨(R Z1498 u85 85),Z5476,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2379 u102 102),Z6394,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3211,(R Z7113 u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3460,(R Z7292 u128 128),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u52 Z1005 52),Z5017,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1631 u16 16),Z5713,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2661 52),Z6752,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z459,Z3756,(R Z7547 u108 108),Z459⟩,⟨(R u21 Z1160 21),Z5176,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1958,Z5832,Z1958,Z1958⟩,⟨Z2841,(R Z6884 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z634,Z4106,(R Z7780 u108 108),Z634⟩,⟨(R u27 Z1363 27),Z5380,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2236,Z6066,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7017 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4414,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1514,Z5500,Z1514,Z1514⟩,⟨Z2409,(R Z6508 u108 108),Z2409,Z2409⟩,⟨Z3269,(R (R Z7144 u71 71) u128 128),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z141,Z3525,(R Z7346 u108 108),Z141⟩,⟨(R u21 Z1044 21),Z5053,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5749,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6776,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z499,Z3817,Z7640,Z499⟩,⟨(R u8 Z1207 8),Z5220,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 Z2054 104),Z5854,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u52 Z2877 52),Z6908,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z678,Z4174,(R Z7824 u108 108),Z678⟩,⟨(R u91 Z1392 91),Z5408,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),(R Z6114 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),(R Z7041 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4538,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1534,Z5538,Z1534,Z1534⟩,⟨Z2436,(R Z6600 u128 128),Z2436,Z2436⟩,⟨Z3285,Z7176,Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,Z7235,(R u1 Z10 1)⟩,⟨Z924,Z4658,Z924,Z924⟩,⟨(R u27 Z1554 27),Z5591,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2577 98),(R Z6710 u128 128),(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u8 Z259 8),Z3619,(R Z7387 u128 128),(R u8 Z259 8)⟩,⟨Z1108,Z5095,Z1108,Z1108⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨Z2784,Z6830,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3868,(R Z7681 u128 128),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),Z5324,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2150,Z5974,Z2150,Z2150⟩,⟨(R u121 Z2939 121),(R Z6952 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4290,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u91 Z1429 91),Z5451,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2354,Z6226,Z2354,Z2354⟩,⟨Z3193,(R Z7084 u71 71),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R Z7273 u108 108),(R u1 Z36 1)⟩,⟨(R u91 Z967 91),Z4722,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1592 91),Z5690,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2649 52),(R Z6734 u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 Z365 8),Z3726,(R Z7515 u108 108),(R u8 Z365 8)⟩,⟨Z1140,Z5152,Z1140,Z1140⟩,⟨(R u37 Z1885 37),Z5811,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,(R Z6867 u108 108),Z2817,Z2817⟩⟩,⟨⟨(R Z590 u16 16),Z3947,Z7720,(R Z590 u16 16)⟩,⟨Z1330,Z5360,Z1330,Z1330⟩,⟨Z2222,(R Z6026 u128 128),Z2222,Z2222⟩,⟨(R u121 Z2974 121),Z6986,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4358,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1502,Z5485,Z1502,Z1502⟩,⟨Z2383,Z6458,Z2383,Z2383⟩,⟨Z3237,(R Z7119 u71 71),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7313 u108 108),Z88⟩,⟨Z1018,Z5022,Z1018,Z1018⟩,⟨(R u80 Z1640 80),Z5725,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2665 52),Z6758,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z478,Z3762,Z7552,Z478⟩,⟨Z1173,Z5180,Z1173,Z1173⟩,⟨(R u37 Z1972 37),Z5841,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2856,(R Z6890 u71 71),Z2856,Z2856⟩⟩,⟨⟨(R Z643 u5 5),Z4122,Z7785,(R Z643 u5 5)⟩,⟨(R u91 Z1378 91),Z5384,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,(R Z6075 u108 108),Z2240,Z2240⟩,⟨Z3052,Z7022,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z822 80),Z4462,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1519,Z5505,Z1519,Z1519⟩,⟨Z2415,Z6524,Z2415,Z2415⟩,⟨Z3273,(R (R Z7156 u71 71) u108 108),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3563,Z7351,(R u8 Z160 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5067,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨(R u101 Z2738 101),Z6795,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z506,Z3822,Z7654,Z506⟩,⟨(R u8 Z1215 8),Z5234,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z5863,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨(R u104 Z2895 104),Z6914,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z688,Z4194,(R (R Z7831 u108 108) u128 128),Z688⟩,⟨(R u27 Z1397 27),Z5415,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),(R Z6128 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R Z7047 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4558,Z894,Z894⟩,⟨Z1538,Z5544,Z1538,Z1538⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6642 u108 108),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3319,Z7182,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,Z7242,(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4674,Z929,Z929⟩,⟨(R u27 Z1564 27),Z5612,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2587 98),Z6717,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R Z294 u72 72),Z3645,Z7395,(R Z294 u72 72)⟩,⟨Z1112,Z5103,Z1112,Z1112⟩,⟨(R u52 Z1838 52),Z5783,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2792,Z6836,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z558 91),Z3876,(R Z7698 u108 108),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),Z5333,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨(R u121 Z2943 121),Z6957,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4306,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1457,Z5463,Z1457,Z1457⟩,⟨Z2359,Z6270,Z2359,Z2359⟩,⟨Z3203,(R Z7090 u71 71),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7280,(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z4730,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1603,Z5698,Z1603,Z1603⟩,⟨(R u52 Z2653 52),(R (R Z6741 u71 71) u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z406,Z3743,Z7520,Z406⟩,⟨(R Z1144 u85 85),Z5159,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1897 101),Z5817,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2830,Z6872,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z596 80),Z4058,Z7725,(R u80 Z596 80)⟩,⟨Z1351,Z5370,Z1351,Z1351⟩,⟨Z2227,(R Z6032 u71 71),Z2227,Z2227⟩,⟨(R u121 Z2978 121),(R Z6991 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4374,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1506,Z5490,Z1506,Z1506⟩,⟨Z2392,Z6474,Z2392,Z2392⟩,⟨(R Z3259 u128 128),(R Z7125 u71 71),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3506,Z7332,(R u1 Z100 1)⟩,⟨Z1029,Z5032,Z1029,Z1029⟩,⟨(R u80 Z1649 80),Z5735,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2670 52),(R Z6763 u128 128),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z483,Z3795,Z7559,Z483⟩,⟨(R Z1196 u85 85),Z5185,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5846,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2861,(R Z6896 u71 71),Z2861,Z2861⟩⟩,⟨⟨Z665,Z4142,(R Z7790 u128 128),Z665⟩,⟨(R u91 Z1383 91),Z5394,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),Z7028,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4498,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1526,Z5510,Z1526,Z1526⟩,⟨Z2427,(R Z6574 u108 108),Z2427,Z2427⟩,⟨Z3277,(R Z7161 u71 71),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z177,Z3572,Z7365,Z177⟩,⟨(R u21 Z1096 21),Z5074,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1788,Z5764,Z1788,Z1788⟩,⟨Z2767,Z6801,Z2767,Z2767⟩⟩,⟨⟨Z510,Z3827,(R Z7659 u128 128),Z510⟩,⟨(R u8 Z1221 8),Z5288,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u121 Z2096 121),Z5869,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2918 57),Z6920,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z692 u16 16),Z4222,(R Z7836 u128 128),(R Z692 u16 16)⟩,⟨(R u27 Z1401 27),Z5424,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),(R (R Z6143 u71 71) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),(R (R Z7052 u71 71) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z904,Z4582,Z904,Z904⟩,⟨Z1542,Z5550,Z1542,Z1542⟩,⟨(R u80 Z2465 80),(R (R Z6652 u108 108) u128 128),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3326,Z7203,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R Z7247 u128 128),(R u65 Z22 65)⟩,⟨Z933,Z4690,Z933,Z933⟩,⟨(R u27 Z1571 27),Z5636,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2604 52),(R Z6724 u108 108),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u8 Z305 8),Z3661,Z7503,(R u8 Z305 8)⟩,⟨Z1132,Z5112,Z1132,Z1132⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5788,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R Z2802 u102 102),Z6850,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z569,Z3885,Z7703,Z569⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5338,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2175,Z6006,Z2175,Z2175⟩,⟨(R u57 Z2947 57),(R Z6975 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,Z4326,Z717,Z717⟩,⟨Z1483,Z5468,Z1483,Z1483⟩,⟨Z2371,Z6366,Z2371,Z2371⟩,⟨(R Z3207 u128 128),(R Z7107 u71 71),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3447,Z7285,(R u65 Z64 65)⟩,⟨Z985,Z4989,Z985,Z985⟩,⟨(R Z1627 u16 16),Z5705,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2657 52),(R Z6746 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,Z7534,(R u65 Z441 65)⟩,⟨Z1148,Z5171,Z1148,Z1148⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z5822,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2834,(R Z6877 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u80 Z608 80),Z4082,(R Z7732 u128 128),(R u80 Z608 80)⟩,⟨Z1355,Z5376,Z1355,Z1355⟩,⟨Z2231,Z6054,Z2231,Z2231⟩,⟨(R u121 Z2982 121),Z7006,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4398,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1510,Z5494,Z1510,Z1510⟩,⟨Z2403,(R Z6490 u128 128),Z2403,Z2403⟩,⟨Z3265,(R Z7139 u71 71),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7338,(R u65 Z118 65)⟩,⟨(R Z1038 u116 116),Z5040,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1753 98),Z5745,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u37 Z2703 37),Z6770,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z492,Z3811,Z7634,Z492⟩,⟨(R (R Z1200 u71 71) u85 85),Z5191,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1998 101),Z5850,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2868,Z6901,Z2868,Z2868⟩⟩,⟨⟨Z670,Z4158,(R Z7818 u108 108),Z670⟩,⟨(R u91 Z1388 91),Z5402,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2249,Z6096,Z2249,Z2249⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z7035 u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4514,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1530,Z5527,Z1530,Z1530⟩,⟨Z2432,Z6590,Z2432,Z2432⟩,⟨Z3281,(R (R Z7166 u71 71) u128 128),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3598,(R Z7377 u108 108),(R Z189 u72 72)⟩,⟨(R u21 Z1100 21),Z5081,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1801,Z5770,Z1801,Z1801⟩,⟨Z2775,Z6818,Z2775,Z2775⟩⟩,⟨⟨(R u27 Z522 27),Z3837,(R Z7671 u108 108),(R u27 Z522 27)⟩,⟨Z1231,Z5303,Z1231,Z1231⟩,⟨(R Z2112 u97 97),Z5953,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2931 121),Z6926,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4242,Z7846,(R u80 Z699 80)⟩,⟨(R u91 Z1421 91),Z5429,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2341,(R Z6150 u71 71),Z2341,Z2341⟩,⟨Z3172,(R Z7059 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z911,Z4598,Z911,Z911⟩,⟨Z1546,Z5572,Z1546,Z1546⟩,⟨(R u121 Z2519 121),(R Z6672 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,Z7209,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R Z7231 u108 108),(R u1 Z6 1)⟩,⟨Z920,Z4630,Z920,Z920⟩,⟨Z1551,Z5580,Z1551,Z1551⟩,⟨(R u52 Z2554 52),Z6702,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3615,Z7383,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),Z5086,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1814 u97 97),Z5775,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2780,Z6826,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z544 91),Z3863,(R Z7677 u128 128),(R u91 Z544 91)⟩,⟨Z1240,Z5321,Z1240,Z1240⟩,⟨Z2130,(R Z5960 u71 71),Z2130,Z2130⟩,⟨(R u121 Z2936 121),Z6947,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z705,Z4274,Z705,Z705⟩,⟨(R u91 Z1426 91),Z5443,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2351,(R (R Z6166 u71 71) u128 128),Z2351,Z2351⟩,⟨Z3181,(R Z7066 u71 71),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7263,(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z4714,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),Z5671,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2645 u116 116),(R Z6730 u128 128),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u8 Z354 8),Z3670,Z7510,(R u8 Z354 8)⟩,⟨Z1137,Z5135,Z1137,Z1137⟩,⟨(R u37 Z1880 37),Z5803,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2808,(R Z6863 u108 108),Z2808,Z2808⟩⟩,⟨⟨(R Z586 u16 16),Z3903,(R Z7716 u108 108),(R Z586 u16 16)⟩,⟨Z1324,Z5353,Z1324,Z1324⟩,⟨(R Z2219 u108 108),Z6019,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2953 57),(R Z6981 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4346,Z739,Z739⟩,⟨(R Z1499 u85 85),Z5478,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2380 u102 102),(R Z6398 u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3219,(R Z7115 u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,Z7308,(R u65 Z69 65)⟩,⟨(R u52 Z1008 52),Z5018,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1632 u16 16),Z5714,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2662 52),Z6753,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z471,Z3757,(R Z7549 u108 108),Z471⟩,⟨(R u21 Z1164 21),Z5177,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1969 37),Z5837,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2843,(R Z6885 u71 71),Z2843,Z2843⟩⟩,⟨⟨(R Z639 u5 5),Z4110,(R (R Z7781 u108 108) u128 128),(R Z639 u5 5)⟩,⟨(R u27 Z1365 27),Z5381,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2237,Z6068,Z2237,Z2237⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7019 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4442,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1515,Z5501,Z1515,Z1515⟩,⟨Z2411,Z6514,Z2411,Z2411⟩,⟨Z3270,(R (R Z7152 u71 71) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3531,Z7347,(R u8 Z146 8)⟩,⟨(R u21 Z1047 21),Z5057,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5750,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u101 Z2729 101),Z6777,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3818,Z7641,Z501⟩,⟨(R u8 Z1209 8),Z5221,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5857,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R Z2883 u40 40),(R Z6910 u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z679,Z4178,(R Z7825 u108 108),Z679⟩,⟨(R u91 Z1393 91),Z5409,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),(R Z6122 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),(R Z7042 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4542,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1535,Z5539,Z1535,Z1535⟩,⟨Z2438,(R Z6630 u108 108),Z2438,Z2438⟩,⟨Z3289,Z7177,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7236,(R u1 Z15 1)⟩,⟨Z925,Z4662,Z925,Z925⟩,⟨(R u27 Z1558 27),Z5596,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2584 98),(R Z6713 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u8 Z261 8),Z3620,Z7389,(R u8 Z261 8)⟩,⟨Z1109,Z5097,Z1109,Z1109⟩,⟨(R u52 Z1826 52),Z5780,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2786,(R Z6832 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z554 91),Z3873,Z7685,(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),Z5325,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u98 Z2152 98),Z5982,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2940 121),Z6953,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4294,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1430 91),Z5452,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2355,Z6246,Z2355,Z2355⟩,⟨Z3194,(R Z7086 u71 71),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R Z7275 u108 108),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),Z4723,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1596 91),Z5691,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2650 52),(R Z6736 u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3727,Z7516,(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1141,Z5154,Z1141,Z1141⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5812,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2824,(R (R Z6868 u108 108) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R Z591 u16 16),Z3951,Z7721,(R Z591 u16 16)⟩,⟨Z1344,Z5361,Z1344,Z1344⟩,⟨Z2224,(R Z6029 u71 71),Z2224,Z2224⟩,⟨(R u121 Z2975 121),Z6987,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4362,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1503,Z5486,Z1503,Z1503⟩,⟨Z2385,(R Z6466 u108 108),Z2385,Z2385⟩,⟨Z3251,(R (R Z7121 u71 71) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,Z7314,(R u1 Z89 1)⟩,⟨Z1021,Z5025,Z1021,Z1021⟩,⟨Z1643,Z5729,Z1643,Z1643⟩,⟨(R u52 Z2666 52),Z6759,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z480,Z3763,Z7554,Z480⟩,⟨Z1181,Z5181,Z1181,Z1181⟩,⟨(R u37 Z1973 37),Z5843,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2858,(R Z6892 u71 71),Z2858,Z2858⟩⟩,⟨⟨Z645,Z4126,(R Z7786 u128 128),Z645⟩,⟨(R u91 Z1379 91),Z5387,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,(R Z6076 u108 108),Z2241,Z2241⟩,⟨(R u52 Z3069 52),Z7024,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4470,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1520,Z5506,Z1520,Z1520⟩,⟨Z2416,Z6526,Z2416,Z2416⟩,⟨Z3274,(R (R (R Z7157 u71 71) u108 108) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z165,Z3564,(R Z7352 u128 128),Z165⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5070,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1773,Z5760,Z1773,Z1773⟩,⟨(R u101 Z2740 101),Z6797,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z507,Z3823,Z7655,Z507⟩,⟨(R u8 Z1217 8),Z5269,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z5865,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u104 Z2901 104),Z6915,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z689,Z4198,(R (R Z7832 u108 108) u128 128),Z689⟩,⟨(R u27 Z1398 27),Z5417,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),(R Z6134 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),(R Z7048 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4566,Z896,Z896⟩,⟨Z1539,Z5545,Z1539,Z1539⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z6644 u108 108),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3321,Z7183,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,Z7243,(R u65 Z19 65)⟩,⟨Z930,Z4678,Z930,Z930⟩,⟨(R u27 Z1565 27),Z5616,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2589 u116 116),Z6719,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3647,(R Z7396 u128 128),(R (R Z295 u72 72) u102 102)⟩,⟨Z1114,Z5104,Z1114,Z1114⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5785,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨Z2794,Z6837,Z2794,Z2794⟩⟩,⟨⟨Z560,Z3879,Z7699,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5335,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u98 Z2163 98),Z5996,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2944 121),(R Z6958 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4314,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1470,Z5465,Z1470,Z1470⟩,⟨Z2362,Z6272,Z2362,Z2362⟩,⟨Z3204,(R Z7092 u71 71),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3443,Z7281,(R u1 Z43 1)⟩,⟨(R u91 Z979 91),Z4933,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,Z5699,Z1606,Z1606⟩,⟨(R u52 Z2654 52),(R Z6742 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3745,(R Z7521 u128 128),(R u1 Z411 1)⟩,⟨(R Z1145 u85 85),Z5160,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),Z5818,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2831,(R Z6873 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z602 80),Z4062,(R Z7726 u128 128),(R u80 Z602 80)⟩,⟨Z1352,Z5372,Z1352,Z1352⟩,⟨Z2228,Z6038,Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z7002 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4378,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1507,Z5491,Z1507,Z1507⟩,⟨Z2394,Z6476,Z2394,Z2394⟩,⟨(R Z3260 u128 128),(R Z7126 u71 71),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,Z7334,(R u1 Z101 1)⟩,⟨Z1032,Z5033,Z1032,Z1032⟩,⟨(R Z1654 u128 128),Z5736,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 Z2672 52),Z6765,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z484,Z3799,(R Z7560 u128 128),Z484⟩,⟨(R (R Z1197 u71 71) u85 85),Z5187,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5847,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2863,(R Z6898 u71 71),Z2863,Z2863⟩⟩,⟨⟨Z666,Z4146,Z7794,Z666⟩,⟨(R u91 Z1384 91),Z5397,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨(R (R Z3100 u116 116) u128 128),Z7029,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4502,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1527,Z5516,Z1527,Z1527⟩,⟨Z2429,(R Z6576 u108 108),Z2429,Z2429⟩,⟨Z3278,(R (R Z7162 u71 71) u128 128),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z181,Z3574,Z7367,Z181⟩,⟨(R u21 Z1097 21),Z5076,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1791,Z5765,Z1791,Z1791⟩,⟨Z2768,Z6803,Z2768,Z2768⟩⟩,⟨⟨Z511,Z3829,(R Z7667 u108 108),Z511⟩,⟨Z1223,Z5291,Z1223,Z1223⟩,⟨(R u121 Z2100 121),Z5870,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2925 57),Z6921,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4226,Z7840,(R Z694 u16 16)⟩,⟨(R u27 Z1402 27),Z5426,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R (R Z6144 u71 71) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),(R Z7054 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z906,Z4586,Z906,Z906⟩,⟨Z1543,Z5556,Z1543,Z1543⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6654,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3327,Z7204,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R Z7258 u108 108),(R u65 Z24 65)⟩,⟨Z934,Z4694,Z934,Z934⟩,⟨(R u27 Z1572 27),Z5647,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,Z6725,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z308 8),Z3663,(R Z7505 u108 108),(R u8 Z308 8)⟩,⟨Z1133,Z5119,Z1133,Z1133⟩,⟨(R u37 Z1874 37),Z5789,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R Z2803 u102 102),Z6851,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z574,Z3887,(R Z7704 u128 128),Z574⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5339,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,Z6010,Z2188,Z2188⟩,⟨(R u57 Z2948 57),Z6976,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z722,Z4330,Z722,Z722⟩,⟨(R Z1494 u85 85),Z5470,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2374,(R Z6374 u108 108),Z2374,Z2374⟩,⟨(R Z3208 u128 128),(R Z7109 u71 71),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3449,(R Z7286 u128 128),(R u98 (R u65 Z65 65) 98)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨Z1628,Z5709,Z1628,Z1628⟩,⟨(R u52 Z2658 52),(R (R Z6747 u71 71) u128 128),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u65 Z443 65),Z3750,Z7536,(R u65 Z443 65)⟩,⟨(R u21 Z1151 21),Z5172,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1913 37),Z5824,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2837,Z6881,Z2837,Z2837⟩⟩,⟨⟨(R Z615 u108 108),Z4086,(R Z7776 u108 108),(R Z615 u108 108)⟩,⟨Z1356,Z5377,Z1356,Z1356⟩,⟨Z2232,Z6056,Z2232,Z2232⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7007,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4402,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1511,Z5495,Z1511,Z1511⟩,⟨Z2404,(R Z6492 u128 128),Z2404,Z2404⟩,⟨Z3266,(R Z7140 u71 71),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,Z7340,(R u65 Z129 65)⟩,⟨(R Z1039 u116 116),Z5043,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u98 Z1754 98),Z5746,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u37 Z2706 37),(R Z6772 u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z495,Z3813,(R Z7636 u108 108),Z495⟩,⟨Z1201,Z5214,Z1201,Z1201⟩,⟨(R u104 Z2042 104),Z5851,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u52 Z2870 52),Z6903,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z671,Z4162,(R Z7820 u108 108),Z671⟩,⟨(R u91 Z1389 91),Z5403,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,(R Z6098 u128 128),Z2276,Z2276⟩,⟨Z3105,(R Z7036 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z840 1),Z4526,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1531,Z5529,Z1531,Z1531⟩,⟨Z2433,Z6594,Z2433,Z2433⟩,⟨Z3282,(R Z7170 u71 71),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3601,(R Z7378 u108 108),(R Z190 u72 72)⟩,⟨(R u21 Z1101 21),Z5082,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1808,Z5771,Z1808,Z1808⟩,⟨Z2776,Z6820,Z2776,Z2776⟩⟩,⟨⟨(R u27 Z524 27),Z3854,(R (R Z7672 u108 108) u128 128),(R u27 Z524 27)⟩,⟨Z1232,Z5307,Z1232,Z1232⟩,⟨Z2117,Z5954,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z6927,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4246,(R Z7847 u128 128),(R u80 Z700 80)⟩,⟨(R u91 Z1422 91),Z5430,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2342,(R Z6152 u71 71),Z2342,Z2342⟩,⟨Z3173,(R (R Z7061 u71 71) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z913,Z4610,Z913,Z913⟩,⟨Z1547,Z5574,Z1547,Z1547⟩,⟨(R u121 Z2523 121),Z6678,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7232,(R u1 Z7 1)⟩,⟨Z922,Z4646,Z922,Z922⟩,⟨Z1552,Z5584,Z1552,Z1552⟩,⟨(R u98 Z2573 98),Z6704,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3616,Z7385,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1106,Z5090,Z1106,Z1106⟩,⟨(R Z1815 u97 97),Z5776,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2781,Z6827,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z546 91),Z3864,Z7679,(R u91 Z546 91)⟩,⟨Z1242,Z5322,Z1242,Z1242⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R u121 Z2937 121),Z6948,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z706,Z4278,Z706,Z706⟩,⟨(R u91 Z1427 91),Z5447,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2352,(R (R Z6168 u71 71) u128 128),Z2352,Z2352⟩,⟨Z3184,(R (R Z7067 u71 71) u128 128),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R Z7264 u128 128),(R u65 Z31 65)⟩,⟨Z959,Z4718,Z959,Z959⟩,⟨(R u91 Z1590 91),Z5677,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R Z6731 u71 71),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z356 8),Z3716,(R Z7511 u128 128),(R u8 Z356 8)⟩,⟨Z1138,Z5137,Z1138,Z1138⟩,⟨(R u37 Z1882 37),Z5807,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2811,(R Z6864 u108 108),Z2811,Z2811⟩⟩,⟨⟨(R Z587 u16 16),Z3915,(R (R Z7717 u108 108) u128 128),(R Z587 u16 16)⟩,⟨Z1327,Z5358,Z1327,Z1327⟩,⟨(R Z2220 u108 108),Z6022,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2955 57),Z6983,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z745 u16 16),Z4350,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨(R Z2381 u102 102),Z6450,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3233,(R Z7116 u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3488,Z7309,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1010,Z5020,Z1010,Z1010⟩,⟨Z1634,Z5715,Z1634,Z1634⟩,⟨(R u52 Z2663 52),Z6755,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z472,Z3758,(R Z7550 u108 108),Z472⟩,⟨Z1167,Z5178,Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z5838,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2853,(R Z6887 u71 71),Z2853,Z2853⟩⟩,⟨⟨(R Z640 u5 5),Z4114,Z7782,(R Z640 u5 5)⟩,⟨(R u27 Z1372 27),Z5382,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,(R Z6073 u108 108),Z2238,Z2238⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7020 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4446,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1516,Z5502,Z1516,Z1516⟩,⟨Z2413,Z6516,Z2413,Z2413⟩,⟨Z3271,(R (R Z7153 u71 71) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3536,Z7348,(R u8 Z158 8)⟩,⟨(R u21 Z1051 21),Z5065,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5751,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u101 Z2732 101),(R Z6778 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z504,Z3820,(R Z7642 u128 128),Z504⟩,⟨(R u8 Z1211 8),Z5230,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z5858,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6911,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z680,Z4182,(R (R Z7826 u108 108) u128 128),Z680⟩,⟨Z1394,Z5412,Z1394,Z1394⟩,⟨(R u101 Z2307 101),(R Z6124 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),(R Z7044 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨Z1536,Z5540,Z1536,Z1536⟩,⟨Z2441,(R Z6634 u108 108),Z2441,Z2441⟩,⟨Z3290,Z7179,Z3290,Z3290⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z7237 u128 128),(R u1 Z16 1)⟩,⟨Z926,Z4666,Z926,Z926⟩,⟨(R u27 Z1559 27),Z5601,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2585,Z6714,Z2585,Z2585⟩⟩,⟨⟨(R u8 Z263 8),Z3642,Z7390,(R u8 Z263 8)⟩,⟨Z1110,Z5099,Z1110,Z1110⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨Z2788,Z6833,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z555 91),Z3874,(R Z7686 u128 128),(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),Z5326,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u98 Z2160 98),Z5984,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2941 121),Z6954,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4298,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1447,Z5461,Z1447,Z1447⟩,⟨Z2356,Z6248,Z2356,Z2356⟩,⟨Z3201,(R (R Z7088 u71 71) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z7276 u108 108),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4726,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1597 91),Z5694,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2651 52),(R Z6737 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3729,Z7517,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1142 u85 85),Z5156,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1895 101),Z5814,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2827,Z6869,Z2827,Z2827⟩⟩,⟨⟨(R u80 Z592 80),Z4050,(R Z7722 u128 128),(R u80 Z592 80)⟩,⟨Z1345,Z5366,Z1345,Z1345⟩,⟨Z2225,(R Z6030 u71 71),Z2225,Z2225⟩,⟨(R u121 Z2976 121),Z6989,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4366,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1504,Z5487,Z1504,Z1504⟩,⟨Z2388,(R Z6468 u108 108),Z2388,Z2388⟩,⟨Z3257,(R Z7122 u71 71),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7318,(R u1 Z92 1)⟩,⟨Z1026,Z5026,Z1026,Z1026⟩,⟨(R u80 Z1644 80),Z5731,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2667 52),Z6761,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z481,Z3764,Z7555,Z481⟩,⟨Z1183,Z5183,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z5844,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2859,(R (R Z6894 u71 71) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z647,Z4130,Z7788,Z647⟩,⟨(R u91 Z1380 91),Z5388,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨(R u52 Z3070 52),Z7025,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4486,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1521,Z5507,Z1521,Z1521⟩,⟨Z2418,(R Z6530 u128 128),Z2418,Z2418⟩,⟨Z3275,(R Z7158 u71 71),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z175,Z3566,(R Z7363 u108 108),Z175⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5072,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1786,Z5761,Z1786,Z1786⟩,⟨(R Z2748 u85 85),(R Z6799 u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z508,Z3824,Z7657,Z508⟩,⟨(R u8 Z1218 8),Z5276,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u57 Z2067 57),Z5866,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2907 u116 116) u128 128),(R Z6916 u128 128),(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨Z690,Z4206,Z7834,Z690⟩,⟨(R u27 Z1399 27),Z5420,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),(R (R Z6141 u71 71) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),(R Z7050 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z897,Z4574,Z897,Z897⟩,⟨Z1540,Z5546,Z1540,Z1540⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z6646 u108 108),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,⟨Z3323,Z7186,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z7245,(R u65 Z20 65)⟩,⟨Z931,Z4682,Z931,Z931⟩,⟨(R u27 Z1566 27),Z5630,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z6720,Z2594,Z2594⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3649,(R Z7397 u128 128),(R (R Z296 u72 72) u102 102)⟩,⟨Z1115,Z5108,Z1115,Z1115⟩,⟨(R u98 Z1848 98),Z5786,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2797,(R Z6838 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z565,Z3880,Z7700,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5336,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),(R Z6002 u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2945 121),Z6971,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z714,Z4318,Z714,Z714⟩,⟨Z1476,Z5466,Z1476,Z1476⟩,⟨Z2367,Z6354,Z2367,Z2367⟩,⟨(R Z3205 u128 128),(R Z7093 u71 71),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,(R Z7282 u128 128),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),Z4942,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1619,Z5700,Z1619,Z1619⟩,⟨(R u52 Z2655 52),(R Z6743 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3746,(R Z7532 u108 108),(R u65 Z434 65)⟩,⟨(R Z1146 u85 85),Z5162,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1902 101),Z5819,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2832,Z6875,Z2832,Z2832⟩⟩,⟨⟨(R u80 Z603 80),Z4066,Z7730,(R u80 Z603 80)⟩,⟨Z1353,Z5374,Z1353,Z1353⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨(R u121 Z2980 121),Z7003,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4390,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1508,Z5492,Z1508,Z1508⟩,⟨Z2395,Z6482,Z2395,Z2395⟩,⟨(R Z3262 u128 128),(R (R Z7127 u71 71) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R Z7336 u108 108),(R u65 Z116 65)⟩,⟨Z1036,Z5038,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2673 52),Z6767,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z485,Z3800,(R Z7565 u128 128),Z485⟩,⟨(R (R Z1198 u71 71) u85 85),Z5188,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u101 Z1995 101),Z5848,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u52 Z2864 52),(R Z6899 u71 71),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z668,Z4150,(R Z7795 u128 128),Z668⟩,⟨(R u91 Z1385 91),Z5400,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2247,Z6090,Z2247,Z2247⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7030 u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z830,Z4506,Z830,Z830⟩,⟨Z1528,Z5519,Z1528,Z1528⟩,⟨Z2430,Z6578,Z2430,Z2430⟩,⟨Z3279,(R Z7164 u71 71),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z187,Z3575,Z7368,Z187⟩,⟨(R u21 Z1098 21),Z5078,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1799,Z5767,Z1799,Z1799⟩,⟨Z2771,Z6804,Z2771,Z2771⟩⟩,⟨⟨Z512,Z3830,(R Z7668 u108 108),Z512⟩,⟨Z1228,Z5295,Z1228,Z1228⟩,⟨(R u121 Z2102 121),Z5871,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),Z6923,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4230,(R Z7841 u128 128),(R Z697 u16 16)⟩,⟨(R u27 Z1403 27),Z5427,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,(R Z6146 u71 71),Z2325,Z2325⟩,⟨Z3155,(R Z7056 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z908,Z4587,Z908,Z908⟩,⟨Z1544,Z5560,Z1544,Z1544⟩,⟨(R u104 (R u80 Z2476 80) 104),Z6656,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3337,Z7206,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7259,(R u65 Z25 65)⟩,⟨Z935,Z4698,Z935,Z935⟩,⟨(R u91 Z1580 91),Z5650,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2641 u116 116),Z6726,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u8 Z309 8),Z3665,Z7506,(R u8 Z309 8)⟩,⟨Z1134,Z5123,Z1134,Z1134⟩,⟨(R u37 Z1875 37),Z5793,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2804 u102 102),Z6853,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z580,Z3888,(R Z7712 u108 108),Z580⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5340,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2193,Z6012,Z2193,Z2193⟩,⟨(R u57 Z2949 57),Z6977,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4334,Z724,Z724⟩,⟨(R Z1495 u85 85),Z5472,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2376 u102 102),Z6382,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3209,(R (R Z7111 u71 71) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z7290,(R u65 Z66 65)⟩,⟨Z1001,Z5014,Z1001,Z1001⟩,⟨(R Z1629 u16 16),Z5710,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2659 52),Z6748,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3752,Z7537,(R u65 Z450 65)⟩,⟨(R u21 Z1152 21),Z5173,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1914 37),Z5828,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2839,(R Z6882 u128 128),Z2839,Z2839⟩⟩,⟨⟨Z621,Z4094,(R Z7777 u108 108),Z621⟩,⟨Z1357,Z5378,Z1357,Z1357⟩,⟨Z2233,Z6058,Z2233,Z2233⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7008 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4406,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1512,Z5496,Z1512,Z1512⟩,⟨Z2406,Z6498,Z2406,Z2406⟩,⟨Z3267,(R Z7142 u71 71),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,Z7341,(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z5051,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1758 98),Z5747,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u37 Z2708 37),Z6773,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z497,Z3814,Z7637,Z497⟩,⟨(R u8 Z1204 8),Z5215,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 Z2043 104),Z5852,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R u52 Z2872 52),Z6905,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z676,Z4166,(R Z7821 u108 108),Z676⟩,⟨(R u91 Z1390 91),Z5404,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R Z6100 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R Z7037 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4530,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1532,Z5530,Z1532,Z1532⟩,⟨Z2434,Z6596,Z2434,Z2434⟩,⟨Z3283,(R (R Z7171 u71 71) u128 128),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z191,Z3602,(R Z7380 u108 108),Z191⟩,⟨(R u21 Z1102 21),Z5083,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1811,Z5772,Z1811,Z1811⟩,⟨Z2777,(R Z6822 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u27 Z529 27),Z3859,Z7673,(R u27 Z529 27)⟩,⟨Z1234,Z5313,Z1234,Z1234⟩,⟨Z2118,Z5955,Z2118,Z2118⟩,⟨(R u121 Z2933 121),Z6929,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4250,(R Z7848 u128 128),(R u80 Z701 80)⟩,⟨(R u91 Z1423 91),Z5431,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2345,(R Z6158 u71 71),Z2345,Z2345⟩,⟨Z3174,(R Z7062 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z914,Z4614,Z914,Z914⟩,⟨Z1548,Z5577,Z1548,Z1548⟩,⟨(R u121 Z2529 121),Z6682,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3352,(R Z7214 u128 128),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z7233,(R u1 Z9 1)⟩,⟨Z923,Z4650,Z923,Z923⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨Z2574,(R Z6706 u128 128),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3617,Z7386,Z247⟩,⟨Z1107,Z5093,Z1107,Z1107⟩,⟨(R Z1817 u97 97),Z5778,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2783,(R Z6828 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z548 91),Z3866,Z7680,(R u91 Z548 91)⟩,⟨Z1245,Z5323,Z1245,Z1245⟩,⟨(R u98 Z2148 98),Z5968,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2938 121),Z6950,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z707,Z4286,Z707,Z707⟩,⟨(R u91 Z1428 91),Z5450,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2353,Z6186,Z2353,Z2353⟩,⟨Z3192,(R Z7083 u71 71),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3417,(R Z7272 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z964 91),Z4719,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1591 91),Z5688,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2648 52),(R Z6732 u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u8 Z359 8),Z3719,Z7513,(R u8 Z359 8)⟩,⟨Z1139,Z5149,Z1139,Z1139⟩,⟨(R u37 Z1883 37),Z5809,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2815,(R Z6866 u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z588 u16 16),Z3935,Z7718,(R Z588 u16 16)⟩,⟨Z1329,Z5359,Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z6024,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2973 121),(R Z6985 u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4354,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,Z5481,Z1501,Z1501⟩,⟨Z2382,Z6452,Z2382,Z2382⟩,⟨Z3234,(R (R Z7117 u71 71) u128 128),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3489,Z7311,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1016,Z5021,Z1016,Z1016⟩,⟨(R u80 Z1635 80),Z5716,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2664 52),(R Z6757 u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z475,Z3760,(R (R Z7551 u108 108) u128 128),Z475⟩,⟨Z1168,Z5179,Z1168,Z1168⟩,⟨(R u37 Z1971 37),Z5839,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2855,(R Z6889 u71 71),Z2855,Z2855⟩⟩,⟨⟨(R Z642 u5 5),Z4118,Z7784,(R Z642 u5 5)⟩,⟨(R u27 Z1377 27),Z5383,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2239,(R Z6074 u108 108),Z2239,Z2239⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7021 u108 108) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z819 80),Z4458,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1518,Z5503,Z1518,Z1518⟩,⟨Z2414,Z6522,Z2414,Z2414⟩,⟨Z3272,(R (R Z7155 u71 71) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3545,Z7350,(R u8 Z159 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5066,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5752,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u101 Z2734 101),Z6794,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z505,Z3821,(R Z7653 u108 108),Z505⟩,⟨(R u8 Z1213 8),Z5231,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z5860,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨Z2889,Z6912,Z2889,Z2889⟩⟩,⟨⟨Z681,Z4186,(R Z7830 u108 108),Z681⟩,⟨(R u27 Z1395 27),Z5414,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),(R Z6126 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),(R (R Z7046 u71 71) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z885,Z4550,Z885,Z885⟩,⟨Z1537,Z5543,Z1537,Z1537⟩,⟨Z2447,(R Z6636 u108 108),Z2447,Z2447⟩,⟨Z3317,(R Z7181 u108 108),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R Z7241 u108 108),(R u1 Z17 1)⟩,⟨Z927,Z4670,Z927,Z927⟩,⟨(R u27 Z1560 27),Z5606,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2586 98),Z6715,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R Z272 u5 5),Z3644,(R Z7391 u128 128),(R Z272 u5 5)⟩,⟨Z1111,Z5100,Z1111,Z1111⟩,⟨(R u52 Z1828 52),Z5782,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2790,Z6834,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z557 91),Z3875,(R Z7687 u128 128),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),Z5329,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u98 Z2161 98),Z5986,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2942 121),Z6956,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4302,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u21 Z1455 21),Z5462,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2358,(R Z6268 u108 108),Z2358,Z2358⟩,⟨Z3202,(R Z7089 u71 71),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R (R Z7277 u108 108) u128 128),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),Z4727,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1598 91),Z5695,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2652 52),(R Z6739 u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3742,Z7519,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1143 u85 85),Z5158,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1896 101),Z5815,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2829,Z6871,Z2829,Z2829⟩⟩,⟨⟨Z593,Z4054,Z7724,Z593⟩,⟨Z1350,Z5369,Z1350,Z1350⟩,⟨Z2226,(R Z6031 u71 71),Z2226,Z2226⟩,⟨(R u121 Z2977 121),Z6990,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4370,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1505,Z5489,Z1505,Z1505⟩,⟨Z2389,Z6470,Z2389,Z2389⟩,⟨(R Z3258 u128 128),(R Z7123 u71 71),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R Z7319 u128 128),(R u1 Z99 1)⟩,⟨Z1027,Z5029,Z1027,Z1027⟩,⟨(R u80 Z1646 80),Z5734,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2668 52),Z6762,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z482,Z3794,Z7558,Z482⟩,⟨(R (R Z1195 u71 71) u85 85),Z5184,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5845,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u52 Z2860 52),(R Z6895 u71 71),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z651,Z4134,Z7789,Z651⟩,⟨(R u91 Z1381 91),Z5390,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2243,Z6080,Z2243,Z2243⟩,⟨Z3075,(R Z7026 u128 128),Z3075,Z3075⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4490,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1524,Z5508,Z1524,Z1524⟩,⟨Z2424,(R Z6532 u128 128),Z2424,Z2424⟩,⟨Z3276,(R Z7160 u71 71),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z176,Z3569,Z7364,Z176⟩,⟨Z1095,Z5073,Z1095,Z1095⟩,⟨Z1787,Z5763,Z1787,Z1787⟩,⟨Z2753,Z6800,Z2753,Z2753⟩⟩,⟨⟨Z509,Z3825,Z7658,Z509⟩,⟨(R u8 Z1220 8),Z5287,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u121 Z2093 121),Z5868,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),Z6918,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z691,Z4210,Z7835,Z691⟩,⟨(R u27 Z1400 27),Z5421,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),(R (R Z6142 u71 71) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R Z7051 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z901,Z4578,Z901,Z901⟩,⟨Z1541,Z5548,Z1541,Z1541⟩,⟨(R u104 Z2463 104),(R Z6648 u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3325,(R Z7187 u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,Z7246,(R u65 Z21 65)⟩,⟨Z932,Z4686,Z932,Z932⟩,⟨(R u27 Z1570 27),Z5635,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2600 52),Z6722,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3651,Z7501,(R (R Z297 u72 72) u102 102)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨(R u104 Z1851 104),Z5787,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2800 u102 102),(R Z6849 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z567,Z3881,Z7702,Z567⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5337,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z6004 u108 108),Z2170,Z2170⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨Z715,Z4322,Z715,Z715⟩,⟨Z1477,Z5467,Z1477,Z1477⟩,⟨Z2368,Z6358,Z2368,Z2368⟩,⟨(R Z3206 u128 128),(R (R Z7094 u71 71) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3446,Z7284,(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4948,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,Z5702,Z1621,Z1621⟩,⟨(R u52 Z2656 52),(R Z6745 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3747,Z7533,(R u65 Z437 65)⟩,⟨Z1147,Z5165,Z1147,Z1147⟩,⟨(R u101 Z1903 101),Z5820,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2833,Z6876,Z2833,Z2833⟩⟩,⟨⟨Z605,Z4074,(R Z7731 u128 128),Z605⟩,⟨Z1354,Z5375,Z1354,Z1354⟩,⟨Z2230,Z6046,Z2230,Z2230⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4394,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1509,Z5493,Z1509,Z1509⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3263,(R (R Z7138 u71 71) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7337,(R u65 Z117 65)⟩,⟨(R Z1037 u116 116),Z5039,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1752 98),Z5744,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2700,Z6768,Z2700,Z2700⟩⟩,⟨⟨Z488,Z3810,(R Z7566 u128 128),Z488⟩,⟨(R Z1199 u71 71),Z5190,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1996 101),Z5849,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u52 Z2866 52),(R (R Z6900 u71 71) u128 128),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z669,Z4154,(R Z7796 u128 128),Z669⟩,⟨(R u91 Z1387 91),Z5401,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨(R (R Z3102 u108 108) u116 116),Z7034,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z833 1),Z4510,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1529,Z5521,Z1529,Z1529⟩,⟨Z2431,Z6580,Z2431,Z2431⟩,⟨Z3280,(R Z7165 u71 71),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3589,(R Z7369 u128 128),(R Z188 u72 72)⟩,⟨(R u21 Z1099 21),Z5079,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1800,Z5769,Z1800,Z1800⟩,⟨Z2774,(R Z6805 u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u27 Z518 27),Z3835,(R Z7670 u108 108),(R u27 Z518 27)⟩,⟨Z1229,Z5299,Z1229,Z1229⟩,⟨(R u121 Z2106 121),Z5872,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6925 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4238,(R Z7842 u128 128),(R u80 Z698 80)⟩,⟨(R u27 Z1404 27),Z5428,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2329,(R Z6148 u71 71),Z2329,Z2329⟩,⟨Z3158,(R Z7057 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z909,Z4594,Z909,Z909⟩,⟨Z1545,Z5569,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6666,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R Z7208 u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7260,(R u65 Z26 65)⟩,⟨Z936,Z4710,Z936,Z936⟩,⟨(R u91 Z1584 91),Z5656,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2642 u116 116),Z6728,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u8 Z310 8),Z3666,Z7507,(R u8 Z310 8)⟩,⟨Z1135,Z5131,Z1135,Z1135⟩,⟨(R u37 Z1876 37),Z5799,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2805 u102 102),Z6854,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z581,Z3890,(R Z7713 u108 108),Z581⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨Z2207,Z6017,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z6979,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z735,Z4338,Z735,Z735⟩,⟨Z1496,Z5474,Z1496,Z1496⟩,⟨(R Z2377 u102 102),Z6390,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3210 u128 128),(R Z7112 u71 71),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R Z7291 u128 128),(R u65 Z67 65)⟩,⟨(R u52 Z1002 52),Z5016,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1630 u16 16),Z5712,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2660 52),Z6750,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z455,Z3754,(R Z7538 u128 128),Z455⟩,⟨Z1158,Z5175,Z1158,Z1158⟩,⟨(R u37 Z1915 37),Z5830,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2840,(R Z6883 u128 128),Z2840,Z2840⟩⟩,⟨⟨Z630,Z4098,(R Z7779 u108 108),Z630⟩,⟨Z1358,Z5379,Z1358,Z1358⟩,⟨Z2235,Z6060,Z2235,Z2235⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7016 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z810 80),Z4410,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1513,Z5499,Z1513,Z1513⟩,⟨Z2407,(R Z6506 u108 108),Z2407,Z2407⟩,⟨Z3268,(R Z7143 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3524,(R Z7342 u128 128),(R Z139 u71 71)⟩,⟨(R Z1041 u116 116),Z5052,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5748,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6774,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z498,Z3816,Z7638,Z498⟩,⟨Z1206,Z5219,Z1206,Z1206⟩,⟨(R u104 Z2045 104),Z5853,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2874,Z6906,Z2874,Z2874⟩⟩,⟨⟨Z677,Z4170,(R (R Z7822 u108 108) u128 128),Z677⟩,⟨(R u91 Z1391 91),Z5405,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),(R Z6106 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z7039 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4534,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1533,Z5537,Z1533,Z1533⟩,⟨Z2435,(R Z6598 u128 128),Z2435,Z2435⟩,⟨Z3284,(R (R Z7172 u71 71) u128 128),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3613,(R Z7381 u108 108),(R Z192 u72 72)⟩,⟨(R u21 Z1103 21),Z5084,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1812 u97 97),Z5773,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2778,Z6823,Z2778,Z2778⟩⟩,⟨⟨(R u27 Z531 27),Z3860,Z7675,(R u27 Z531 27)⟩,⟨Z1236,Z5318,Z1236,Z1236⟩,⟨Z2121,Z5956,Z2121,Z2121⟩,⟨(R u121 Z2934 121),Z6930,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z703,Z4254,(R Z7852 u128 128),Z703⟩,⟨(R u91 Z1424 91),Z5432,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2348,(R Z6162 u71 71),Z2348,Z2348⟩,⟨Z3178,(R Z7063 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z916,Z4622,Z916,Z916⟩,⟨Z1549,Z5578,Z1549,Z1549⟩,⟨(R Z2537 u97 97),Z6684,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37846 ok37846)
